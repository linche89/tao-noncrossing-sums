"""Exact sign-cell certificates for Tao's Conjecture 6.8, arXiv:1611.07441v2.

Run: python square_peg_cells.py [--details]
Uses only the Python standard library. A detailed row records a realization
and a certificate for one labelled cell. All ranks printed are zero-based.
"""

import argparse
from functools import lru_cache
from itertools import combinations_with_replacement, product


def monotone_grids(lengths):
    """List all possible upward-closed sets of positive finite triple sums.

    The rank of a vertex in its row starts at zero. For each pair of ranks
    in the first two rows, record the number of negative third-row entries.
    These heights decrease weakly in both directions of the rectangle.
    """
    a, b, c = lengths
    rows = [tuple(reversed(row)) for row in combinations_with_replacement(range(c + 1), b)]

    def extend(previous):
        if len(previous) == a:
            yield previous
            return
        for row in rows:
            if not previous or all(x <= y for x, y in zip(row, previous[-1])):
                yield from extend(previous + (row,))

    yield from extend(())


def boundary_equations(lengths, orders):
    """Mixed differences on even/odd cubes, using the indicator of a positive sum."""
    equations = []
    for parity in (0, 1):
        for starts in product(*(range(parity, n + 1, 2) for n in lengths)):
            terms = []
            for bits in product((0, 1), repeat=3):
                indices = tuple(s + b - 1 for s, b in zip(starts, bits))
                if all(0 <= j < n for j, n in zip(indices, lengths)):
                    ranks = tuple(row[j] for row, j in zip(orders, indices))
                    terms.append((ranks, (-1) ** sum(bits)))
            equations.append(terms)
    return equations


def satisfies_equations(heights, equations):
    return all(sum(coef for (a, b, c), coef in terms if c >= heights[a][b]) == 0
               for terms in equations)


def all_orders(lengths):
    # For three vertices, (i) says neither endpoint is between the other two:
    # hence the middle parameter vertex must also have the middle rank.
    choices = []
    for n in lengths:
        if n == 1:
            choices.append([(0,)])
        elif n == 3:
            choices.append([(0, 1, 2), (2, 1, 0)])
        else:
            raise ValueError("Only lengths 1 and 3 are supported.")
    return product(*choices)


def gap_coefficients(point, lengths):
    """T(point) = H + dot(coefficients, gaps), H the sum of row minima."""
    return tuple(int(rank >= j) for rank, n in zip(point, lengths) for j in range(1, n))


def sign_certificate(lengths, positive, negative, gap_order=None):
    """Find one negative sum, or two negative sums minus one positive sum.

    The goal Q has constant term H and a unit coefficient on every even
    gap (numbering from 1). Both candidate expressions also have H as
    their constant term. Coefficientwise domination therefore proves Q<0.
    With gap_order=(i,j), prove Q + gap[i] < 0 assuming gap[i] <= gap[j].
    """
    target = [int(j % 2 == 0) for n in lengths for j in range(1, n)]
    if gap_order is not None:
        smaller, larger = gap_order
        target[smaller] += 1

    def dominates(coefficients):
        residual = [a - b for a, b in zip(coefficients, target)]
        if gap_order is not None:
            # Substitute gap[larger] = gap[smaller] + t, where t >= 0.
            residual[smaller] += residual[larger]
        return min(residual) >= 0

    coeff = {p: gap_coefficients(p, lengths) for p in positive + negative}
    for n in negative:
        if dominates(coeff[n]):
            return (n,)
    for n, m in combinations_with_replacement(negative, 2):
        for p in positive:
            if dominates(a + b - c for a, b, c in zip(coeff[n], coeff[m], coeff[p])):
                return n, m, p
    raise ValueError("No certificate in this family for this sign grid.")


def frontier(points, direction):
    """Maximal negative or minimal positive elements in the product order."""
    elements = set(points)
    return [p for p in points if all(
        p[:axis] + (p[axis] + direction,) + p[axis + 1:] not in elements
        for axis in range(len(p)))]


def positive_gaps(total, count):
    """Positive integer tuples with given length and sum."""
    if count == 1:
        yield (total,)
    else:
        for first in range(1, total - count + 2):
            for rest in positive_gaps(total - first, count - 1):
                yield (first,) + rest


def integer_realization(lengths, positive, negative):
    """Find an integer realization. Every returned witness is checked.

    For fixed gaps, a separating offset exists exactly when the largest
    negative-side rank sum is below the smallest positive-side rank sum.
    Search small gaps only to find witnesses. Failure stops the verifier.
    """
    low = frontier(negative, +1)
    high = frontier(positive, -1)
    num_gaps = sum(n - 1 for n in lengths)
    for total in range(num_gaps, 25):
        for gaps in positive_gaps(total, num_gaps):
            rows = []
            start = 0
            for n in lengths:
                row = [0]
                for g in gaps[start:start + n - 1]:
                    row.append(row[-1] + g)
                rows.append(row)
                start += n - 1

            def height(point):
                a, b, c = point
                return rows[0][a] + rows[1][b] + rows[2][c]

            floor = max(map(height, low))
            if high and min(map(height, high)) <= floor:
                continue
            # Double every gap so the offset may be an integer even for
            # consecutive heights. Put the entire common offset in row 1.
            offset = -2 * floor - 1
            result = tuple(tuple(2 * x + (offset if i == 0 else 0) for x in row)
                           for i, row in enumerate(rows))

            def vertex_sum(p):
                return sum(row[j] for row, j in zip(result, p))

            if (all(vertex_sum(p) > 0 for p in positive)
                    and all(vertex_sum(p) < 0 for p in negative)):
                return result
            raise ArithmeticError("Integer witness disagrees with the sign grid.")
    raise ValueError("No integer witness found in the chosen search range.")


@lru_cache(maxsize=None)
def check_grid(lengths, heights):
    points = list(product(*(range(n) for n in lengths)))
    positive = [p for p in points if p[2] >= heights[p[0]][p[1]]]
    negative = [p for p in points if p[2] < heights[p[0]][p[1]]]
    witness = integer_realization(lengths, positive, negative)
    return witness, sign_certificate(lengths, positive, negative), positive, negative


def verify(lengths, details):
    grids = list(monotone_grids(lengths))
    cells = singles = triples = 0
    margin_singles = margin_triples = 0
    print(f"{lengths}: {len(grids)} upward-closed sign patterns per row order")
    for orders in all_orders(lengths):
        equations = boundary_equations(lengths, orders)
        matching = 0
        for grid in grids:
            if satisfies_equations(grid, equations):
                witness, certificate, positive, negative = check_grid(lengths, grid)
                matching += 1
                singles += len(certificate) == 1
                triples += len(certificate) == 3
                if details:
                    values = tuple(tuple(row[j] for j in o) for row, o in zip(witness, orders))
                    print(f"  grid={grid}, Y={values}, certificate={certificate}")
                if lengths == (3, 3, 3) and len(set(orders)) == 2:
                    # The two same-direction rows can both be oriented in
                    # increasing order by reversing all three parameter lists.
                    # Their first increasing gaps are the low-to-middle gaps.
                    i, j = [2 * k for k, o in enumerate(orders) if orders.count(o) == 2]
                    for gap_order in ((i, j), (j, i)):
                        bound = sign_certificate(lengths, positive, negative, gap_order)
                        margin_singles += len(bound) == 1
                        margin_triples += len(bound) == 3
                        if details:
                            print(f"    ordered gap indices {gap_order}: margin certificate={bound}")
        cells += matching
        print(f"  orders={orders}: {matching} realizable cells")
    print(f"  total={cells}; one-term certificates={singles}; three-term certificates={triples}")
    if margin_singles + margin_triples:
        print(f"  Q < -min(first gaps of same-direction rows): "
              f"{margin_singles} one-term + {margin_triples} three-term certificates")


def verify_sharp_family():
    """Check the entire affine sharpness family on the open interval 0<e<1/2."""
    # Twice the coordinates at e=0, e=1/2 for A=B=(0,1,2),
    # C=(-e,-1+e,-4-e). These endpoint values specify the affine family.
    ab = (0, 2, 4)
    endpoints = ((ab, ab, (0, -2, -8)), (ab, ab, (-1, -1, -9)))
    orders = ((0, 1, 2), (0, 1, 2), (2, 1, 0))
    sorted_endpoints = [tuple(tuple(row[o.index(j)] for j in range(3)) for row, o in zip(rows, orders))
                        for rows in endpoints]
    # A linear function is positive in the open interval when both endpoint
    # values are nonnegative and at least one is positive. This handles the
    # possible zero triple sums or ties exactly at the excluded endpoints.
    def positive_inside(left, right):
        return min(left, right) >= 0 and max(left, right) > 0

    for i in range(3):
        for j in (0, 1):
            gaps = [rows[i][j + 1] - rows[i][j] for rows in sorted_endpoints]
            if not positive_inside(*gaps):
                raise ArithmeticError("Wrong row order in sharpness family.")
    heights = []
    for a, b in product(range(3), repeat=2):
        negatives = 0
        for c in range(3):
            left, right = [rows[0][a] + rows[1][b] + rows[2][c] for rows in sorted_endpoints]
            if positive_inside(-left, -right):
                negatives += 1
            elif not positive_inside(left, right):
                raise ArithmeticError("Triple sign changes inside sharpness family.")
        heights.append(negatives)
    grid = tuple(tuple(heights[i:i + 3]) for i in (0, 3, 6))
    if not satisfies_equations(grid, boundary_equations((3, 3, 3), orders)):
        raise ArithmeticError("Sharpness family violates hypothesis (ii).")
    doubled_q = [sum(a - b + c for a, b, c in rows) for rows in endpoints]
    if doubled_q != [-2, -5]:
        raise ArithmeticError("Unexpected affine objective in sharpness family.")
    print("Sharpness family: hypotheses hold and Q=-1-3e for all 0<e<1/2.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true", help="print every exact witness and certificate")
    args = parser.parse_args()
    for case in ((3, 3, 1), (3, 3, 3)):
        verify(case, args.details)
    verify_sharp_family()
