"""Exact elimination certificates for Tao's Conjecture 6.8, arXiv:1611.07441v2.

Python 3.10+, standard library. Run without arguments for a mixed-sign example.
Use --self-test for exhaustive small cases and reproducible higher-order tests.
Use --rows '[[0,1,2],[0,1,2],["-1/4","-3/4","-17/4"]]' for exact input.

Proof outline. For each parity of edge indices, a row of odd length consists
of disjoint pairs and one ray. Its matching is noncrossing by axiom (i).
Suppose u,v are the endpoints of a shortest finite edge in its parity across
all three rows. Any vertex strictly between them must be matched inside this
interval; this gives a strictly shorter edge. Thus u,v have adjacent ranks.
For any finite choices from the other two rows, take the matching edges of
this same parity through those choices. In the resulting cube, moving along
the shortest direction does not change the sign (Tao's Example 6.7). To see
it, orient each interval from low to high and mark each of the four moves in
the shortest direction that crosses zero. Axiom (ii) equates the two diagonal
mark counts. A mark on one diagonal and one on the other would differ along
one of the two other directions, of width at least the shortest width, so
their open crossing intervals are disjoint. A corner at infinity is unmarked.
Both diagonal counts must be zero.

Delete u,v, joining their former neighbors x,y. Ranks u,v were adjacent, so
any unaffected edge in the opposite matching sees u,v on its same side.
Since it crossed neither x,u nor v,y it cannot cross x,y. This proves (i)
after deletion. For (ii) the new edge's corner-indicator difference is the
sum of the two former edge differences: u and v have identical indicators
for all choices from the other rows. This also holds at the sentinel.
No other edge of the deleted parity changes, including its width.

The sum of the signs of the finite odd rises in one row equals that for
the finite even rises. One elementary proof includes the boundary edges
down to a common sentinel below the row. For a shortest finite matching
edge u,v as above with u<v, the opposite matching edges x,u and v,y are
noninterleaved. With u,v adjacent in rank, the only orders are
x<u<v<y, y<x<u<v, or u<v<y<x. Each gives
    sign(u-x) - sign(v-u) + sign(y-v) = sign(y-x).
Reversing the numerical order proves the same identity for u>v. Thus the
alternating sum of all rise signs is invariant on deleting the pair.
For a singleton there are only the two boundary edges, whose signs persist
in every row. Removing them gives the claimed finite-edge sign identity.

Deletion changes Q_old to Q_new = Q_old + s*h for width h, with s=+1
for a rising odd edge or falling even edge, s=-1 otherwise. The finite
sign identity gives opposite totals of s for the two parities. Pick the
parity with nonnegative total, list its finite edges in nondecreasing
width, and stop at a NONEMPTY prefix of largest unweighted score H. Such
a prefix exists even when H=0, since then the final score is zero. Every
suffix of this prefix has nonnegative score. Summation by parts gives
    sum(s_i*h_i) = h_1*H + sum_{i>=2}(h_i-h_{i-1})*sum_{j>=i}s_j >= 0.
The shorter feasible instance therefore bounds the original Q from above.
For three singletons axiom (ii) on the initial three rays gives Q<0.
Induction on the number of finite vertices proves the theorem.

Each entire certificate expresses -Q as the negative of a negative input
triple sum, plus nonnegative integer combinations of widths and differences
of successive widths. In particular -Q exceeds H times the least rank gap,
and hence exceeds the absolute odd score times that gap. More strongly, for
EITHER parity and ANY width-ordered prefix P, -Q > sum_{e in P} s(e)*h(e):
apply the theorem to the feasible instance at the end of this prefix.
"""

import argparse
import heapq
import json
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random


CORNERS = tuple(product((0, 1), repeat=3))
def sign(x):
    return (x > 0) - (x < 0)


def alternating_sum(rows):
    return sum(sum(row[::2]) - sum(row[1::2]) for row in rows)


def first_axiom(row):
    padded = (None, *row, None)
    for parity in (0, 1):
        for i, j in combinations(range(parity, len(row) + 1, 2), 2):
            total = 0
            for a, b in product((0, 1), repeat=2):
                x, y = padded[i + a], padded[j + b]
                if x is None and y is None:
                    return False
                v = -1 if x is None else 1 if y is None else sign(x - y)
                if v == 0:
                    return False
                total += v if a == b else -v
            if total:
                return False
    return True


def satisfies_axioms(rows):
    """Test the original two-pair and three-pair sign axioms directly."""
    if len(rows) != 3:
        return False
    for row in rows:
        if len(row) % 2 != 1 or len(set(row)) != len(row):
            return False
        if not first_axiom(row):
            return False
    padded = [(None, *row, None) for row in rows]
    for parity in (0, 1):
        for starts in product(*(range(parity, len(row) + 1, 2) for row in rows)):
            total = 0
            for corner in CORNERS:
                x, y, z = (row[p + b] for row, p, b in zip(padded, starts, corner))
                v = -1 if None in (x, y, z) else sign(x + y + z)
                if v == 0:
                    return False
                total += v if sum(corner) % 2 == 0 else -v
            if total:
                return False
    return True


@dataclass(frozen=True)
class Edge:
    row: int
    left: int | Fraction
    right: int | Fraction

    @property
    def width(self):
        return abs(self.right - self.left)

    def score(self, parity):
        return (1 if parity else -1) * sign(self.right - self.left)


@dataclass(frozen=True)
class Batch:
    parity: int
    edges: tuple[Edge, ...]


def matching(rows, parity):
    # p labels an edge in Tao's padded, one-based indexing. In Python lists,
    # the finite edge at p is row[p-1],row[p], for 1 <= p < len(row).
    edges = [Edge(i, row[p - 1], row[p]) for i, row in enumerate(rows)
             for p in range(1 if parity else 2, len(row), 2)]
    return sorted(edges, key=lambda edge: (edge.width, edge.row))


def select_batch(rows):
    matchings = [matching(rows, parity) for parity in (0, 1)]
    totals = [sum(e.score(p) for e in edges) for p, edges in enumerate(matchings)]
    if totals[0] != -totals[1]:
        raise ArithmeticError("The signed-rise identity failed.")
    parity = 0 if totals[0] >= 0 else 1
    edges = matchings[parity]
    current = highest = 0
    stop = None
    for i, edge in enumerate(edges):
        current += edge.score(parity)
        if current >= highest:
            highest, stop = current, i + 1
    if stop is None:
        raise ArithmeticError("Could not find a nonempty prefix of maximal score.")
    return Batch(parity, tuple(edges[:stop]))


def locate(rows, edge):
    row = rows[edge.row]
    j = row.index(edge.left)
    if j + 1 >= len(row) or row[j + 1] != edge.right:
        raise ValueError("Certificate edge is absent from the current row.")
    return j


def make_certificate(rows):
    if not satisfies_axioms(rows):
        raise ValueError("The input violates the hypotheses of Conjecture 6.8.")
    current = [list(row) for row in rows]
    certificate = []
    while any(len(row) > 1 for row in current):
        batch = select_batch(current)
        certificate.append(batch)
        for edge in batch.edges:
            j = locate(current, edge)
            del current[edge.row][j:j + 2]
    return tuple(certificate)


def rank_noncrossing(row):
    """Check both noncrossing matchings by rank sorting and a nesting stack."""
    if len(row) % 2 != 1 or len(set(row)) != len(row):
        return False
    rank = {x: i for i, x in enumerate(sorted(row), start=1)}
    path = (0, *(rank[x] for x in row), 0)
    for parity in (0, 1):
        mates = [0] * (len(row) + 1)
        for j in range(parity, len(row) + 1, 2):
            u, v = path[j:j + 2]
            mates[u], mates[v] = v, u
        closes = []
        for i, mate in enumerate(mates):
            if mate > i:
                closes.append(mate)
            elif not closes or closes.pop() != i:
                return False
    return True


def fast_witness(rows):
    """O(N log N) comparisons and O(N) memory, without using axiom (ii).

    Returns the certificate, leaf and nonnegative mass. Always Q=leafSum-mass.
    The theorem implies leafSum<0 under (ii). No cubic sign grid is inspected.
    """
    if len(rows) != 3 or not all(rank_noncrossing(row) for row in rows):
        raise ValueError("Three odd rows satisfying axiom (i) are required.")
    left = [[j - 1 for j in range(len(row))] for row in rows]
    right = [[*range(1, len(row)), -1] for row in rows]
    heads = [0, 0, 0]
    queues = [[], []]
    totals = [0, 0]
    remaining = sum(len(row) // 2 for row in rows)

    def change(i, a, b, amount):
        if a == -1 or b == -1:
            return
        p = (a + 1) % 2
        edge = Edge(i, rows[i][a], rows[i][b])
        totals[p] += amount * edge.score(p)
        if amount > 0:
            heapq.heappush(queues[p], (edge.width, i, a, b))

    for i, row in enumerate(rows):
        for a in range(len(row) - 1):
            change(i, a, a + 1, 1)
    certificate = []
    mass = 0
    while remaining:
        if totals[0] != -totals[1]:
            raise ArithmeticError("Noncrossing edge balances disagree.")
        parity = 0 if totals[0] >= 0 else 1
        target = totals[parity]
        edges = []
        score = 0
        while not edges or score < target:
            # An edge becomes stale when its endpoints cease to be consecutive.
            while True:
                _, i, a, b = heapq.heappop(queues[parity])
                if right[i][a] == b:
                    break
            x, y = left[i][a], right[i][b]
            edge = Edge(i, rows[i][a], rows[i][b])
            edges.append(edge)
            score += edge.score(parity)
            mass += edge.score(parity) * edge.width
            change(i, x, a, -1)
            change(i, a, b, -1)
            change(i, b, y, -1)
            if x != -1:
                right[i][x] = y
            else:
                heads[i] = y
            if y != -1:
                left[i][y] = x
            # Removed vertices cannot validate stale priority-queue entries.
            right[i][a] = right[i][b] = -1
            left[i][a] = left[i][b] = -1
            change(i, x, y, 1)
            remaining -= 1
        certificate.append(Batch(parity, tuple(edges)))
    leaf = tuple(row[j] for row, j in zip(rows, heads))
    if mass < 0 or alternating_sum(rows) != sum(leaf) - mass:
        raise ArithmeticError("Fast witness did not certify the alternating sum.")
    return tuple(certificate), leaf, mass


def check_certificate(rows, certificate, audit_transforms=True):
    """Check an explicit certificate without calling its construction routine."""
    if not satisfies_axioms(rows):
        raise ValueError("The initial instance violates Tao's hypotheses.")
    current = [list(row) for row in rows]
    mass = 0
    for batch in certificate:
        if not batch.edges or batch.parity not in (0, 1):
            raise ValueError("Invalid batch.")
        suffix = sum(edge.score(batch.parity) for edge in batch.edges)
        last_width = 0
        block_mass = 0
        for edge in batch.edges:
            j = locate(current, edge)
            candidates = matching(current, batch.parity)
            if (j + 1) % 2 != batch.parity or edge.width != candidates[0].width:
                raise ValueError("The certificate does not delete a shortest matching edge.")
            if suffix < 0 or edge.width < last_width:
                raise ValueError("A summation-by-parts term has the wrong sign.")
            block_mass += suffix * (edge.width - last_width)
            last_width = edge.width
            suffix -= edge.score(batch.parity)
            if audit_transforms:
                low, high = sorted((edge.left, edge.right))
                if any(low < x < high for x in current[edge.row]):
                    raise ArithmeticError("Deleted endpoints are not adjacent in rank.")
                other = [r for i, r in enumerate(current) if i != edge.row]
                for x, y in product(*other):
                    if sign(edge.left + x + y) != sign(edge.right + x + y):
                        raise ArithmeticError("A purported insensitive endpoint changed a sign.")
            del current[edge.row][j:j + 2]
            if audit_transforms and not satisfies_axioms(current):
                raise ArithmeticError("The merged instance violates Tao's hypotheses.")
        if block_mass != sum(e.width * e.score(batch.parity) for e in batch.edges):
            raise ArithmeticError("The block certificate does not telescope.")
        mass += block_mass
    if any(len(row) != 1 for row in current):
        raise ValueError("The certificate did not terminate in three singletons.")
    leaf = tuple(row[0] for row in current)
    if sum(leaf) >= 0 or sum(leaf) - mass != alternating_sum(rows):
        raise ArithmeticError("The final negative triple does not certify the objective.")
    return leaf, mass


def best_prefix_bound(rows):
    """Maximum signed width sum among one-color prefixes, with favorable ties first."""
    best = 0
    for p in (0, 1):
        current = 0
        for edge in sorted(matching(rows, p), key=lambda e: (e.width, -e.score(p))):
            current += edge.width * edge.score(p)
            best = max(best, current)
    return best


def perturb_example():
    # Apply the explicit near-zero example with e=1/10 and scale by ten.
    return ((0, 10, 30, 42, 50), (0, 10, 60, 50, 40), (-1, -9, -61, -69, -91))


def monotone_sharp_family(r, s, t, scale=32):
    """Nearly attain -(abs(r+s-t)) times the least rank gap, in integer units.

    Divide all outputs by scale to obtain e=1/scale. First make a balanced
    instance of lengths 2*a+1, 2*b+1, 2*(a+b)+1. Its ascending rows have
    base ranks i and K*j,K*j+1,...,K*b for an even K>2*a+2. The negative of
    the descending row first copies the latter row, then continues by unit
    steps K*b+1,...,K*b+2*a. Perturb each entry in each row by -e at even
    positions, +e at odd positions (zero-based). Its objective is
    -(4*a+4*b+3)*e. To grow an ascending row, prepend two sufficiently low
    entries spaced by one. To grow the descending row, append such a pair.
    Each pair preserves (i),(ii) and decreases the objective by exactly one.
    """
    if min(r, s, t) < 0 or scale <= 4:
        raise ValueError("Nonnegative fold counts and scale > 4 are required.")
    a = min(r, t)
    b = min(s, t - a)
    period = 2 * a + 4
    first = list(range(2 * a + 1))
    second = [period * (i // 2) + i % 2 for i in range(2 * b + 1)]
    thresholds = second + [second[-1] + i for i in range(1, 2 * a + 1)]
    base = [first, second, [-x for x in thresholds]]
    rows = [[scale * x - (-1) ** i for i, x in enumerate(row)] for row in base]
    for i, extra in enumerate((r - a, s - b, t - a - b)):
        for _ in range(extra):
            # The greater of the two new values is below all old entries in
            # its own row and gives a negative sum with every other pair.
            other_max = sum(max(row) for j, row in enumerate(rows) if i != j)
            greater = min(min(rows[i]) - 2 * scale, -other_max - 2 * scale)
            if i == 2:
                rows[i].extend((greater, greater - scale))
            else:
                rows[i][:0] = [greater - scale, greater]
    expected = -scale * abs(r + s - t) - (4 * a + 4 * b + 3)
    if alternating_sum(rows) != expected:
        raise ArithmeticError("The sharpness family has the wrong objective.")
    return rows


def sharpness_test():
    count = 0
    for r, s, t in product(range(4), repeat=3):
        for scale in (8, 101):
            rows = monotone_sharp_family(r, s, t, scale)
            verify_instance(rows)
            gaps = [abs(y - x) for row in rows for x, y in zip(row, row[1:])]
            if gaps:
                gap = min(gaps)
                if not scale - 2 <= gap <= scale + 2:
                    raise ArithmeticError((r, s, t, gap, scale))
                if alternating_sum(rows) >= -abs(r + s - t) * gap:
                    raise ArithmeticError("Monotone margin failed.")
            count += 1
    print(f"Verified {count} members of the sharp monotone family (r,s,t from 0 to 3).")


def verify_instance(rows):
    certificate = make_certificate(rows)
    check_certificate(rows, certificate)
    fast, leaf, mass = fast_witness(rows)
    if check_certificate(rows, fast) != (leaf, mass):
        raise ArithmeticError("Fast and explicit certificate checks disagree.")
    if alternating_sum(rows) >= -best_prefix_bound(rows):
        raise ArithmeticError("A quantitative prefix bound failed.")


def small_cell_instances():
    # The companion checker supplies a witness from every feasible sign cell.
    # Here the original axioms and every individual elimination are checked afresh.
    from square_peg_cells import all_orders, boundary_equations, check_grid
    from square_peg_cells import monotone_grids, satisfies_equations
    for ks in ((3, 3, 1), (3, 3, 3)):
        grids = list(monotone_grids(ks))
        for orders in all_orders(ks):
            equations = boundary_equations(ks, orders)
            for grid in grids:
                if satisfies_equations(grid, equations):
                    rows = check_grid(ks, grid)[0]
                    yield tuple(tuple(row[j] for j in o) for row, o in zip(rows, orders))


def self_test():
    for k, expected in ((1, 1), (3, 2), (5, 8), (7, 42)):
        count = 0
        for row in permutations(range(k)):
            literal = first_axiom(row)
            if literal != rank_noncrossing(row):
                raise AssertionError(("rank test", row))
            if literal:
                signed = [sign(b - a) for a, b in zip(row, row[1:])]
                if sum(signed[::2]) != sum(signed[1::2]):
                    raise AssertionError(row)
                count += 1
        if count != expected:
            raise AssertionError((k, count))
    print("All row orders through length 7 passed the signed-rise identity.")
    cells = list(small_cell_instances())
    if len(cells) != 62:
        raise AssertionError(len(cells))
    for rows in cells:
        verify_instance(rows)
    print("Verified the original axioms and every deletion for all 62 small sign cells.")
    verify_instance(((-5,), (2,), (1,)))
    verify_instance(perturb_example())
    rng = Random(680627)
    maximum = 0
    for _ in range(30):
        rows = [list(row) for row in (perturb_example() if rng.randrange(2) else rng.choice(cells))]
        for _ in range(rng.randint(3, 11)):
            rows = [[4 * y for y in r] for r in rows]
            row = rng.choice(rows)
            j = rng.randrange(len(row))
            v, step = row[j], rng.choice((-1, 1))
            row[j:j + 1] = [v - step, v, v + step]
        maximum = max(maximum, *(len(row) for row in rows))
        verify_instance(rows)
    print(f"Verified 30 seeded higher-order instances; maximum row length {maximum}.")
    sharpness_test()


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--sharpness", action="store_true", help="verify the monotone extremal families")
    parser.add_argument("--fast", action="store_true", help="construct a witness using only axiom (i)")
    parser.add_argument("--rows", help="three JSON arrays, fractions may be quoted")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if args.sharpness:
        sharpness_test()
        return
    if args.rows:
        data = json.loads(args.rows, parse_float=Fraction)
        rows = tuple(tuple(Fraction(x) for x in row) for row in data)
    else:
        rows = perturb_example()
    if args.fast:
        certificate, leaf, mass = fast_witness(rows)
    else:
        certificate = make_certificate(rows)
        leaf, mass = check_certificate(rows, certificate)
    for k, batch in enumerate(certificate, 1):
        terms = []
        for e in batch.edges:
            terms.append(f"row {e.row + 1} ({e.left}, {e.right})")
        print(f"Batch {k}, edge parity {batch.parity}: " + ", ".join(terms))
    print(f"Q = ({' + '.join(map(str, leaf))}) - {mass} = {alternating_sum(rows)}")
    print(f"The leaf triple has sum {sum(leaf)} (negative for all inputs satisfying axiom (ii)).")
    print(f"Best one-color prefix margin: {best_prefix_bound(rows)}")


if __name__ == "__main__":
    main()
