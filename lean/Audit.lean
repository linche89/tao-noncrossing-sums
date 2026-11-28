import Tao68
import Lean.Util.CollectAxioms

/-! Run with 'lake env lean Audit.lean' after building the library.
Check transitive dependencies of the public theorems against an allowlist. -/

#check Tao68.conjecture_6_8
#check Tao68.corollary_5_min_gap
#check Tao68.coefficient_one_optimal

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[`Tao68.conjecture_6_8, `Tao68.corollary_5,
      `Tao68.corollary_5_min_gap, `Tao68.coefficient_one_optimal,
      `Tao68.indexed_row_iff, `Tao68.indexed_boxes_iff,
      `Tao68.taoRow_iff_nodup_rowOK, `Tao68.taoBoxes_iff_finite_nonzero_boxRows,
      `Tao68.marked_no_mixed_infinities,
      `Tao68.PeelingSystem.value_neg_by_batches] do
    let env ← getEnv
    unless env.contains name do
      throwError "Missing declaration: {name}"
    let used ← collectAxioms name
    for ax in used do
      unless allowed.contains ax do
        throwError "{name} depends on an unapproved axiom: {ax}"
    logInfo m!"{name}: {used}"
