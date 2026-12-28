import RM_Hodge
open Lean Meta Elab Command

/-!
# Audit of the RM Hodge chain

2. A direct scan: every declaration of the namespaces `RMHodge` and `RMLogic` is checked for a
   constant of the `Classical` namespace in its own statement or proof term (paper, Section 2: excluded
   middle and description enter only as the named hypotheses of `RM_Logic.lean`). Uses of
   `Classical.choice` inside Mathlib (real numbers, `ENNReal`, cardinalities, analytic functions)
3. The list of hypotheses of `RMHodge.hodge`: what the theorem assumes.
-/

elab "#rm_direct_scan" : command => do
  let env ← getEnv
  let mut decls : Array Name := #[]
  let mut hits : Array (Name × Name) := #[]
  for (n, ci) in env.constants.toList do
    let s := n.toString
    if s.startsWith "RMHodge." || s.startsWith "RMLogic." then
      unless n.isInternal do
        decls := decls.push n
      let used := ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
      for c in used do
        if c.toString.startsWith "Classical." then hits := hits.push (n, c)
  logInfo m!"declarations scanned: {decls.size}; direct uses of Classical.*: {hits.size} {hits}"

#rm_direct_scan

#print axioms RMHodge.hodge
#print axioms RMHodge.tate
#print axioms RMHodge.step1
#print axioms RMHodge.step2
#print axioms RMHodge.tate_middle
#print axioms RMHodge.exists_closed_preimage
#print axioms RMHodge.closed_of_closer_pow
#print axioms RMHodge.closed_le_alg_of_levels
#print axioms RMHodge.depth_mem
#check @RMHodge.hodge
