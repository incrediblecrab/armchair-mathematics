{
  "action": "deepen",
  "reason": "Test the plus-type quadratic-refinement action of Sp(2m,2) beyond the checked ranks m=3–6. An exact count is available without character tables or permutation enumeration.",
  "hypothesis": {
    "idea": "Search for a violation starting at m=7 by counting elements that preserve minus-type refinements but no plus-type refinement.",
    "why": "Fix a minus-type form Q and take g in O(Q). Its invariant refinements are Q+B(v,·) for v in F=Fix(g), where B is the polar form. Such a refinement has plus type exactly when Q(v)=1. Every symplectic element preserves some refinement, so a plus-action derangement with dim F=r preserves exactly 2^r minus forms. Double counting therefore gives δ as the average over O(Q) of 2^(−dim F) times the indicator that F is totally singular.",
    "compute": "Use subspace Möbius inversion. For each isometry type U embeddable in the ambient minus space, including degenerate types, let d=dim U and let s_r(U) count its totally singular r-subspaces. Its contribution to δ is [1/|O(U)|] Σ_r s_r(U) 2^(−r) (−1)^(d−r) 2^binom(d−r,2); the prefactor follows from Witt extension and orbit–stabilizer. Sum exactly, cross-check against the known small ranks, then test m=7 through 40 by the sign of 325δ−89. Retain the type-by-type sum for the first negative sign; if none occurs, report the tested range rather than claiming a family bound."
  }
}
