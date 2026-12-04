{
  "action": "deepen",
  "reason": "At (d,m,r)=(3,4,9), one linkage argument could eliminate every length-35 residual lying on a quadric, including nonreduced residuals. This would narrow the 46-point search without assuming symmetry.",
  "hypothesis": {
    "idea": "Every length-19 scheme T in a finite cubic base in P⁴ has H_T(2)≥10.",
    "why": "If the length-35 residual Y lay on a quadric, linking it by (2,3,3,3) would give length(T)=54−35=19 and H_T(2)=14−35+H_Y(4)≤9. Thus the hypothesis would force I_Y(2)=0.",
    "compute": "Assume H_T(2)≤9 and take six independent kernel quadrics V. If their ideal has height at least three, link by (2,2,2,3): the residual has length 5 but H(2)≤12−19+9=2, impossible. Height one is impossible since multiples of a linear form span only five quadrics. At height two, justify that a nondegenerate integral surface in P⁴ has at most three independent quadrics; a degenerate nonplane component must then be a quadric surface whose six quadrics cut it out, giving length(T)≤18. For a plane component (L,M), put k=dim(V∩LS₁), so 2≤k≤5. Split T first by L, then split its hyperplane section by M. Verify scheme-theoretically that the two colon residuals lie in P^(4−k) and P^(k−3), respectively: the latter is cut by the 6−k independent restricted quadrics after division by M. The plane section has length ≤9, and the two residual length caps sum to at most 9 in every case, contradicting length 19."
  }
}
