{
  "action": "deepen",
  "reason": "Test matroids on finite quadrics and their truncations. Two hyperplanes of the same quadric can have different quadratic forms on restriction, so this family probes interacting nonuniform flats. The form types also give exact flat multiplicities without enumerating points.",
  "hypothesis": {
    "idea": "For odd q, take one column for each projective point [v] with Q(v)=0, where Q ranges over quadratic forms on F_q^n whose singular vectors span the space. Vary the radical dimension and both nondegenerate form types, then truncate to rank r. Look first for a root deficit in ranks 5–10.",
    "why": "A subspace U represents a flat of the untruncated matroid exactly when its singular vectors span U: its nondegenerate quotient must be zero or have positive Witt index. Thus the restrictions that contribute to the polynomial are selected by form type, not just dimension. Truncation varies which types survive without changing any lower interval.",
    "compute": "Tabulate J=W⁻¹ by subspace type. In U with radical R of dimension a, count T≤U by e=dim(T∩R) and its image S≤U/R. Each fixed S gives Gaussian(a,e)_q q^((a−e)dim S) lifts, with radical dimension e+dim rad(S) and the same nondegenerate quotient type as S. Count S by first choosing its totally singular radical L, then a nondegenerate subspace of L⊥/L using orthogonal-group orders. Retain the spanning types and compute J(U)=−Σ_{T<U}J(T)W_{dim U−dim T}, starting at J(0)=1. For each truncation use H*=Σ_{dim U<r}J(U)W_{r−1−dim U} over retained flats with multiplicity. Screen q=3,5,7,9,11 and n≤24 by exact square-free Sturm counts on G. For any deficit, specify a diagonal Q and r and independently reconstruct the polynomial from the characteristic kernel before reporting it."
  }
}
