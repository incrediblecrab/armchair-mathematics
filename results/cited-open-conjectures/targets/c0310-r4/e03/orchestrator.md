{
  "action": "extremes",
  "reason": "The exhaustive search covers modest rank and excess, but growing rank with a large, uneven column gap remains largely untested. Exact residue-class sums can screen that regime without expanding every minor in full.",
  "hypothesis": {
    "idea": "Test anchored minors with column partitions λ=(L,1^h), so rank, gap size, and hook height can vary independently. Include λ=∅ at each rank as a control.",
    "why": "For D(t)=det[f_{i+j}(t)] of degree S and positive integers p,q, reducing q^S D(pt/q) modulo t^m−1 gives residue sums R_j=Σ_{k≡j mod m} d_k p^k q^{S−k}. A negative R_j guarantees a negative ordinary coefficient. Varying p/q changes which degrees dominate each sum; a nonnegative sum does not exclude a witness.",
    "compute": "Start with r=12,20,32; L=r,4r; h=0,⌊r/2⌋,r−1; and p/q=1,1/2,1/8. Compute the determinant with entries P_{i+j+1,1}(q,pt) modulo t^m−1, starting at m=16 and 64. If a residue is negative, double m: its two child sums add to the parent, so at least one stays negative. Follow that child until it contains a single degree k, then independently recompute and report I,J,k and the exact unscaled coefficient d_k."
  }
}
