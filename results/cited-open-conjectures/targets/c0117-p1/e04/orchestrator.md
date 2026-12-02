{
  "action": "deepen",
  "reason": "A recurrence in the deficit could settle an infinite region where the observed margins shrink, rather than extending the finite sweep. It also gives a specific coefficient inequality to test independently.",
  "hypothesis": {
    "idea": "Prove nonnegativity at degree m+n−r for every r≥1, m≥2r+1, and n≥max(m,4r), by induction from deficit r to r−2.",
    "why": "Write Q_s(z)=z^s P_s(1/z), D_{m,n}=Q_{m−1}Q_{n+1}−Q_mQ_n, and g=n−m+1. The proposed identity through degree r is D_{m,n}=g z Q_{m−1}(2Q_n−(m+n−1)zQ_{n−1})+(m−1)²z²D_{m−1,n−1}. The bracket is nonnegative through degree r−1 if [z^k]Q_n≥n[z^{k−1}]Q_{n−1} for 1≤k≤r−1.",
    "compute": "Check the identity against exact rows, then derive it from the stable formula Q_s(z)≡Σ_h binom(s,h)²h! z^h(1−z)^{2s−2h−1} mod z^{r+1} for s≥2r, using Jacobi–Trudi and the rook-polynomial recurrence. Prove the bracket bound by marked insertions: into a size-(n−1) permutation of LIS n−k, insert at position p and value v with |p−v|≥k. These (n−k)(n−k+1) choices preserve the LIS, since a subsequence of length n−k+1 through the new point would require |p−v|≤k−1. Each output has at most 2k possible marks: every LIS meets every rank layer, so a deletable point must lie in a nonsingleton layer, and those layers contain at most 2k points total. Compare the insertion count with 2kn for n≥4k. If an auxiliary identity fails, check the original coefficient [z^r]D before treating the failure as evidence against the conjecture."
  }
}
