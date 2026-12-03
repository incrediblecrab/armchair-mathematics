{
  "action": "deepen",
  "reason": "The evidence favors positivity. For the open benchmark (11,9,4) → (3⁸), just 24 more exact specializations supply every sample needed for a Newton certificate covering all k ≥ 129.",
  "hypothesis": {
    "idea": "Every remaining strip for this pair has nonnegative coefficients in a binomial basis after splitting at h = 128.",
    "why": "Write d = jk+h with 0 ≤ h < k. Only j = 1,…,20 need testing through the midpoint; j = 0 is known. Since deg_q F = 97, a term q^a t^i is active exactly when i < j or when i = j and a ≤ h. On each proposed region the active set is fixed, so [q^d]N_k is a polynomial of total degree at most 23.",
    "compute": "Compute N_k exactly for k = 129,…,152. For each j and each fixed h = 0,…,127, take forward differences in k−129 through order 23. For h ≥ 128 set h = 128+u, k = 129+u+w; the samples u,w ≥ 0 with u+w ≤ 23 give every mixed forward difference at the origin using the same 24 specializations. Nonnegative differences certify the entire regions. A negative difference is not a counterexample: refine that region, and verify any actual negative [q^d]N_k independently by (2.1), (1.1), and SSYT conversion."
  }
}
