{
  "action": "deepen",
  "reason": "A branching bound could settle every degree d≥3m−4 for arbitrary n, not just fixed deficits. Combined with the existing low-degree method, it could also settle all degrees for the smallest short indices.",
  "hypothesis": {
    "idea": "Set E_t=P_{t+1}−xP_t. Prove k·p(t,k)≤[x^k]E_t≤(2t−1)·p(t,k). Since D=[x^d](P_{m−1}E_n−E_{m−1}P_n), these bounds give D≥0 term by term when d≥3m−4: every contributing short width i≤m−1 leaves long width d−i≥2m−3.",
    "why": "For the lower bound, appending the maximum accounts for xP_t. Inserting it in any of the first k slots of a width-k permutation preserves width k. For the upper bound, write the tableau count f^λ=a_λ+b_λ by corner deletion, where a_λ counts top-row deletions and b_λ sums lower-corner deletions. At width k, summing (f^λ)²−a_λ² gives [x^k]E_t. Rewrite each summand as 2f^λ b_λ−b_λ². Upward branching from μ gives total (t+1)f^μ, of which top-row addition takes at least f^μ; hence Σ f^λ b_λ≤t·p(t,k). Adding a bottom row to each μ gives Σ b_λ²≥p(t,k).",
    "compute": "Verify the branching argument, including nonremovable top corners and support endpoints. Then target a complete certificate for 2≤m≤10: only 13≤d<3m−4 remains between the two all-length bounds. For each such (m,d), use the existing moment-ratio cutoff for large n and exact convolution below it. Report the cutoffs, or the exact (m,n,d,A,B) if A<B."
  }
}
