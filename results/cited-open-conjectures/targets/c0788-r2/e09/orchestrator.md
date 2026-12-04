{
  "action": "deepen",
  "reason": "Target unrestricted n=15. Earlier searches excluded particular 29-point families, but not arbitrary sets. A mod-3 balance bound can reject thousands of row profiles at once before any horizontal coordinates are assigned.",
  "hypothesis": {
    "idea": "Every 29-point counterexample has a direction with score S=24P₁₅−4P₃−6P₅+T≤0, since the 24 scores sum to 360N. Test whether any such direction profile can be realized without a zero sum.",
    "why": "Group the 15 heights by j modulo 5. Within each block, sort the three row sizes indexed by height modulo 3. Every permutation of these rows is affine modulo 3, so for a fixed selection size k it merely permutes the three subset-sum counts. Their minimum therefore gives a balance bound valid for every ordering of all five blocks.",
    "compute": "For each block j and size k, compute m_t, the number of k-subsets with height sum t mod 3. Remove min_t m_t choices from each residue, leaving r_j(k)=Σ_t m_t−3min_t m_t residual choices. By coefficient DP with the r_j(k), count residual-only 15-subsets B and those among them with Σjk_j=0 mod 5, B₀. All other choices are balanced mod 3 at fixed mod-5 sum. Applying the score weight (4I₃−1)(6I₅−1) gives 3S≥6P₅−T−20B₀−8(B−B₀). Discard a sorted template only if this bound is strictly positive. Expand survivors, score exactly, and test nonpositive profiles by row-sumset pruning and exact horizontal search. For any proposed counterexample, return its 29 distinct coordinates and independently recompute N by integer subset DP."
  }
}
