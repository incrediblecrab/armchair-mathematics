{
  "action": "deepen",
  "reason": "Size 14 is the first open size. A factorization at any shared dominance-prefix sum would rule out a whole class of smallest counterexamples in every size and focus the size-14 search on the remaining pairs.",
  "hypothesis": {
    "idea": "Write C(λ,μ;k) for the normalized coefficient. Suppose the first r parts of λ and μ have equal sum, with r<ℓ(μ). Set w=λᵣ, let α and β be their first r parts with w subtracted from each, and let γ and δ be their respective tails. Then C(λ,μ;k)=C(α,β;k) C(γ,δ;k) ∏_{1≤i≤r,1≤j≤w}[k(λᵢ−j)+λ′ⱼ−i+1]ₜ.",
    "why": "In the branching rule, the component of maximal degree in the first r variables forces the intermediate partition to be the first r rows. Show that this component factors into the monic polynomials for the top and tail, for both Macdonald and Hall–Littlewood P. Dominance at r−1 gives μᵣ≥w, so the common rectangle can be removed from both top shapes. Restoring integral normalization leaves exactly the displayed full-shape hooks, with no denominator.",
    "compute": "Verify the branching argument and cross-check the identity against the size≤13 matrices. Then exhaust size 14: use the identity at every proper prefix equality, apply the existing column and complement reductions, and run exact finite divisions and all-k band/gap certificates on the uncovered pairs. A failed sufficient certificate is not a counterexample: isolate an actual negative coefficient at explicit (λ,μ,k,d) and recompute it independently by Schur Gram–Schmidt."
  }
}
