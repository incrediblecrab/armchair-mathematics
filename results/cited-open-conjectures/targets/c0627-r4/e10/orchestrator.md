{
  "action": "deepen",
  "reason": "The remaining W=16 reserve case needs no cap census. If Σ₁₀ and Σ₁₁ are full, then Σ₆ is full by token complementation. Among 20 reserves, the Davenport bound D(C₃⁵)=11 gives a zero-residue block of length 3, 6, or 9. Length 3 or 6 completes to 36 using 11 or 10 tokens. After a length-9 block, 11 reserves remain: a second block of length 3 or 6 works alone, and a second length-9 block combines with the first and six tokens. This excludes every such profile regardless of reserve placement.",
  "hypothesis": {
    "idea": "Use disjoint zero-residue reserve blocks to eliminate fourteen-carrier profiles before enumerating reserve placements or lifts.",
    "why": "Repeatedly applying the same Davenport bound produces blocks of 3u indices, u∈{1,2,3}, until at most ten reserves remain. A union of blocks can complete to nine or 36 terms even when no individual block can.",
    "compute": "For W=14,15,16, include h=14 cap profiles and retain only twelve-token misses. Starting with 68−3W reserves, enumerate possible block-size lists under the stopping rule. For each list assign each block an unknown divided lift sum bᵢ∈F₃⁴. For every nonempty subset J put m=Σⱼ∈J uⱼ and require −Σⱼ∈J bⱼ to lie outside Σ₁₂₋ₘ∪Σ₃₋ₘ, omitting infeasible token sizes. Discard a list immediately if any such union is full; test the remaining constraints exactly. If every list is impossible, the profile is excluded for all lifts. A surviving assignment is only a filter, not a counterexample."
  }
}
