{
  "action": "deepen",
  "reason": "The first uncovered multiplicity pattern in C₃⁷ reduces to the previous search’s depth-six frontier: 13 pairs give the same seven systematic free columns and the same tag constraints. This makes an exhaustive test possible without guessing a support.",
  "hypothesis": {
    "idea": "Test every sequence U²·a·b·c with |U|=13 and a,b,c distinct. This covers all critical-length sequences with exactly three odd multiplicities.",
    "why": "Put h=ΣU and t=−h−a−b. If t=0, U·a·b is already a 15-zero. Otherwise normalize t=e₇ and write Uᵢ=(uᵢ,xᵢ). On C={v: Σvᵢ=0, Σvᵢuᵢ=0}, let f(v)=Σvᵢxᵢ, and let p,m count entries 1,2. Avoidance requires f(v)=0 when p=m: starting with one copy per index, deviations ±v preserve length 13, and one sign realizes t if f(v)≠0. It also requires f(v)≠0 when p+2m=15 or 2p+m=15, since otherwise the pairs alone supply a 15-zero. Thus dim C≥6, but dim C≥7 would give a forbidden length-14 tagged code by padding with a zero coordinate. Only dimension six remains.",
    "compute": "Recover or regenerate the reported 30 depth-six survivors (C,f), retaining all inequivalent tags. For each, take the all-ones vector and six complementary rows as a basis of C⊥ to recover the projected points uᵢ; take any extension of f for the tag row x. Other basis and extension choices are affine coordinate changes fixing t and preserve 15-zeros. Precompute the exact indexed sum counts Pⱼ(y) for j=12,…,15 from U². Enumerate a,c∈F₃⁷ with b=−h−t−a and distinct singletons. The exact certificate is N₁₅=Σ_{J⊆{a,b,c}} P_{15−|J|}(−ΣJ). Retain the full sequence for any zero count; otherwise report the minimum and the number of cases tested."
  }
}
