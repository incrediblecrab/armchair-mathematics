{
  "action": "team",
  "reason": "Three family-wide tests are available. The alternating-group test can close an entire simple family, the transpose test can replace bounded matrix searches, and a rank-one quotient can detect graph-field collisions for the original twist rather than just a power of it.",
  "hypothesis": {
    "idea": "Exclude composite twists by finding either a distinct commuting conjugate or a nonlatin conjugacy-class image in a smaller group.",
    "why": "A distinct commuting conjugate gives two equal entries in the row at α. For the image test, if α stabilizes K ◁ H ≤ T, the action of H⟨α⟩ on H/K maps the subquandle α^H onto the conjugacy class of the induced automorphism under Inn(H/K). A nonlatin image therefore excludes the parent.",
    "compute": "1. For T=A_n, n≠6, put m=|α| and represent α in S_n. Every unit power is S_n-conjugate to α, and at least φ(m)/2 are A_n-conjugate by the index-two normalizer bound. For composite m with φ(m)≤2, check m=4,6: an even-length cycle gives an odd centralizer element, so an inverter can be chosen even. A₆ is already covered by PSL₂(9). 2. For α=Aτ in type A, apply the matrix congruence-to-transpose theorem to obtain tAtᵀ=Aᵀ. This conjugates α to α⁻¹. Use det(t)=±1 to put t in SL in odd dimension or characteristic two; in the remaining cases test determinant correction by an isometry of A rather than assuming PSL fusion. 3. For pinned graph-field twists of split groups, seek a stable root SL₂ or a diagonal SL₂ on an orbit of commuting roots. Compute the action of α itself on the PSL₂ quotient, starting with the highest-root subgroup for the A₂ diagram swap. Invoke the existing PSL₂ exclusion only after verifying that the induced automorphism is nonidentity and covered by that exclusion."
  }
}
