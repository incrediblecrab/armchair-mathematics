[
  {
    "idea": "Test the coset action of G = ²E₆(2) on G/Fi₂₂ for the standard Fischer subgroup.",
    "why": "Fi₂₂ contains elements of every prime order in G except 17 and 19. Unlike the tested parabolics, it also contains elements of orders 11 and 13. The question is whether it meets the large G-classes of composite order, not just whether those orders occur.",
    "compute": "Use the two ordinary GAP character tables. First sum the sizes of G-classes whose orders do not occur in Fi₂₂. If that does not exclude the action, use the stored class fusion for the embedding, or constrain possible fusions by power maps and character restrictions. For each fusion separately, let D be the sum of the sizes of G-classes outside its image; never union the images of alternative maps.",
    "progress_signal": "The order screen excludes the action as soon as 325D ≥ 89|G| for the already missed classes. A counterexample requires 325D < 89|G| from a verified fusion, or the same exact D from every admissible fusion."
  },
  {
    "idea": "Test G = Ω₁₀⁺(2) on its orbit of anisotropic 2-planes.",
    "why": "An anisotropic plane has three nonsingular vectors. An element can stabilize the plane by cycling all three, even if it fixes no vector. The order-31 elements are forced derangements, but their Sylow normalizer is 31:5, so they contribute only 6/31.",
    "compute": "Use class representatives of O = O₁₀⁺(2), retaining those with rank(g−I) even. A plane is fixed pointwise exactly when there are fixed vectors u,v with Q(u)=Q(v)=Q(u+v)=1. A plane is fixed nonpointwise exactly when some nonsingular v has gv ≠ v, Q(v+gv)=1 and g²v in {v,v+gv}. These tests need only the 1023 nonzero vectors. Sum 2/|C_O(g)| over retained classes failing both tests; this weights even the classes that split in Ω correctly.",
    "progress_signal": "Recover 6/31 from the order-31 classes as a check. The decisive quantity is the additional missed mass: strictly less than 809/10075 gives a counterexample; equality only ties the Tits action."
  },
  {
    "idea": "Test Aₙ on k-subsets for 9 ≤ n ≤ 48 and 2 ≤ k < n/2, prioritizing even n.",
    "why": "These stabilizers are intransitive on the original letters, so neither the primitive-subgroup sieve nor the equal-block partition bound covers them. For even n, passage from Sₙ to Aₙ removes every n-cycle, an entire class of derangements for every k in the search.",
    "compute": "Make one pass over the partitions λ of each n with n−ℓ(λ) even. Starting with bit 0 set in B, update B ← B OR (B shifted left by j) for each cycle of length j. Bit k is set exactly when a union of cycles has size k. For every unset k, add n!/∏ⱼ(j^{mⱼ}mⱼ!) to Dₙ,ₖ, where mⱼ is the multiplicity of j. This counts both halves of a split class without separate fusion decisions.",
    "progress_signal": "Report the minimizing (n,k) and the exact margin 325Dₙ,ₖ − 89(n!/2). A negative margin gives the explicit action and certificate; a nonnegative minimum excludes every pair in the grid, not the untested degrees."
  }
]
