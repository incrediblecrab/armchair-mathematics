[
  {
    "idea": "Test F₄(2) on cosets of H = D₄(2):S₃, the normalizer of the long-root D₄ subsystem.",
    "why": "The B₄(2) calculation does not settle this action. B₄(2) contains K = D₄(2):2, but H also contains triality elements cycling the three eight-dimensional D₄ modules. Those elements can meet classes missed by B₄(2).",
    "compute": "Use the ordinary character tables of H and F₄(2) to fuse H-classes into F₄(2). Sum 1/|C_G(g)| over target classes outside the fusion image. Use a documented fusion; if only possible fusions are available, accept an exact value only if every admissible map gives the same mass.",
    "progress_signal": "First sum the known B₄(2)-missing classes of order coprime to 3. They also miss H: every element of H of such an order is H-conjugate into K. A subtotal at least 89/325 excludes H immediately; a smaller subtotal leaves the full fusion test necessary."
  },
  {
    "idea": "Test Co₁ separately on each of the three nonzero vector orbits of the binary Leech module Λ/2Λ.",
    "why": "One 24-dimensional representation gives three distinct transitive actions, with stabilizers Co₂, Co₃ and 2¹¹:M₂₄. A class can have fixed vectors in one orbit but none in another, so the presence of eigenvalue 1 alone can conceal a low derangement proportion.",
    "compute": "Label the 24-bit vectors by generator orbits. For one standard matrix representative g of each Co₁ class, row-reduce g−I over F₂ and enumerate its kernel until all three nonzero orbit labels appear or the kernel is exhausted. For each orbit separately, sum the class sizes for which its label was absent.",
    "progress_signal": "The nonzero orbit sizes must be 98,280, 8,386,560 and 8,292,375. For any one orbit, its absent-class list and integer size sum D certify a counterexample exactly when 325D < 89|Co₁|. No subgroup fusion is needed."
  },
  {
    "idea": "Test A_(q+1) on cosets of H = A_(q+1) ∩ PΓL₂(q), for q = 8, 9, 16, 25, 27 and 32.",
    "why": "Here the stabilized object is a projective-line structure, not a subset or a block partition. Nonsplit torus elements and field automorphisms both preserve that structure while contributing different cycle types. The q = 8 case tests A₉ without reconstructing its marks.",
    "compute": "Enumerate the semilinear fractional transformations on the q+1 points, retain the even permutations, and record the alternating-group classes met. For cycle multiplicities mᵢ put z = ∏ i^(mᵢ)mᵢ!. A met unsplit type contributes 2/z to covered mass. For distinct odd cycle lengths, use the parity of a conjugator to a canonical representative to distinguish the two halves, each worth 1/z.",
    "progress_signal": "Even the largest ambient semilinear subgroup in this list has only 163,680 elements before parity filtering. For each q, the exact covered mass S gives δ = 1−S; a class list with S > 236/325 certifies a counterexample."
  }
]
