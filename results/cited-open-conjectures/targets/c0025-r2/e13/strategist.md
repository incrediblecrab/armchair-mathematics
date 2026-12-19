[
  {
    "idea": "Test Fi22 on the 14,080 cosets of H = Ω₇(3), the subgroup denoted O7(3) in the ATLAS.",
    "why": "H contains every prime divisor of |Fi22| except 11. The logged Fischer-group exclusion concerns an involution centralizer, not this orthogonal subgroup. The two Ω₇(3) embeddings are exchanged by an outer automorphism, so one exact computation tests both without pooling their class images.",
    "compute": "Use the ATLAS degree-14,080 permutation representation for one embedding. Equivalently, take its embedding-specific H-to-Fi22 class fusion in GAP and induce the trivial character to obtain π. Check π(1) = 14080 and Σ_C |C|π(C) = |Fi22|. Sum D = Σ_{π(C)=0} |C| over the parent classes.",
    "progress_signal": "Report the zero classes, D, and 325D − 89|Fi22|. A negative integer certifies a counterexample; a nonnegative one excludes both embeddings."
  },
  {
    "idea": "Test Sp₆(4) on the norm-one vectors of its eight-dimensional spin module, with stabilizer G₂(4) and degree 16,320.",
    "why": "Here 17 is the only prime dividing the parent order but not the stabilizer order. The relevant fixed space is in the spin module, not the natural six-dimensional module, so neither the logged subspace tests nor the calculation for G₂(4)/J₂ decides this action.",
    "compute": "For the natural symplectic module V, construct the spin module as ker(contraction: Λ³V → V)/(V ∧ ω), where ω is the symplectic bivector. Compute its invariant quadratic form Q. For each Sp₆(4) class representative g, restrict Q to ker(g−1) on the spin module. The class misses precisely when all basis values and all pairwise polar products vanish: otherwise a vector of nonzero norm rescales to norm one over F₄.",
    "progress_signal": "Verify the norm-one orbit has size 4³(4⁴−1) = 16,320. The restriction test gives a hit or miss for every class, including mixed-order classes; sum the missed class sizes and compare 325D with 89|Sp₆(4)|."
  },
  {
    "idea": "Test the simple group G = ²E₆(2) on G/F₄(2), using the standard F₄(2) fixed by an outer diagram involution t.",
    "why": "This tests an exceptional nonparabolic subgroup, not either B₄ embedding in F₄. At q = 2 the stabilizer contains every parent prime except 11 and 19. The outer involution also gives an independent way to verify the odd-order part of the certificate.",
    "compute": "Use the embedding-specific F₄(2)-to-G character-table fusion to mark the hit classes. Cross-check odd-order classes using power maps in A = G:⟨t⟩: for g of odd order m, its class hits C_G(t) exactly when some outer element x of order 2m has x² A-conjugate to g and xᵐ A-conjugate to t. Indeed, if g commutes with t, take x = g^((m+1)/2)t. The A-class of t is already its G-class.",
    "progress_signal": "Require agreement of the two odd-order masks, then include every even-order class from the fusion. Compute D and 325D − 89|G| using class sizes of the simple group only. A below-target odd-order subtotal is not evidence against the bound."
  }
]
