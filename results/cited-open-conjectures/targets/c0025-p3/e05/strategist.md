[
  {
    "idea": "Test G₂(4) on the 416 cosets of its sporadic subgroup J₂.",
    "why": "The missing orders 13 and 21 put this action close to the cutoff. Their cyclic tori have normalizer index 6 over the torus, so these orders contribute exactly 2/13 + 2/21 = 68/273. That leaves only 13/525 of the group between this subtotal and 89/325. The question is whether J₂ meets enough of the remaining classes.",
    "compute": "Take the degree-416 primitive permutation representation of G₂(4), checking that its order is 251596800 and its point stabilizer is J₂. For one representative of each conjugacy class, test whether it moves all 416 points. Record the order and size of every such class and sum the sizes to obtain D. No subgroup fusion is needed.",
    "progress_signal": "The classes of orders 13 and 21 should reproduce 68/273. A counterexample occurs exactly when all other derangement classes together contain fewer than 6230016 elements; equality only ties the Tits action."
  },
  {
    "idea": "Test PSUₙ(2), for 4 ≤ n ≤ 12, on unordered orthogonal frames of nonsingular lines.",
    "why": "A frame can be fixed even when none of its lines is fixed individually. Over F₄, a cycle of length k on the lines can have any scalar product a of order dividing 3 around the cycle. This lets the frame stabilizer meet classes that a single-line test would miss.",
    "compute": "In the full isometry group U = GUₙ(2), enumerate partitions of n with each part k labeled by a ∈ F₄×. Retain label product 1, the determinant-one condition. Each labeled cycle contributes a companion block for Xᵏ−a. Factor these polynomials with multiplicity and deduplicate by elementary divisors, not just characteristic polynomial. For each resulting U-class representative x, compute its unitary centralizer order. The exact covered proportion in PSU is S = 3 Σₓ 1/|C_U(x)|: the frame stabilizer realizes all three determinants, so SU is transitive on frames, and its center fixes every frame.",
    "progress_signal": "The frame indices at n = 4 and 5 should be 40 and 1408. A strict S > 236/325 at any n gives a certificate consisting of n, the distinct covered elementary-divisor types, and their centralizer orders."
  },
  {
    "idea": "Test Ω⁺₂ₘ(2), for m = 4, 5, 6, on one family of maximal totally singular m-spaces.",
    "why": "The two families are separate transitive actions. Small-field unipotent elements can stabilize maximal singular spaces, but a fixed space in the opposite family does not count. The family distinction can be handled exactly without computing how full orthogonal conjugacy classes split in Ω.",
    "compute": "Use Q(x,y) = x·y on E ⊕ E*, with dim E = m. Enumerate spaces W by R = W ∩ E and an alternating form on Ann(R): modulo R, W is the graph of the corresponding map Ann(R) → E/R. The parity of m−dim R labels the family. For each full orthogonal class C with rank(g−I) even, hence contained in Ω, test its representative g on the stored binary bases. Let b(C) be the number of families in which g fixes no space. Then D = Σ_C |C|b(C)/2 for either single-family action, because an isometry outside Ω exchanges the families.",
    "progress_signal": "Each family must contain respectively 135, 2295, and 75735 spaces. Retain the class sizes and b(C) values: a row with b(C) = 1 contributes half its size, not zero. The decisive comparison is 325D < 89|Ω|."
  }
]
