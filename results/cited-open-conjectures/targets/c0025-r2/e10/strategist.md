[
  {
    "idea": "Test G₂(4) on the 416 cosets of the Hall–Janko subgroup J₂.",
    "why": "The cyclic maximal tori of orders 13 and 21 give a tight starting count. Each has normalizer index 6 over the torus, and J₂ has elements of neither order. Their generators therefore contribute exactly 12/(6·13) + 12/(6·21) = 68/273 to the derangement proportion, leaving just 13/525 before the proposed bound.",
    "compute": "Use the ATLAS degree-416 permutation representation. For one representative of each G₂(4) class, count fixed points on the 416 letters; sum the class sizes with count zero. Record the zero classes and check that all class sizes sum to 251596800.",
    "progress_signal": "The action is a counterexample exactly if the additional zero classes, beyond orders 13 and 21, have total mass strictly below 13/525. A single additional zero class of at least that mass rules it out."
  },
  {
    "idea": "Test Co₁ on antipodal pairs of Leech lattice vectors, separately for norm squared 4 and 6. The stabilizers are Co₂ and Co₃, respectively.",
    "why": "Both stabilizers contain every prime divisor of |Co₁| except 13. Unlike the coordinate-frame action already tested, an element fixes a pair whenever a lift sends a vector of the specified norm to itself or its negative. An eigenvalue of either sign alone does not establish a hit: the norm matters.",
    "compute": "Use the embedding-specific Co₂ → Co₁ and Co₃ → Co₁ class fusions in GAP's Character Table Library. For each fusion separately, mark its image and sum the sizes of all Co₁ classes outside it. Check the induced trivial characters at the identity against the action degrees 98280 and 8386560.",
    "progress_signal": "For either norm, witnessed hit classes of mass greater than 236/325 force a violation. Finish that fusion to report the complete missed-class list, D, and 325D − 89|Co₁|. Do not combine hits from the two norms."
  },
  {
    "idea": "Test Sp₈(2) on the 13056 cosets of S₁₀ embedded through its fully deleted binary permutation module.",
    "why": "This S₁₀ preserves the symplectic form but no quadratic form on the quotient, so the quadratic-form actions in the log do not cover it. The stabilizer contains every prime divisor of |Sp₈(2)| except 17, and its entire class image can be recovered from just the 42 partitions of 10.",
    "compute": "For each partition, act by a permutation of that cycle type on the even-weight subspace of F₂¹⁰ modulo the all-ones vector. In a symplectic basis for the induced dot product, identify the resulting matrix's Sp₈(2) class by exact group conjugacy. Deduplicate the hit classes and subtract their sizes from |Sp₈(2)| = 47377612800. Equal characteristic polynomials alone are not a fusion test.",
    "progress_signal": "The two order-17 classes must both be missed, contributing 2/17 as a check. Once all 42 types are mapped, the complementary class list certifies the exact D; a counterexample requires 325D < 89·47377612800."
  }
]
