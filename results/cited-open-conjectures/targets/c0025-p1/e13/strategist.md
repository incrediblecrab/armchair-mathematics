[
  {
    "idea": "Test G = ²E₆(2) on the conjugates of its standard graph involution σ, with stabilizer H = C_G(σ) = F₄(2).",
    "why": "This is not the P₂ action in the log. An element fixes a point precisely when it commutes with some G-conjugate of σ. The stabilizer contains elements of every prime order occurring in G except 11 and 19; the question is how much additional mass is missed among classes whose orders do occur in H.",
    "compute": "Use the CTblLib tables `F4(2)` and `2E6(2)`. Take the complement of the image of the stored H-to-G class fusion and sum the reciprocals of the G-centralizer orders there. If using `PossibleClassFusions` instead, accept a numerical result only if every admissible fusion gives the same sum; otherwise resolve the embedding before drawing a conclusion.",
    "progress_signal": "Record the missing class labels and centralizer orders for the actual embedding. Their sum below 89/325 certifies a counterexample. Classes of order divisible by 11 or 19 must appear in that list, providing an independent check."
  },
  {
    "idea": "Test G = PSL₂ₘ(2) = GL₂ₘ(2), for m = 3, 4, 5, 6, on the F₄-field structures on its binary module, with stabilizer ΓLₘ(4).",
    "why": "A fixed field structure need not commute with the element: the element can induce Frobenius on F₄. This second possibility covers binary classes missed by GLₘ(4), so testing only the linear subgroup can overestimate δ.",
    "compute": "Mark binary rational canonical forms from two lists. First restrict one representative of each GLₘ(4)-class to F₂. For the Frobenius coset, mark the forms of block matrices [[0,B],[I,0]] for B ranging over GLₘ(2)-class representatives: after scalar extension the semilinear map swaps two summands, and Shintani descent gives B as its norm class. Deduplicate the union and sum 1/|C_G(g)| over the unmarked binary forms.",
    "progress_signal": "Report the ambient class mass added by the Frobenius coset alone, counting overlap only once. A parameter m and a complete list of unmarked elementary-divisor types with reciprocal-centralizer sum below 89/325 give the certificate."
  },
  {
    "idea": "Test PSUₙ(2), for 5 ≤ n ≤ 9, on unordered orthogonal frames of nonsingular lines.",
    "why": "The nonsingular-line bound does not settle the frame action: an element can preserve a frame while permuting every member. Over F₄ each cycle on the frame also has three possible scalar products, so the frame stabilizer represents more classes than permutation cycle lengths alone detect.",
    "compute": "In the full isometry group U = GUₙ(2), enumerate partitions of n with each part d labelled by a ∈ F₄×. A labelled cycle is one cyclic block with polynomial Xᵈ−a; retain repeated factors to recover its Jordan blocks. Keep determinant-one types (product of labels equal to 1) and deduplicate by elementary divisors. If S is the sum of 1/|C_U(g)| over these types, then δ = 1−3S: the frame stabilizer surjects onto the determinant group of order 3, so SUₙ(2) is transitive on the same frames, and its center acts trivially.",
    "progress_signal": "The exact test is 3S > 236/325. For any hit, publish n and the labelled-cycle enumeration with its distinct unitary types and centralizer orders; this certifies the covered mass without constructing the coset space."
  }
]
