[
  {
    "idea": "Test F₄(2) on the 69,888 cosets of its standard B₄(2) subgroup H ≅ Sp₈(2).",
    "why": "The Weyl-group analogue gives a specific benchmark: W(F₄)/W(D₄) ≅ S₃, and W(B₄) is the preimage of a transposition subgroup. Exactly 1/3 of the Weyl group misses its conjugates. This is not a bound for F₄(2): at q = 2, nonregular and unipotent elements could lower the proportion by the 58/975 needed to reach equality.",
    "compute": "Use the ordinary GAP character tables and the class fusion for the B₄(2) embedding to induce the trivial character of H. Check that its degree is 69,888. If no fusion is stored, test possible fusions: a common zero-class mass settles the proportion; if masses differ, resolve the embedding using the actual coset representation.",
    "progress_signal": "Retain the zero-class labels and their centralizer orders c. Their exact sum Σ 1/c decides the case; a strict value below 89/325, not merely below 1/3, is a counterexample."
  },
  {
    "idea": "Test Ω₂ₘ₊₁(3), for m = 2, 3, 4, separately on each of its two orbits of nonsingular lines.",
    "why": "Every element has eigenvalue 1 because it is an odd-dimensional determinant-one isometry. The question is whether those forced eigenvectors disproportionately supply lines of one norm. Over F₃ the two nonzero norms distinguish the orbits, and a line can also be fixed through eigenvalue −1.",
    "compute": "Use matrix conjugacy-class representatives and class sizes in Ω itself, not SO. For each representative g, enumerate the nonzero vectors in ker(g−I) and ker(g+I) and record which values of the preserved quadratic form occur. Even the largest test uses only 3⁹ vectors per eigenspace. For each norm a, sum the sizes Dₐ of classes missing a in both spaces.",
    "progress_signal": "Check the two integers 325Dₐ−89|G| separately. A negative one identifies the dimension and norm orbit; the missing classes and their sizes certify it. Combining the orbits would not test a transitive action."
  },
  {
    "idea": "Test A₃ᵦ on unordered partitions into three blocks of size b, for 3 ≤ b ≤ 12.",
    "why": "Moving all three blocks can turn a derangement on b-subsets into an element fixing a partition. At b = 3, for example, every 9-cycle does this: that single cycle type accounts for 2/9 of A₉. The k-subset bound therefore cannot simply be transferred.",
    "compute": "Enumerate even cycle types λ of 3b. A partition is fixed exactly when one of three tests passes: the cycles pack into three bins of sum b; some cycles sum to b and every remaining cycle is even; or every cycle length is divisible by 3. These correspond to the identity, a transposition, and a 3-cycle on the blocks. Use subset-sum dynamic programming and sum 2/∏ᵢ(i^{mᵢ}mᵢ!) over types failing all three tests, where mᵢ is the multiplicity of i.",
    "progress_signal": "Keep the rejected types for the b giving the smallest exact sum. They certify the full derangement proportion, including split alternating classes since the fixed-partition test depends only on cycle type."
  }
]
