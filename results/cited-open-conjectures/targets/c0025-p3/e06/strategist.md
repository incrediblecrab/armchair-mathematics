[
  {
    "idea": "Test the Thompson group Th and the Lyons group Ly acting by conjugation on their involutions.",
    "why": "Each group has a single involution class, so the action is transitive. Every even-order element fixes its involution power. An odd-order element also fixes a point exactly when its centralizer contains an involution, so the entire derangement count can be read from the ambient character table alone.",
    "compute": "For each GAP character table, verify that exactly one class has order 2. Take I to be the class indices with odd SizesCentralizers entries and compute D = sum(SizesConjugacyClasses(G)[i] for i in I). No subgroup fusion or coset enumeration is needed.",
    "progress_signal": "Return the odd-centralizer class labels and sizes for each group. They are the complete missed-class list, not a lower bound: 325D < 89|G| certifies a counterexample; otherwise that action is excluded."
  },
  {
    "idea": "Test F₄(2) on the 69,888 cosets of its subsystem subgroup Sp₈(2), rather than on a parabolic.",
    "why": "The F₄ Weyl group acts as S₃ on the three cosets of the subsystem Weyl group, so only one third of Weyl elements miss every coset. That is just 58/975 above the target. At q = 2 the Weyl fraction is not the group proportion: nonregular and mixed classes must be counted.",
    "compute": "Use the stored Sp₈(2) → F₄(2) class fusion identified in Burness–Tong-Viet, Proposition 3.9. Deduplicate its image, take the complement in the ambient class indices, and sum the ambient sizes there to obtain D.",
    "progress_signal": "Check the subgroup index is 69,888 and the complement has the published 33 classes. The decisive output is those classes’ total size and the sign of 325D − 89|F₄(2)|, not the class count."
  },
  {
    "idea": "Test Sp₈(2) on the 13,056 cosets of S₁₀ embedded via its binary fully deleted permutation module.",
    "why": "On the even-weight subspace of F₂¹⁰ modulo the all-ones vector, the dot product induces a symplectic form. The usual weight/2 quadratic refinement does not descend: it takes value 1 on the all-ones vector. This gives a different stabilizer from the orthogonal groups tested in the log.",
    "compute": "Construct one induced matrix for each of the 42 cycle partitions of 10. Identify its Sp₈(2)-class in the action on the 255 nonzero vectors; use symplectic conjugacy, not just Jordan form. For the distinct hit classes C, compute D = |Sp₈(2)| − sum(|C|).",
    "progress_signal": "The two order-17 classes must be missed: each has centralizer 17 and S₁₀ has no element of order 17. Their mass is 2/17, so this action violates the bound exactly if the remaining missed classes have total mass strictly below 863/5525."
  }
]
