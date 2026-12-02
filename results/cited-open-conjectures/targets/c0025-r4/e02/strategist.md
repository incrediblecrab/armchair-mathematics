[
  {
    "idea": "Test F₄(2) on the 69,888 cosets of its standard B₄(2) subgroup H ≅ Sp₈(2).",
    "why": "Only the prime 13 divides |G| but not |H|. There is also a reason to expect broad coverage of semisimple classes: modulo W(D₄), the Weyl-group action is S₃ on three points, where only the two 3-cycles derange. The question is whether the corrections at q = 2 push the proportion below 89/325.",
    "compute": "Use the GAP character tables of Sp₈(2) and F₄(2) with the class fusion for the actual embedding. Mark the ambient classes outside its image and sum their sizes to obtain D. If the fusion is ambiguous, resolve it by evaluating class representatives in the degree-69,888 permutation action rather than choosing a possible fusion.",
    "progress_signal": "The zero entries of the coset permutation character must be exactly the omitted classes, and its identity entry must be 69,888. Retain their labels and centralizer orders; 325D − 89|G| < 0 is the certificate."
  },
  {
    "idea": "Test Ω₇(3) and Ω₉(3) on each of their two orbits of nonsingular lines separately.",
    "why": "Every odd-dimensional determinant-one isometry has a +1 eigenvalue. Its +1 eigenspace can supply a line of the required norm type, and its −1 eigenspace gives a second chance. Counting the two norm types together would conceal a counterexample confined to one transitive action.",
    "compute": "Enumerate SO_d(3) classes for d = 7, 9 and retain those of trivial spinor norm. For each representative g, restrict the quadratic form to ker(g−I) and ker(g+I). Over F₃ a restriction of rank zero represents neither nonzero value, rank one represents one, and rank at least two represents both. For each a = 1, 2, sum the sizes of classes where neither restriction represents a. Using whole SO classes is exact even when they split in Ω, since the test is SO-invariant.",
    "progress_signal": "The retained class sizes must sum to |Ω_d(3)|. The two orbit degrees are 351 and 378 for d = 7, and 3240 and 3321 for d = 9. Each orbit gets its own omitted-class list, D, and signed comparison 325D − 89|Ω_d(3)|."
  },
  {
    "idea": "Test PSU_d(2), for 4 ≤ d ≤ 10, on unordered orthogonal decompositions into nonsingular lines.",
    "why": "An element can fix a decomposition while cycling every line in it. The monomial stabilizer therefore catches classes missed by line stabilizers, and over F₄ its class coverage can be computed without constructing the coset action.",
    "compute": "Enumerate partitions of d with each part r labelled by a cycle product w in F₄×. Keep those with product of labels 1, the determinant-one condition in characteristic two. Each labelled cycle gives a cyclic block with polynomial t^r−w. Deduplicate the resulting rational canonical forms, which determine conjugacy in the full unitary isometry group U. Sum 3/|C_U(g)| over the distinct forms using unitary centralizer orders. This is the exact fixed-decomposition proportion in SU: the U-frame stabilizer realizes all three determinants, so SU is transitive on frames. Projectivizing does not change the proportion.",
    "progress_signal": "A complete sum S > 236/325 gives δ = 1−S < 89/325. Retain the dimension, deduplicated forms and centralizer orders so the result can be checked without counting any class twice."
  }
]
