[
  {
    "idea": "Test McL on the 275 vertices of the McLaughlin graph, with stabilizer PSU₄(3), rather than the logged stabilizer M₂₂.",
    "why": "The only prime dividing |McL| but not |PSU₄(3)| is 11. Its two classes contribute 2/11, leaving room for a counterexample if the other derangement classes contribute less than 329/3575.",
    "compute": "The rank-three graph action has permutation character π = 1 + χ₂₂ + χ₂₅₂: its two nonconstant adjacency eigenspaces have dimensions 22 and 252. Evaluate π on the McL character table and sum the sizes of classes where π vanishes. The degree-275 Atlas permutation generators give an independent way to check the zero classes directly.",
    "progress_signal": "List the zero classes other than 11A and 11B and their exact total mass. Comparing that sum with 329/3575 decides this action; equality is not a violation."
  },
  {
    "idea": "Test PSUₙ(2) on unordered orthonormal frames for n = 4 and 5, of degrees 40 and 1408 respectively.",
    "why": "An element can fix a frame while permuting every line in it, so eigenline tests do not detect all fixed frames. The monomial stabilizer misses only the prime 5 at n = 4 and only 11 at n = 5; the corresponding forced masses are just 1/5 and 2/11.",
    "compute": "Enumerate nonsingular lines in F₄ⁿ for the standard Hermitian form, then enumerate sets of n pairwise perpendicular lines. These form one SUₙ(2)-orbit: rescaling one frame vector adjusts the determinant without changing the frame. Both centers are trivial. Compute conjugacy classes in the action on lines; for each representative test whether it preserves any enumerated frame setwise. Sum the sizes of classes preserving none to obtain D.",
    "progress_signal": "Recover 40 and 1408 frames before counting. Beyond the forced prime classes, the remaining derangement mass must be strictly below 24/325 at n = 4 or 329/3575 at n = 5. Retain the class sizes and 325D − 89|G| for each action."
  },
  {
    "idea": "Test E₈(2) on cosets of the Bourbaki P₈ parabolic, whose Levi subgroup has type E₇.",
    "why": "All four primes used against E₇(2)/P₇ in the log occur in this larger stabilizer. This action also admits an exact test without an E₈(2) character table: if a semisimple part s fixes a parabolic P, its commuting unipotent part fixes one too. Indeed, the C_G(s)-orbit of P has odd size because its stabilizer is a parabolic of the connected centralizer.",
    "compute": "Use CHEVIE Weyl-class representatives. In E₈ coroot coordinates form T_w = ker(2w − I) on (Q/Z)⁸ by Smith normal form. First enumerate these kernels for Levi Weyl classes in W(E₇), marking each point by its representative in the closed E₈ affine alcove. Then for each W(E₈) class count the unmarked points m_w in T_w. Connected semisimple centralizers make alcove matching an exact test for conjugacy into the rational Levi. Maximal-torus averaging gives δ = Σ_w m_w/(|T_w|·|C_W(w)|). There are 112 parent Weyl classes and at most 6561 points per kernel; do not enumerate W(E₈).",
    "progress_signal": "Save the integer rows (|C_W(w)|, |T_w|, m_w). A partial sum reaching 89/325 excludes this action immediately; only the full sum strictly below it certifies a counterexample. Otherwise the logged Tits equality remains evidence for sharpness, not a universal proof."
  }
]
