[
  {
    "idea": "Test F₄(2) on the 69,888 cosets of its full-rank subgroup H ≅ Sp₈(2).",
    "why": "The Weyl group W(F₄) acts as S₃ on three B₄ subsystems, so exactly 1/3 of its elements fix none. That is a benchmark, not a bound for F₄(2): at q = 2, nonregular elements can belong to several maximal tori. The question is whether this lowers the actual derangement proportion below 89/325 in a nonparabolic action.",
    "compute": "Use the GAP character tables S8(2) and F4(2). For a verified class fusion f belonging to one embedding, sum the F₄(2)-class sizes outside the image of f to obtain D. If the fusion is ambiguous, evaluate class representatives in the degree-69,888 coset representation and sum the sizes of classes with zero fixed points. Do not combine the images of different embeddings.",
    "progress_signal": "The certificate is the list of missed F₄(2) classes and their sizes. The sign of 325D − 89|F₄(2)| decides this action exactly; only a negative sign refutes the bound."
  },
  {
    "idea": "Test Ω₇(3) and Ω₉(3) on each of their two orbits of nonsingular lines, keeping the norm types separate.",
    "why": "Odd dimension and determinant one force a 1-eigenvector, and a −1-eigenvector can also span a fixed line. Over F₃ the norm of a nonzero vector is unchanged by rescaling. If the spinor-norm condition favors one nonsingular norm type, that orbit could have few derangements even when the other has many.",
    "compute": "Take matrix class representatives of SO_d(3), d = 7, 9, retaining precisely the classes of trivial spinor norm. For each representative g, record which of 1 and −1 are represented by Q on ker(g−I) or on ker(g+I), testing the two eigenspaces separately. Each has at most 3⁹ vectors. Weight the record by |SO_d(3)|/|C_SO(g)|. No class splitting calculation is needed: the test is constant on the whole SO-class.",
    "progress_signal": "Tabulate four integer counts: elements hitting neither norm, only 1, only −1, or both. For the norm-1 action, D is the first plus the third count; for norm −1 it is the first plus the second. Compare each 325D with 89|Ω_d(3)|."
  },
  {
    "idea": "Test PSUₙ(2), 4 ≤ n ≤ 12, on unordered orthogonal frames of n nonsingular lines, prioritizing n = 6, 9, 12.",
    "why": "Over F₄ every nonzero scalar has norm one. The frame stabilizer therefore contains all monomial unitary matrices, and a single coordinate cycle can represent a nonsplit or nonsemisimple class. The determinant-one restriction deserves separate attention when 3 divides n, since scalar multiplication then cannot change the determinant.",
    "compute": "In the full isometry group U = Uₙ(2), enumerate partitions of n with each part ℓ labeled by its cycle product c ∈ F₄×. Keep product(c) = 1. A labeled cycle contributes the companion block of x^ℓ−c. Factor these polynomials and deduplicate the resulting elementary-divisor lists: by unitary conjugacy classification each list identifies one U-class. Compute its centralizer order using the unitary centralizer formula. Only 36 cycle polynomials are needed across the entire scan.",
    "progress_signal": "The exact covered fraction is S = 3 Σ 1/|C_U(g)| over the distinct lists. The factor 3 conditions on determinant one; the frame stabilizer surjects onto the determinant group, so every retained U-class is fully covered even if it splits in SU. Central scalars fix every frame. Thus an n with S > 236/325, together with its lists and centralizer orders, certifies δ = 1−S < 89/325."
  }
]
