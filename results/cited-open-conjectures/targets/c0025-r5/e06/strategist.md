[
  {
    "idea": "Test the sporadic Suzuki group Suz on the 1,782 vertices of the Suzuki graph, with stabilizer G₂(4).",
    "why": "The stabilizer contains every prime divisor of |Suz| except 11. More importantly, the graph gives an exact fixed-point test independent of subgroup fusion: this rank-three action has permutation character of degrees 1 + 780 + 1001.",
    "compute": "Use the ATLAS degree-1782 representation of Suz, not Suz:2. For each conjugacy class C, count the fixed vertices of a representative and record |C|. The table-character sum 1 + χ₇₈₀ + χ₁₀₀₁ gives an independent check. Sum the sizes of the zero-fixed-point classes to obtain D; no group-element enumeration is needed.",
    "progress_signal": "Publish the zero-class labels and sizes. The fixed counts f_C must satisfy Σ|C|f_C = |Suz| and Σ|C|f_C² = 3|Suz|. The sign of 325D − 89|Suz| then settles this action."
  },
  {
    "idea": "Test Sp(2m,2) on nondegenerate symplectic 2-planes for m = 3, 4, 5, 6.",
    "why": "Unlike a quadratic refinement or a fixed vector, a plane can be stabilized by an element cycling all three of its nonzero vectors. Over F₂ there are just three possible restrictions to a fixed plane, so this extra source of fixed points can be counted exactly.",
    "compute": "Use natural-module conjugacy-class representatives and sizes, one rank per run. For each representative g with symplectic form B, mark it as a fixer iff B is nonzero on ker(g−I) × ker(g−I), or B(v,gv)=1 for some v in ker(g²−I) or ker(g²+g+I). The first test detects a pointwise fixed plane; in the other two, v and gv span a nondegenerate plane on which g has order 2 or 3. Even at m=6 there are only 4,096 vectors to test per class.",
    "progress_signal": "At m=3, cross-check the criterion by enumerating the 336 nondegenerate planes. For each rank report the total size D of the unmarked classes and 325D − 89|Sp(2m,2)|; a negative value identifies the parameter and the missing classes certify it."
  },
  {
    "idea": "Test the nonparabolic embedding Fi₂₂ < ²E₆(2), with ²E₆(2) acting on the cosets of Fi₂₂.",
    "why": "The completed parabolic calculations do not bound this action. They do give a useful starting point: Fi₂₂ has neither 17 nor 19, so the six cover classes with centralizer 51 and the six with centralizer 57 already force missing mass 6/51 + 6/57 = 72/323. Only 5347/104975 remains before equality.",
    "compute": "First sum the parent class sizes for all orders absent from Fi₂₂, including composite orders. If that does not exclude the action, use the certified Fi₂₂-to-²E₆(2) class fusion in the simple parent table and sum the sizes outside its image. If using PossibleClassFusions instead, require the same missing total for every admissible map or identify the actual embedding; choosing the most favorable map is not a certificate.",
    "progress_signal": "Check order 33 first: two additional missing classes with centralizer 33 would already exceed the remaining gap. Otherwise publish the fusion image, its complementary class sizes, and the exact sign of 325D − 89|²E₆(2)|."
  }
]
