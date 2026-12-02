{
  "action": "team",
  "reason": "A rank-5 or rank-6 counterexample must violate the flag inequality m W_{i,j} ≤ W_i W_j for some nonconsecutive pair. This gives both a proof target and a search filter. Rank 7 merits an independent search because its gamma polynomial is cubic.",
  "hypothesis": {
    "idea": "Test three hypotheses in parallel: (1) the flag inequality holds universally in ranks 5 and 6; (2) it fails strongly enough in projective restrictions mixing dense and sparse flats to give a negative discriminant; (3) truncations of heterogeneous direct sums first fail in rank 7 or higher.",
    "why": "Put a_i=W_i−m. The flag inequality is equivalent to m c_{i,j} ≤ a_i a_j. In rank 5 this gives 4mB ≤ 4a_1a_3 ≤ A². In rank 6 the allowed pairs are 13, 14, 24, so 4mB ≤ 4(a_1+a_2)(a_3+a_4) ≤ A². A violation is therefore necessary, but is not itself a counterexample.",
    "compute": "1. Compare W_{i,j}/W_j, the weighted mean of W_i([0,F])/m(0,F) over rank-j flats F with weights m(0,F)m(F,1), against W_i/m; seek a general bound or explicit violations. 2. In ranks 5 and 6, test restrictions consisting of a full projective flat plus exterior points sampled in clusters on lines or planes. Score by the exact A²−4mB and retain point matrices. 3. In ranks 7–9, test rank truncations of PG(a−1,q) ⊕ PG(b−1,Q) ⊕ U_{k,k}, grouping flats below the truncation rank by their three component ranks. Count distinct real roots of the square-free part of G by Sturm's theorem. For any failure, independently recompute H* from the defining kernel on the stated matroid."
  }
}
