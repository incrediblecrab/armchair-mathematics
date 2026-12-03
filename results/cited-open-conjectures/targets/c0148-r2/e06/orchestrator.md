{
  "action": "deepen",
  "reason": "At h=2, sliding the cells of (8,8,1,1) as far up as possible along levels j−1+2(i−1) gives (5,5,4,2,2), exactly the maximal survivor in the five-row computation. If the level counts determine the whole normalized function, this explains the resonance and reaches the untested six-row targets without taking derivatives.",
  "hypothesis": {
    "idea": "For fixed h, partitions with the same multiset of levels j−1+h(i−1) have identical q^(hS)-shifted Wilson functions. Packing each level into its highest available positions should therefore reduce the conjecture to partitions ρ with ρ_i−ρ_{i+1}≤h, for which no cell factor in (1.1) vanishes.",
    "why": "The level counts determine B_μ(q,q^h)=Σ_c q^(j−1+h(i−1)). Modified Macdonald evaluation reciprocity suggests that they determine H̃_μ(X;q,q^h) itself. The shifted Wilson function is obtained from H̃_μ by a plethystic substitution, conjugation, and division by (1−q)^n, all independent of the shape.",
    "compute": "Prove the level-class identity by evaluation reciprocity, checking that the test alphabets still separate symmetric functions after specialization. Prove that level packing gives a partition with the claimed gap bound. Then use (1.1) on (5,5,4,2,2) at h=2 to compute all six-row Schur coefficients for (8,8,1,1); report a negative only with its target, degree, and exact coefficient."
  }
}
