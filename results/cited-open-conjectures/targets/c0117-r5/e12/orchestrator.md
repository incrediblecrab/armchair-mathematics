{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The far-region certificates still treat one short index at a time; a uniform bound could exclude every sufficiently unbalanced pair and give an exact search cutoff for each remaining degree.",
  "hypothesis": {
    "idea": "Any counterexample has n = O(m^{3/2} log m). For n ≥ 4m, put b=d−1, K=min(b−1,⌊√(4m−1)⌋), and c=K+1. Compare the positive width-b contribution against all potentially negative widths combined.",
    "why": "Width b contributes at least (b−1)A(n,b), since its split has j=1 and e≥b. Total losses are at most m! U_K(n) ≤ m! K^{2n}. Taking the skew sum of a permutation of width at most c with an increasing block of length b gives an injection proving A(n,b)≥U_c(n−b). Schur–Weyl duality, Cauchy–Schwarz, and the Cauchy identity give U_c(t)≥c^{2t}/binom(t+c²−1,c²−1).",
    "compute": "Certify D≥0 whenever (b−1)c^{2(n−b)} ≥ m! K^{2n} binom(n−b+c²−1,c²−1). The left/right ratio gains a factor c²(n−b+1)/(K²(n−b+c²)) at each step, so one exact crossing beyond its turning point certifies the entire tail. Use b=O(m) and K≤2√m to derive an explicit uniform cutoff, then compute the sharper degree-specific cutoffs at m=257, the first unresolved far-region index."
  }
}
