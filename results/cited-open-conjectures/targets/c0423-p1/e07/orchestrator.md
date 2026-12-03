{
  "action": "deepen",
  "reason": "The evidence favors Sun’s conjecture. A new exact counting identity isolates the coefficient that would have to be exceptionally negative for a miss; this is more informative than raising the search cutoff.",
  "hypothesis": {
    "idea": "Let r₃(t) count ordered signed three-square representations, r_f(t) count representations by u²+v²+25w², and r_g(t) count three-square vectors satisfying u+v+2w≡0 mod 5. Put d(t)=r_f(t)−r_g(t). For t=20n+2, a miss is equivalent to 4d(t)=−r₃(t).",
    "why": "Modulo 5 there are 15 normal lines of nonzero square norm: three coordinate axes and twelve signed permutations of [1:1:2]. Every vector of norm 2 mod 5 is perpendicular to exactly three of these lines. Counting incidences gives 3r_f+12r_g=3r₃, hence 5r_f=r₃+4d. The excluded case t=22 attains equality: r₃=24 and d=−6.",
    "compute": "Compute the Shimura lift of the difference of the two lattice theta series, separating any unary component, and certify its weight-two eigenform decomposition by a Sturm bound. Use the resulting coefficient formula and the class-number formula for r₃ to seek an effective bound 4d(t)>−r₃(t) on the remaining squarefree targets. Distinguish an unconditional bound from a conditional or numerical one; verify any equality at n>1 by the full slice certificate."
  }
}
