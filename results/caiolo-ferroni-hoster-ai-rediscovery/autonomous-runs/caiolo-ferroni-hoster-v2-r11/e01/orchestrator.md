{
  "action": "extremes",
  "reason": "Rank five offers a sensitive exact test: for projective geometries PG(4,q), the dual Chow polynomial normalized by its constant term tends to (1+x)^4 as q grows. A perturbation near this quadruple root is a better search target than a matroid with well-separated roots.",
  "hypothesis": {
    "idea": "Test asymmetric restrictions of PG(4,q): delete a flat, or choose nested flats F<G and delete the points of G outside F. Keep the restrictions of rank five.",
    "why": "Write the rank-five polynomial as a(1+x)^4+b x(1+x)^2+c x^2. The projective limit has b/a and c/a tending to zero. A restriction for which c/a stays larger than (b/a)^2/4 gives an exact counterexample, since x/(1+x)^2 would have to solve a quadratic with negative discriminant.",
    "compute": "Set A_st=(-1)^d mu_st for interval rank d. The definitions give K=A^rev A^(-1) and H*=A+H*C, where C_st=A_st(x+...+x^(d-1)) for d>=2 and is zero otherwise. Use this recurrence on flat orbits, starting with q=2,3 and varying both flat dimensions. Extract a=H*(0), b=[x]H*-4a, c=[x^2]H*-6a-2b. Test b<0, c<0, or b^2<4ac in integer arithmetic; verify any hit independently by the original kernel inversion."
  }
}
