{
  "action": "deepen",
  "reason": "Test matroid free products. Unlike a direct sum, a free product switches rank formulas when the nullity on one side reaches the corank on the other. This gives a new source of asymmetric flag incidences while still allowing an exact computation.",
  "hypothesis": {
    "idea": "Take N=PG(a−1,q) and let P be PG(b−1,s) with every point replaced by m parallel copies. Test M=N□P, whose rank on X∪Y is min(rk_N(X)+|Y|, a+rk_P(Y)). Vary q and s independently and test both rank imbalances.",
    "why": "The parameter m changes how many flags approach the switch through subsets of high nullity, without changing either factor's lattice of flats. Thus it can vary the balance between two flag populations that the separate factors do not detect.",
    "compute": "Start with a,b≥2, 9≤a+b≤20, q,s∈{2,3,8,32}, and m∈{1,2,8,64}. Below the switch, a flat is (X,Y) with X a proper N-flat and |Y|−rk_P(Y)<a−rk_N(X); its type is (i,j,k)=(rk_N(X),rk_P(Y),|Y|) and its rank is i+k. All other flats are (E(N),F) for P-flats F. Count lower-type superflats using Gaussian binomials for X. For Y, choose an l-dimensional superspace of its span, then use subspace Möbius inversion: in each intermediate h-space containing that span there are binom(m(s^h−1)/(s−1)−k,k′−k) size-k′ supersets before imposing exact span. Upper-type superflats require only a superspace of the current span. Apply H*=A⁻¹Z with these counts. Check the type recurrence against direct flat enumeration at small rank, then use exact Sturm counts on square-free G. Report a counterexample only with explicit parameters, the polynomial, and a real-root count below its square-free degree."
  }
}
