{
  "action": "synth",
  "reason": "The CI linkage calculation and the Cartesian benchmark can screen whole parameter ranges together. In particular, a counterexample would also contradict the equal-degree Eisenbud–Green–Harris conjecture (EGH), which helps explain why the searches keep reaching equality without exceeding it.",
  "hypothesis": {
    "idea": "Use EGH to identify the conjectured extremum, but use only unconditional linkage and growth constraints to eliminate search targets.",
    "why": "For a finite point set Z in the base locus, Artinian reduction gives a quotient in m variables by an ideal containing a regular sequence of m degree-d forms. EGH would preserve its Hilbert function in a monomial model containing all x_i^d. Its standard monomials would then form a down-set in {0,...,d−1}^m of size |Z|, with at most binom(m+d,d)−r elements of total degree at most d. The Cartesian footprint bound for precisely this constraint gives H′_{r−m+1}.",
    "compute": "Verify the footprint indexing, then screen every r for (m,d)=(4,3),(5,3),(4,4). Set |Z|=H′_{r−m+1}+1, s=m(d−1), and c_i=[t^i](1+t+⋯+t^{d−1})^m. Enumerate profiles h with sum |Z| and sum through degree d at most binom(m+d,d)−r. Both h(i) and the residual profile c_i−h(s−i) must obey Macaulay growth, strictly below maximal growth from each positive entry in degree j≥d−1. An empty screen proves the upper bound at that parameter without assuming EGH; take the smallest survivor into a coordinate search, not as a counterexample."
  }
}
