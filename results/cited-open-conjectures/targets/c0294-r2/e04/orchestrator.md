{
  "action": "deepen",
  "reason": "One reusable ten-vertex test could settle (5,5,2) and several larger cases: determine whether two vertices of minimum semidegree exactly 2 can obstruct a Hamilton cycle when the other eight have minimum semidegree at least 3.",
  "hypothesis": {
    "idea": "Every orientation on five pairs with those degree constraints is Hamiltonian. On a two-per-class subset, give a vertex of minimum semidegree m weight max(0,3−m), and let W be the total. The hypothesis and the existing one-exception certificate together imply that W≤2 guarantees a Hamilton cycle.",
    "why": "The only new case with W≤2 is two weight-1 vertices. At r=5 the profile 2233 gives expected weight 2334/10000 per selected vertex, so even ten such profiles give E[W]=2.334, below the threshold of 3 needed to force some subset with W≤2.",
    "compute": "Split the ten-vertex SAT test by whether the exceptions share a class and whether their low degrees point the same way. Forbid every compatible directed Hamilton cyclic order and independently check each UNSAT proof. If all cases are UNSAT, enumerate the four-class neighbor profiles summing to 2r for r=5,6,7,8 using exact hypergeometric coefficients. Wherever ten times the maximum expected vertex weight is below 3, every regular host has a 2-balanced cycle. If a SAT model survives, retain its adjacency matrix as a local obstruction, not a counterexample to the conjecture."
  }
}
