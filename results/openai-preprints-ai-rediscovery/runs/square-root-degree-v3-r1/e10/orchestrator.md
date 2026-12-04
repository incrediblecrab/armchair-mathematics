{
  "action": "deepen",
  "reason": "Seven inputs is the first unresolved arity. Instead of guessing gates or restricting weights to a few values, search all weight patterns there. The key simplification is that a certificate for a whole family of allowed masks need not use masks present in each individual gate.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Normalize the maximum supported cost to 1 and sort the squared weights c_i. Enumerate the distinct families K = {S : ∑_{i∈S} c_i ≤ 1} on seven coordinates. For each K, search Boolean truth tables whose Fourier coefficients vanish outside K.",
    "why": "For fixed K, the gain is linear in the singleton vector, so it suffices to test vertices of the convex hull of attainable singleton vectors. A mixture on maximal members of K with inclusion marginals q and ∑ A_i²/q_i ≤ 1 certifies a vertex A by Cauchy–Schwarz. Conversely, if a realizable vertex has gain greater than 1 at weights satisfying every maximal-mask cost bound, it is a genuine witness even if those weights admit additional masks.",
    "compute": "Enumerate ordered weight chambers by exact linear feasibility. For each K, start with the relaxation allowing truth-table entries in [−1,1]. Where it fails to certify the bound, use a 128-bit Boolean linear-optimization oracle with integer Walsh zero constraints to refine the projected hull. Check any strict hit by publishing the truth table, its integer Walsh transform and rational weights. If there is no hit, record exact chamber coverage and certificates rather than treating a numerical maximum as an exclusion."
  }
}
