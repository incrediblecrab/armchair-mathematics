{
  "action": "deepen",
  "reason": "For graphs that are Q-polynomial with respect to the actual second eigenvalue, the Leonard recurrence reduces the entire search to one comparison: a counterexample exists in this class exactly when a realized graph has R_{d-2}>R_{d-1} for d≥5. This gives a targeted test beyond another catalogue scan.",
  "hypothesis": {
    "idea": "Test whether Q-polynomial feasibility prevents the normalized cosine sequence from turning upward before distance d−1.",
    "why": "Put g_i=(u_{i-1}−u_i)/(1−u_1)>0 and S_i=Σ_{j=1}^i g_j, so R_i=i²/S_i. The Leonard recurrence gives g_{i+2}−βg_{i+1}+g_i=0. For D_i=(2i−1)g_{i+1}−(2i+1)g_i, one gets D_{i+1}−D_i=(2i+1)(β−2)g_{i+1}. The Euclidean triangle inequality on a two-edge geodesic gives D_1≤0. Thus for β≤2, g_i/(2i−1) is nonincreasing; for β>2 it can only decrease then increase. Its weighted prefix mean S_i/i² has the same one-turn property. Consequently, once R_i strictly drops it keeps dropping, so a strict drop from d−2 to d−1 beats both endpoints.",
    "compute": "Restrict to β>2 and use g_1=1, g_2=(θ_1+1)/b_1. Express the failure test (d−2)²g_{d−1}>(2d−3)S_{d−2} as an exact linear inequality in g_2 at fixed β,d. Compare that threshold with the parameter ranges of realized Q-polynomial families, prioritizing those whose cosine differences contain a growing exponential term. Check the Q-ordering explicitly: its first nontrivial idempotent must correspond to θ_1. For any strict hit, give the graph construction and certify the comparison from its intersection array; a formal Leonard array alone does not count."
  }
}
