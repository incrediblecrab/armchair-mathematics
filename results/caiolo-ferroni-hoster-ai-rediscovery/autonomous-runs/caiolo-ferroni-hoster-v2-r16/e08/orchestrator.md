{
  "action": "deepen",
  "reason": "The paving and corank-three searches varied one kind of rank constraint at a time. Compatible constraints of different ranks can change line, plane, and hyperplane incidences simultaneously, while retaining the additive correction that made the corank-three search tractable.",
  "hypothesis": {
    "idea": "Test elementary split matroids. Start with U_{r,n} and take as bases the r-sets B satisfying |B∩X_i|≤c_i for every i. Require c_i<min(r,|X_i|), n−|X_i|≥r−c_i, and |X_i∩X_j|≤c_i+c_j−r. Start at rank five with caps 2, 3, and 4: a long line, a plane disjoint from the line, and hyperplanes meeting the line in at most one point and the plane in at most two.",
    "why": "A subset S loses rank from cap i precisely when |S∩X_i|>c_i and |S\\X_i|<r−c_i. No nested pair S⊆T can lose rank from distinct caps i,j: the overlap bound forces |T\\X_j|≥c_i+1−|X_i∩X_j|>r−c_j. Thus each permutation chain sees at most one correction. The permutation rank-word histogram is additive relative to uniform, and so is H*, since flat flag counts are linear in that histogram and the incidence inverse expands over flat flags.",
    "compute": "Tabulate each one-cap correction H*(r,n,|X|,c)−H*(U_{r,n}) by the two-coordinate flat-orbit recurrence. Search mixed sums, first enumerating two- and three-cap systems by integer Venn-cell sizes so every tested tuple has an explicit realization. For larger packings, retain actual block lists, not just multiplicity budgets. Minimize B²−4AC for rank-five gamma quadratics; test ranks seven and eight by exact Sturm counts. For any failure, reconstruct the bases and independently recompute H* from DH*=U on the flat lattice before reporting the certificate."
  }
}
