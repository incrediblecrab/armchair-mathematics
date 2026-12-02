{
  "action": "extremes",
  "reason": "The family sweeps ruled out many structured examples, but they did not target the matroids closest to a root collision. In ranks 5–8 an exact, scale-invariant score distinguishes two roots approaching each other from a single root approaching zero.",
  "hypothesis": {
    "idea": "A nonprincipal single-element extension of a near-collision matroid may turn two negative gamma roots into a complex pair. Unlike adding separate generic points on two flats, this puts one point in the closure of both.",
    "why": "For a full-degree quadratic G=a+bt+ct² use S=disc(G)/b²; for a cubic G=a+bt+ct²+dt³ use S=disc(G)/(bc−ad)². When the roots u_i are negative, S equals the product over i<j of ((u_i−u_j)/(u_i+u_j))². Thus small S identifies a relative root collision, and negative discriminant certifies failure.",
    "compute": "Seed ranks 5–8 with tractable examples from the earlier sweeps, including selective series extensions of Vámos. Generate modular cuts from pairs of incomparable flats by closing upward and under intersections of modular pairs; keep nonprincipal cuts containing no atom or bottom. Form the corresponding extensions, also trying deletion of one old element to explore fixed-size neighbors. Compute G by exact flat inversion, test the discriminant before dividing, and expand the lowest-score distinct candidates in each rank, including zero-score cases. For any negative discriminant, export the labeled bases and independently recompute H* from the signed reversed characteristic kernel on the unaggregated lattice."
  }
}
