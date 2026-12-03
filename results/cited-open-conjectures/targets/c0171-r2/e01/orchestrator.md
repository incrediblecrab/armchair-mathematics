{
  "action": "extremes",
  "reason": "The exact identity 2R = n − Σ_{uv∈E}(1/√d_u − 1/√d_v)² turns the search into a sharp test: the degree-mismatch sum must exceed n − 2rad. Even cycles attain equality, so start near cycles as well as near paths.",
  "hypothesis": {
    "idea": "A long path or cycle with a small irregular region may retain enough radius for its degree mismatch to produce a strict violation.",
    "why": "Once a chain between exceptional vertices has length at least two, further subdivision adds only degree-2–degree-2 edges to the mismatch sum. Chain lengths can therefore be varied to seek a favorable radius parity without changing that sum.",
    "compute": "Enumerate connected simple graphs through order eight, excluding even paths, then test subdivisions of small cores with loops and parallel edges allowed in the core but not in the expanded graph. Compute rad by BFS from every vertex. Rank by the mismatch sum minus (n − 2rad); certify any positive case with an edge list, eccentricities, and an exact radical inequality."
  }
}
