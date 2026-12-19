{
  "action": "swarm",
  "reason": "Even cycles attain equality, and even paths violate it by only 3/2 − √2. These give two distinct starting points: look for an irregular graph that retains an even cycle’s radius, or a perturbation of an even path that retains its strict deficit.",
  "hypothesis": {
    "idea": "Prioritize localized changes to long paths and cycles: attach a small rooted graph, replace a short segment by a two-terminal graph, or add chords. Independently enumerate small connected graphs so the search is not restricted to these families.",
    "why": "Writing S = Σ_{uv∈E}(1/√d_u − 1/√d_v)² gives the exact identity 2R = n − S. Failure is therefore equivalent to S > n − 2rad. Inserting two degree-two vertices into an edge whose endpoints both have degree two leaves S unchanged; if the radius rises by one, the entire comparison is unchanged. This makes short representatives and both length parities especially informative.",
    "compute": "Exclude paths of even order. Compute radius by all-source BFS and group edges by degree product p with counts c_p. For any apparent failure, return an explicit edge list, the eccentricities, and integers q > 0 and a_p ≥ 0 satisfying p a_p² ≥ q² and Σ_p c_p a_p < q·rad. These integer checks certify R < rad without floating-point assumptions."
  }
}
