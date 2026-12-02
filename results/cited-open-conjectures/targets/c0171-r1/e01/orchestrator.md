{
  "action": "swarm",
  "reason": "The identity n − 2R = Σ_{uv∈E}(1/√d_u − 1/√d_v)² gives a precise search target: the degree imbalance must exceed n − 2rad. Even cycles attain equality, so search both small graphs exhaustively and larger families near that boundary.",
  "hypothesis": {
    "idea": "A local modification of an even cycle may create enough degree imbalance to outweigh the loss of radius. Test chords, pendant branches, and unequal subdivisions of graphs with a few branch vertices.",
    "why": "Subdividing an edge incident to a degree-2 vertex increases R by exactly 1/2. Thus two such subdivisions that increase the radius by one preserve R − rad, allowing a short graph to represent a long family.",
    "compute": "In parallel, enumerate small connected nonpaths, test edits of even cycles, and vary subdivision lengths on small base graphs. Compute radius by all-source BFS. For any candidate, give its edge list or family parameters, eccentricities, and counts of edges by endpoint degrees; use those counts to certify R < rad exactly."
  }
}
