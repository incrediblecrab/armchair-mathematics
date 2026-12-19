{
  "action": "extremes",
  "reason": "The exact identity 2R = n − Σ_{uv∈E}(1/√d_u − 1/√d_v)² gives a search target: the squared differences must sum to more than n − 2rad + 2. Start where that threshold is small, but unlike a cycle, adjacent degrees differ.",
  "hypothesis": {
    "idea": "Test subdivisions of small connected cores with leaves, chords, or parallel routes. Vary path lengths independently so that a short irregular region can coexist with long paths that sustain the radius.",
    "why": "A core edge with endpoint degrees a,b replaced by a path of length L ≥ 2 contributes exactly (L−2)/2 + 1/√(2a) + 1/√(2b) to R. Lengthening that path by two costs exactly one unit of R, so the key question is when the radius gains more.",
    "compute": "Enumerate small cores and length vectors that yield simple graphs, including both parities. Sum the exact path contributions, using 1/√(ab) for an unsubdivided edge. Compute every eccentricity by BFS. Rank by rad − R, and certify any gap strictly above 1 with the explicit core, length vector, radius, and an exact radical comparison."
  }
}
