{
  "action": "deepen",
  "reason": "Finish the rank-5 (9,8) tier by testing lights that coexist on the same heavy lift. The multiplicity maxima total 644, only nine above 635. Since every maximum is 7 modulo 8, reducing any packet capacity by one costs eight terms. Thus at most one of the twelve types loses a packet.",
  "hypothesis": {
    "idea": "Every six-fiber placement in this tier admits an 8- or 40-packet zero-sum when all three lights are available, even though each light can fail separately.",
    "why": "Only three minimal capacity cases matter: the lost packet is medium, heavy, or light. The no-loss case dominates all three. In every case at least two lights have capacity three, so the existing one-light survivor lists can screen a pair before searching for the third.",
    "compute": "Start with the five-pair row. Group surviving capacity-three lights by the same labeled heavy lift H, expanding stabilizer orbits before pairing and allowing repeated residues. Keep pairs (a,b) that still avoid both targets. For each such pair compute R_j, the attainable sums modulo 8 of exactly j packets from H,a,b. A third label c of capacity m survives exactly when −d c is absent from R_(t−d) for both t=8,40 and every 0≤d≤m. Use m=3 for a heavy or medium loss; for a light loss use the unreduced heavy capacities and m=2. Report surviving triples by template and enforce six-fiber compatibility. A packet survivor is only a lead: require an explicit 635-term lift with exact indexed N_320=0 before claiming a counterexample."
  }
}
