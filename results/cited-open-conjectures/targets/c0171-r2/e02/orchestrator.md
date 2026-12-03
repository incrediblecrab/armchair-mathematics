{
  "action": "team",
  "reason": "A diameter bound may rule out the entire two-terminal gadget search at once. Test that obstruction in parallel with two families it does not settle.",
  "hypothesis": {
    "idea": "Test three cases: a core closed by one long path; an even cycle with overlapping attachments spread around the rim; and two cyclic blocks joined by a long bridge path.",
    "why": "The first case has an exact reduction. Let the core terminals be a,b at distance d, and add an internally disjoint path of length L ≥ 2 diam(core)+2 with L+d even. The radius is (L+d)/2: a shortest core a–b path and the added path form an isometric cycle, and every core vertex x has a farthest added-path vertex at distance floor((L+dist(x,a)+dist(x,b))/2). Thus a negative gap would persist per copy in a chain of cores. Distributed attachments evade this reduction; bridge paths instead probe the half-unit radius jump seen in even paths.",
    "compute": "1. Chain k copies of the core with length-L connectors. The end-to-end distance is kd+(k−1)L, while the Randić sum differs from k times the closed graph's R by a constant independent of k. Verify and apply the general bound R ≥ diameter/2 to exclude a negative gap. 2. On even rims, enumerate two or three hubs with overlapping, nonidentical neighborhoods covering the rim; compute every eccentricity rather than assuming the old radius survives. 3. Join rooted small cyclic blocks by paths of both parities, including unequal blocks and off-center roots. For either search, certify a strict hit with an explicit edge list, exact degree-pair counts, and the eccentricities."
  }
}
