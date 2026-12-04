{
  "action": "deepen",
  "reason": "At N=57, grouping roots modulo a divisor up to sign extends the prime-power reconstruction to products of three odd prime powers. One finite test then covers every odd q with at most six distinct prime factors, without bounding q.",
  "hypothesis": {
    "idea": "Exclude every normalized q=PC with gcd(P,C)=1, C≤16P, and at most eight square roots of 1 modulo P. For odd q with at most six prime factors, taking P as the product of the three largest prime-power factors (or all of them if fewer) gives C≤P.",
    "why": "The roots of a unit square modulo P occupy at most four classes up to sign. Among 13 hits, choose three from one class and sign them so their ordered values are y, y+kP, y+lP with 0<k<l. Let i,j be their signed index offsets from the first hit. Eliminating y gives P/C=(kj−li)/(kl(l−k)). Since 0,i,j span at most 56, |kj−li|=|k(j−i)−(l−k)i|≤56l. Thus k(l−k)≤56C/P≤896.",
    "compute": "Enumerate positive k and l−k with product ≤896 and distinct nonzero i,j with span(0,i,j)≤56. Reduce each positive ratio to recover P,C uniquely. For eligible q=PC>10^6, require y=(Ci−k²P)/(2k) integral, then count squares exactly in every 57-term window containing the triple. A win needs 13 explicit hit indices against the benchmark's 12; otherwise report the family excluded."
  }
}
