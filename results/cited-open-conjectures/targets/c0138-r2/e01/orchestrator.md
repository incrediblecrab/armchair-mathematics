{
  "action": "team",
  "reason": "A witness must have ABC quality strictly above 3/2, since c² ≥ min(p^s,kq^s)² > P³ ≥ rad(abc)³. Known high-quality triples are therefore the most selective starting point, with two independent searches covering gaps in the catalogues.",
  "hypothesis": {
    "idea": "Search for a high-quality triple whose two larger terms are a pure power p^s and a small multiple kq^s of another power.",
    "why": "Write m = min(p^s,kq^s). A witness needs |d| < m^(2/3)/(pkq) < m, so |d| must be the smallest term. Degrees 2 and 3 can be skipped: p ≥ q for these convergents, and P³/m² ≥ (pkq)³/(kq^s)² = k(p/q)³ q^(6−2s) > 1 for s ≤ 3.",
    "compute": "1. Scan available ABC-hit catalogues for c² > rad(abc)³. Try both orientations of b,c. For each pure power p^s with s ≥ 4, factor the opposite term Y and take the largest q with q^s dividing Y and k = Y/q^s ≥ 2. This minimizes P = a p Y/q^(s−1) for that orientation and degree. 2. Independently scan continued fractions for 2 ≤ k ≤ 10000 and 4 ≤ s ≤ 16 through q ≤ 10^30. 3. Sweep coprime 1 ≤ q < p ≤ 500 and 4 ≤ s ≤ 100, taking k nearest to p^s/q^s; a witness necessarily has |p^s/q^s−k| < 1/(k^(1/3) p q^(1+s/3)) < 1/2. For every hit, verify the hypotheses, certify convergence, and report the exact positive integer m²−P³."
  }
}
