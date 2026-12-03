{
  "action": "deepen",
  "reason": "The three-radius search fixed the first gap at two. Both moment equations together determine the third radius from the first two, so arbitrary gaps can be tested without enumerating triples. The same search covers six selected weights and six jumps.",
  "hypothesis": {
    "idea": "Search odd n for a mirrored profile with ones on three reflected pairs of weights, or with exactly three switches on the folded half. Allow arbitrary radii a<b<c.",
    "why": "Use row N=n for weights and N=n−1 for the jump profile F(k+1)−F(k). In both cases reflection kills the even moments. A radius r=|N−2k| contributes, up to sign and a common factor, (w_r,r²w_r) to the two odd moments, where w_r=r·C(N,(N−r)/2). Cancellation forces the middle radius to oppose the outer two: w_b=w_a+w_c and (w_b−w_a)c²=b²w_b−a²w_a. Also w_{r+2}>w_r exactly when r(r+2)<N, so w_b>w_a requires a(a+2)<N.",
    "compute": "Sweep eligible odd n from 8193 through 65535. For each admissible a, scan b only until the descending sequence w_b reaches w_a. Compute c²=(b²w_b−a²w_a)/(w_b−w_a) modulo P=2^61−1. A zero denominator excludes the pair because (b²−a²)w_a is nonzero modulo P. Since P>N², the least residue must itself be an integer square with b<c≤N and c≡N mod 2. For every hit, reconstruct the binary profile (alternating jump signs in the switch case) and compute the original M_0,…,M_3 over the integers. Report a counterexample only with the explicit profile and exact zeros."
  }
}
