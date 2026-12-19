REPORT:
**No counterexample.** For \(G(11,5)\) with ordered residues \((0,1,4,6,9)\), the joint projection onto the two forbidden source sets has exactly the same rank at \(q=0\) and over \(\mathbb Q(q)\) for \(t=3,4,5\). The proposed boundary-overlap obstruction is ruled out in these weights.

Each pair is ordered by light-row exchange sign \((+,-)\). Here \(U\) is the unrestricted slot matrix and \(P\) projects onto the **union** of forbidden source coordinates. All reported ranks hold both classically and formally.

| Weight | Rank \(U\) | Forbidden sources | Rank \(P(\ker U)\) | Legal slot rank | Harmonic dimension |
|---|---:|---:|---:|---:|---:|
| \((49,2,2)\) | (3642, 3240) | (2095, 1925) | (554, 539) | (2101, 1854) | **(389, 301)** |
| \((60,2,2)\) | (8007, 7062) | (4925, 4525) | (1993, 1906) | (5075, 4443) | **(310, 227)** |
| \((71,2,2)\) | (14897, 13077) | (9905, 9100) | (5089, 4811) | (10081, 8788) | **(188, 130)** |

**Exact rank certificate.** At zero, the combined marked and Koszul relation matrices had ranks modulo \(65537\) of \((1209,1170)\), \((4929,4698)\), and \((14209,13383)\), respectively. In every sign these ranks plus the corresponding rank of \(U\) exhaust the unrestricted source dimension. Since the lifted columns are exact relations regular at zero, the complementary nonzero minors certify that the lifts span \(\ker U\) both at zero and formally.

For the joint projection, I centered both light rows at column 5 and scaled source coordinate \(u\) by \(\prod_j(1+q(\rho_j+11u_j))\). This makes the marked lifts constant and, after normalizing each Koszul lift by its base scale, leaves pencils \(C+qL\). Exact rational elimination pivoted on constant parts, divided pure-\(q\) remainders \(qv\) by \(q\), and adjoined \(v\) to the constant span until no new direction remained. This gives the formal projected ranks above; agreement at \(q=1,7\bmod 65537\) was only a cross-check. The legal rank is then \(\operatorname{rank}U-\operatorname{rank}P+\dim P(\ker U)\).

The closest apparent obstruction was the centered \((2,2)^+\) block at \(t=3\): marked lifts and Koszul lifts from legal bases accounted for only **356 of 360** legal relations. But the full joint projected rank was **390 both at zero and formally**. The four-relation deficit was a limitation of that restricted lift set, not a loss of harmonics. The general conjecture remains unresolved.
