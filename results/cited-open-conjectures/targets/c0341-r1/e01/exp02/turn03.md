REPORT:

**No counterexample occurs in the specified cap family.** Across all 1,878,249 valid ordered gluings on \(C_{12}\) and \(C_{14}\), the largest fractional chromatic number was exactly \(12/5\). Thus even the worst gluing attained minimum vertex coverage \(5/12\), exceeding the required \(2/5\) by \(1/60\).

| Rim | Rejected: 3- or 5-cycle | \(\chi_f=2\) | \(\chi_f=7/3\) | \(\chi_f=26/11\) | \(\chi_f=12/5\) |
|---|---:|---:|---:|---:|---:|
| \(C_{12}\) | 5,376 | 111,556 | 2,736 | 0 | 48 |
| \(C_{14}\) | 335,692 | 1,517,824 | 240,121 | 336 | 5,628 |

Counts are for labeled rim positions, not isomorphism classes. Cycle-homomorphism tests handled the bipartite and \(C_7\)-colorable cases; the remaining LP optima were certified by matching integer primal and dual bounds.

**The seed exhibits genuine incompatibility, but not enough.** On \(C_{12}\), number the rim cyclically from 0. Put one hub on each side, with neighborhoods \(\{0,2,7\}\) and \(\{0,5,7\}\). Each cap alone has \(\chi_f=7/3\); their union has odd girth seven and \(\chi_f=12/5\). An exact certificate for the union is:

- **Lower bound:** Give weight 1 to both hubs and every rim vertex except 1 and 6, which have weight 0. Total weight is 12. Scanning all 322 independent rim subsets and adding every available hub gives \(\alpha_w=5\).
- **Upper bound:** Use the twelve rim color-class masks `661, 661, 1189, 1189, 1321, 1322, 1362, 2376, 2388, 2634, 2642, 2730`, with bit \(i\) denoting vertex \(i\). Give each hub every color whose mask misses its neighborhood. Every vertex receives at least five colors; trimming to five gives a \((12:5)\)-coloring.

The incompatible-rim hypothesis is therefore ruled out for these caps and rim lengths, not for planar graphs in general.
