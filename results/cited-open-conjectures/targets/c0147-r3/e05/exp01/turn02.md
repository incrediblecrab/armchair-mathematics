REPORT:

**No counterexample occurs for the nine near-hook inputs.** Across every dominated output shape and every degree, the exact scan found **196,975 positive coefficients, 145,988 zeros, and no negatives**. This rules out the proposed counterexample family at the specified parameters, not a counterexample to Haglund’s conjecture elsewhere.

Each triple below is ordered by \(k=3,4,5\). \(H\) is the degree of the diagonal normalization product; all degrees from \(0\) through \(H\) were checked.

| Input \(\mu\) | Dominated \(\lambda\) per \(k\) | \(H\) | Nonzero Schur polynomials | Coordinates receiving both hook subtractions |
|---|---:|---|---|---|
| \((8,2,1^5)\) | 65 | 125, 162, 199 | 38, 52, 59 | 15, 26, 35 |
| \((10,2,1^6)\) | 136 | 169, 216, 263 | 59, 91, 112 | 22, 44, 64 |
| \((12,2,1^7)\) | 266 | 220, 278, 336 | 85, 147, 194 | 30, 68, 108 |

The computation started from the normalized row coefficient \([m]_q!\,s_\lambda(1,q,\ldots,q^{k-1})\), generated the hooks by (4.6), and isolated each near-hook by one-box Macdonald Pieri using the cell product in (1.1). Signs were tested **after both hook subtractions and exact division**; every polynomial division had zero remainder.

Both subtracted hooks contributed in **412** coordinates. For one reproducible checkpoint in that overlap, with \(\mu=(12,2,1^7)\), \(\lambda=(11,2,1^8)\), and \(k=5\),
\[
[q^{168}][s_\lambda]\frac{J_\mu(x;q,q^5)}{(1-q)^{21}}
=22{,}262{,}378{,}624{,}129{,}271{,}569{,}762.
\]
Every nonzero Schur polynomial in the scan was positive at every degree between its first and last nonzero coefficients.
