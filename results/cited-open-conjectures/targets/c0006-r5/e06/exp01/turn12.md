REPORT:

**The hypothesis is ruled out at \((k,\ell)=(3,14)\).** The exhaustive search gives \(R_{\mathrm{ord}}(\mathrm{MC}_3,\mathrm{AP}_{14})=33\), exactly the conjectured value. Every candidate red graph on 33 vertices forces a left-starting blue \(\mathrm{AP}_{14}\) in every order, and there is an explicit avoider on 32 vertices.

**32-vertex certificate.** Read this word from left to right:
`37373737373764066666255225522525`

Colour a pair red exactly when its unordered pair of digits is in
`{01,02,06,13,14,23,27,35,45,47,56,67}`; colour all other pairs blue. The exact counts are **204 red edges, 0 red triangles, 188 left-starting blue \(\mathrm{AP}_{13}\), and 0 left-starting blue \(\mathrm{AP}_{14}\)**. The last zero was checked independently by fixing the seven smaller vertices and counting all valid choices of the seven larger ones, accounting for all \(\binom{32}{14}=471{,}435{,}600\) vertex sets.

**33-vertex exclusion.** Any avoider could be made maximal triangle-free by adding red edges. Choosing a red \(C_5\) of minimum total degree deficit gave 62 anchor profiles. No positive-deficit profile survived the incidence and degree constraints. The zero-deficit profile had one exceptional vertex; its 14 valid neighbourhood tables reduced to five nonisomorphic graphs. All five are blow-ups of the red digit graph above:

| Multiplicities of digits 0–7 | Red edges | Order-search suffixes visited |
|---|---:|---:|
| `11661666` | 212 | 2,978,058 |
| `11662656` | 212 | 5,960,212 |
| `11663646` | 212 | 8,435,544 |
| `12664536` | 210 | 1,038,793 |
| `12665526` | 211 | 3,291,655 |

The order search did **not** fix the anchor’s order. It pruned suffixes using the edge-deletion bound, the required red-neighbour ranks for an outsider to a blue 13-clique, and blue paths that must extend regardless of the remaining prefix order. All five searches exhausted. For each graph an order attaining longest left-starting blue path length 14 was also found, so the minimum is **exactly 14 for all five**. This settles the tested parameter pair, not the general conjecture.
