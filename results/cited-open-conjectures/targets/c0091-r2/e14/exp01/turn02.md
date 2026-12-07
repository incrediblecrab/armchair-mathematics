REPORT:
No counterexample exists among the **2,001,000,000 labelled edge-mask assignments** on the three specified cores. Exactly 29 assignments failed at four colours, and all 29 were impossible with unrestricted colours.

| Core | Admits at most four colours | Impossible at every palette |
|---|---:|---:|
| \(K_4\) | 999,977 | 23 |
| \(K_{3,3}\) | 1,000,000,000 | 0 |
| Triangular prism | 999,999,994 | 6 |

The **23 \(K_4\) failures** are exactly the assignments using only bare edges (mask 4) and mask 92, with at least one vertex incident only to bare edges. Both masks force distinct core colours across each edge, so the four core colours are distinct. The all-bare vertex therefore sees three colours at every palette. The **six prism failures** are exactly one mask-3 edge on either triangle, with every other edge bare. Every assignment containing the palette-sensitive mask 63 admitted four colours.

The computation enforced the edge masks on \((y_{ue},y_{ve},x_u,x_v)\) and required exactly one equal pair among the three neighbour colours at each core vertex. Each four-colour witness certified every assignment accepting its bit on every edge. The remaining cases were checked with unrestricted masks and transitive pair-equality variables, so no palette bound was assumed. This rules out the proposed mechanism on these three cores; it does not settle Question 4.1 in general.
