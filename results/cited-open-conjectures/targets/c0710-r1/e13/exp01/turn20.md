REPORT:

**The 13-row, 11-column sign hypothesis passed an exhaustive proof check. No counterexample to \(Q(57)=Q(57;24,1)\) was found.** A strict win requires 13 squares; both exact arithmetic replays attained 12 and no more.

| Colliding pairs, \(\lambda\le1\) | Anchor solutions | 57-term windows, with multiplicity | Windows attaining 12 |
|---|---:|---:|---:|
| Overlapping | 161,770 | 2,214,368 | 2,607 |
| Disjoint | 94,130 | 1,288,807 | 13,888 |

Both replays produced **the same seven ties** up to rational-square scaling and reversal: \(q=24\) and \(a\in\{-119,-95,-71,-47,-23,1,25\}\). For \(a=1\), the square indices are exactly \(0,1,2,5,7,12,15,22,26,35,40,51\). Every replay maximizer was thus a shift of the benchmark, not a strict win.

**Sign certificate.** For distinct rows up to sign, the 270 four-row symmetry classes cover exactly \(\binom{1024}{4}=45,545,029,376\) normalized quartets by orbit size. The generator and checker in turn 15 replayed all 270 refutation tapes with no uncovered case: 29,563,027 cardinality leaves, 8,702,442 coloring leaves, and 3,596,418 splits. The manifest SHA-256 was `73fbce387157ef322b70dc591ab7cee2e96f58400d1fe301f54e07067a10ce28`. Repeated rows need no search: the repeated pair collides on both sides, and cutting by the agreement and disagreement columns of any second pair makes that pair collide on both sides too.

**Consequence at \(N=57\).** Since \(D(S)D(T)=G\), one side has \(D^2\ge G\). Its two colliding pairs fall into one of the replayed cases with \(D'\ge D\), hence \(\lambda=G/D'^2\le1\). This excludes the eleven-weight-column tier. Combined with the log’s previously reported \(120\mid G\) and \(G>24H^2\) conditions, a winner needs at least twelve weight columns and **\(G\ge1,780,977,152,354,400\)**. That lower endpoint is only an admissible parameter, not a progression with 13 hits. The evidence favors equality at 57; it does not settle the unrestricted conjecture.
