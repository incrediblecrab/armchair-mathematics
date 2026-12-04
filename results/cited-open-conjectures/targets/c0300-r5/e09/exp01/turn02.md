REPORT:

No counterexample: **neither ring has a proper tight spanning subgraph.** Every single-edge deletion raises \(\alpha\) from \(9\) to \(10\) for \(L=12\), and from \(12\) to \(13\) for \(L=16\). Further deletions cannot lower \(\alpha\). The intact rings are cubic, so there are **zero eligible triples** and no avoidance LP to solve.

Here are independent-set certificates, one for each deletion type up to rotation. Read each word from position \(0\): `O` or `J` selects that vertex, `*` selects both, and `-` selects neither.

| Deleted edge | \(L=12\): size 10 | \(L=16\): size 13 |
|---|---|---|
| \(O_0O_1\) | `OOJJO-OJJO-J` | `OOJJO-OJJO-OJJO-` |
| \(O_0J_0\) | `*JO-OJJO-JO-` | `*JO-OJJO-OJJO-O-` |
| \(J_0J_2\) | `JOJJO-OJJO-O` | `JOJJO-OJJO-OJJO-` |

For the intact rings, none of the 32 five-letter `O`/`J` words is legal, and each spoke permits at most one selection. Summing over cyclic five-position windows gives \(5\alpha\le4L\), hence upper bounds \(9\) and \(12\). Both are attained by repeating `OJO-`. Deleting one edge can raise \(\alpha\) by at most one, so the table gives exact optima.

Both intact rings also have **\(\chi_f=8/3\)**: sample uniformly from the four shifts of repeated `OJO-` and the four shifts of repeated `JJO-`. Each vertex occurs in exactly three of the eight independent sets, and \(n/\alpha=8/3\) gives the matching lower bound. This rules out the proposed construction, not the fractional conjecture in general.
