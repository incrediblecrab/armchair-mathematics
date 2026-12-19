REPORT:

**No endpoint repair exists at either conjectured threshold.** Allowing arbitrary recolouring of every edge with both endpoints in \(U\), including short edges, gave the following exact results:

| \((k,\ell,N)\) | Free edges | Gap colouring: (red \(\mathrm{MC}_k\), blue \(\mathrm{AP}_\ell\)) copies | Witnesses sufficient for UNSAT | Checked RUP additions |
|---|---:|---:|---|---:|
| \((10,4,29)\) | 66 | \((11,0)\) | 36 cycles, 28 paths | 16 |
| \((8,6,38)\) | 190 | \((45,0)\) | 683 cycles, 683 paths | 726 |

Each witness clause was rebuilt from an increasing vertex tuple. A cycle clause requires at least one free cycle edge to be blue; a path clause requires at least one free path edge to be red, using only the paper’s alternating order, not its reflection. Both refutations were independently checked by reverse unit propagation through to the empty clause.

The endpoint-repair hypothesis is ruled out for both instances: any counterexample at either threshold must change at least one gap-colouring edge with an endpoint outside \(U\). This does not settle either unrestricted Ramsey number or Conjecture 4.13.
