REPORT:

**No guarded L/R annulus in this family is a counterexample.** For every sector word \(w\) and repetition \(m\) with \(m|w|\ge4\), the Boolean diagonal of \(P_w^m\) has at least **four** supported states even after fixing the hub color to 0 and the first two inner colors to 1 and 2. This rules out the hypothesis for all lengths, not just those enumerated. It does not settle Conjecture 1.4 for other near-triangulations.

The exhaustive search over all **87,296** labeled words of lengths 4 through 8 gave minimum normalized diagonal supports of **6, 4, 6, 6, 6**, respectively. Thus the uniform lower bound of four is attained at length 5.

The all-length certificate is a finite inductive closure. Of the 144 column-pair states, 96 have distinct consecutive inner colors; 16 are normalized starting states. For each choice of preceding sector, the computation retained rowwise-minimal reachability profiles. It verified that every length-four profile contains a retained profile and that every one-sector extension of a retained profile again contains one with the same last sector. Boolean transfer preserves containment, so the diagonal minima in the closing profiles apply at every length.

| Preceding sector | Retained profiles by last sector `(l,r,L,R)` | Minimum closing diagonal support |
|---|---:|---:|
| `l` | (5, 9, 5, 9) | 7 |
| `r` | (4, 5, 4, 5) | 7 |
| `L` | (5, 9, 5, 9) | 4 |
| `R` | (4, 5, 4, 5) | 4 |

A supported diagonal state certifies a coloring under the paper’s **open-neighborhood** definition. The transfer checks unguarded rim vertices on their actual neighbors. At a guard, its three neighbors have distinct colors, so giving the guard the missing fourth color also supplies its rim endpoint with a third neighbor color. Giving each hub-face center the third nonzero color satisfies the centers, inner vertices, and hub. No proper-coloring assumption is used.
