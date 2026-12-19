REPORT:

**The hypothesis holds.** At \(m=12\), no disconnected ten-move closed walk can make every mover strictly better off, even from arbitrary entry reports. This rules out the proposed counterexample before best-response comparisons or truthful-prefix reachability are needed.

The cut-word enumeration covered both mover assignments and all placements in the 11 cuts. Counts below are per assignment, modulo cyclic rotation but **not** reversal.

| Move split | Disconnected simple word shapes | Embedded simple words | Embedded words surviving the fixed-opponent menu shortcut |
|---|---:|---:|---:|
| \(2+8\) | 9,291 | 5,627,204 | 1,670,988 |
| \(4+6\) | 9,105 | 17,757,594 | 11,264,436 |

**Exact exclusion certificate.** Rather than replaying \(12!\) opponent reports separately for each word, I used a projection that preserves the full-bundle gain of each move it retains. Partition each report into blocks joined by used cuts, counting untouched positions as singleton blocks. Every item has a fixed row block and column block. A row swap’s *corner* is its row block and the earlier column block of its two items; define a column swap’s corner symmetrically.

Choose a coordinatewise maximal used corner \((b,c)\). Restrict both reports to \(Q=\{x:\operatorname{row}(x)\ge b,\ \operatorname{col}(x)\ge c\}\). A swap changes a restricted report exactly when its corner is \((b,c)\). Thus the retained moves form a **nonempty closed walk**. They act in the two leading blocks of the restricted reports, of sizes \(p,q\). Every used cut occurs at least twice, and disconnectedness puts at least one used cut outside those two blocks. Consequently the walk has length at most eight, \(p+q\le6\), and the two move splits give \(p,q\le4\).

For each projected edge I computed its necessary RR trace as follows. If swapping adjacent \(x,y\) changes the allocation, then at the first differing pick both must remain. On the very next pick the opponent must take a member of the pair in at least one trace: otherwise she takes the same other item in both, the mover collects the remaining pair member, and the allocations coincide. Hence the items already picked are **exactly** the union of the two report prefixes preceding the earlier pair member in each report. This determines the residual set and the required turn parity. I replayed both traces from there, recording the mover’s item gains. At the first pick requiring an unknown tail order, I recorded a continuation symbol keyed by mover, next picker, remaining prefix items, and their surviving orders. Equal symbols denote equal full continuation payoffs: both tail orders and all spectators strictly southeast of the corner are fixed throughout the projected walk. No spectator was assumed deletable.

Enumerating the leading-block orders for every \(p,q\), intersection size, and southeast-spectator parity gave **40 models, 842 states, and 598 undirected nonzero edges**. Two independent computations gave the same obstruction counts:

| Simple directed projected cycle length | Cycles modulo rotation | Containing two exactly opposite gains for the same mover |
|---|---:|---:|
| 4 | 96 | 96 |
| 6 | 16 | 16 |
| 8 | 8 | 8 |

A two-edge return also has opposite gains for its mover. Every projected closed walk contains a simple cycle, and in every case the two certified gains sum to zero, including their continuation terms. They cannot both be strictly positive under one additive utility vector.

**No candidate counterexample remains in this class.** Combined with the logged contiguous-cut exclusion, this closes period ten at \(m=12\); it does not prove Conjecture 3.15 for longer periods or larger instances.
