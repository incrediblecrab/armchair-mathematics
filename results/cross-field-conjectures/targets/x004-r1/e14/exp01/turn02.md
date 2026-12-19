REPORT:
**The maximal-corner hypothesis holds: no closed walk of at most ten strictly profitable adjacent swaps exists for two agents**, for any number of items and even from arbitrary entry reports. This supports Conjecture 3.15 but does not prove convergence. A counterexample now requires a cycle of length at least 12.

The exact enumeration covered 68 models, 7,850 projected states, and 5,302 undirected edges with nonzero formal gain. The directed simple-cycle counts, modulo rotation, were:

| Length | 2 | 4 | 6 | 8 | 10 |
|---|---:|---:|---:|---:|---:|
| Cycles | 5,302 | 1,040 | 808 | 624 | 904 |
| Feasible | 0 | 0 | 0 | 0 | 0 |

**Every cycle had a two-row infeasibility certificate:** two moves by the same agent had gains \(g\) and \(-g\), coefficient for coefficient, including all continuation variables. Adding their required inequalities gives \(0\ge2\). No tail realization or best-response check was needed.

The enumeration covers every such return because each used mover/cut pair must occur at least twice to restore its prefix set. Hence there are at most five pairs, and projection at a maximal used corner leaves a nonempty closed walk in two leading blocks of total size at most seven. That walk contains an enumerated simple cycle. The replay did **not** assume spectators could be deleted: for an allocation-changing swap, the set already picked at the first difference is the union of the two prefixes preceding the pair. Otherwise the opponent would still have an item above both, pick it next in both traces, and let the mover collect both swapped items. Both outside parities were tested, and continuation payoffs were shared only for the same mover, next picker, remaining labeled items, and surviving orders. Thus each cancellation holds for every fixed completion of the tails.
