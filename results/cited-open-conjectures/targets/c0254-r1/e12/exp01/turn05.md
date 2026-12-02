REPORT:

No counterexample. Every one of the **323,669 edge orbits** in the 12,892 bridgeless, non-3-edge-colorable simple cubic kernels of order 22 produced an arm with \(O(-1)\). The proposed double miss does not occur, including at kernels with a 2-edge-cut.

| Kernel class | Kernels | White port only | Black port only | Both | Neither |
|---|---:|---:|---:|---:|---:|
| No 2-edge-cut | 7,868 | 5 | 0 | 205,510 | 0 |
| Has a 2-edge-cut | 5,024 | 1 | 0 | 118,153 | 0 |

Each test fixed the external parent black and required exactly 11 black vertices among the 23 arm vertices. Every positive witness was checked directly: no arm vertex had more than one same-color neighbor, counting the parent edge at the port.

For **any three of these arms**, including repetitions, use their white-port witnesses and a black hub. All three hub edges are bichromatic, and the total difference is \(D=1-1-1-1=-2\). The four triples with repetition of the exact L and R cap profiles also passed. No survivor required an independent UNSAT certificate.

**The hypothesis is ruled out for the specified kernels.** This supports Conjecture 1.2 but does not settle it for arbitrary cubic graphs.
