REPORT:

**No counterexample: the minimum off proper Horn walls is exactly \(H(1)=4\) in every block ordering, with no cutoff on the drops.** This rules out the proposed rank-eight family as a source of a strict-Horn counterexample. It does not settle KTT on the walls or for other families.

The drops-\(1\)–\(8\) search contained 51,123 strict parameter vectors beyond the reported spread exclusions across four representative orders. For the cutoff-free computation, fix the first flag’s drop positions at \((2,4,6)\), and write \(P_0=(2,5)\), \(P_1=(3,5)\), \(P_2=(3,6)\) for the other flags’ positions. The table gives **all minimal strict drop vectors**, concatenated in flag order. Exchanging the last two flags and dualizing all three covers the remaining orders.

| Last two flags | Minimal strict drop vectors | Exact LR count at each |
|---|---|---:|
| \(P_0,P_0\) | \((2,1,2,2,2,2,2)\); \((2,2,1,2,3,2,3)\) | 4 |
| \(P_0,P_1\) | \((2,2,1,2,2,2,2)\) | 4 |
| \(P_0,P_2\) | \((1,2,1,2,2,2,2)\) | 4 |
| \(P_1,P_1\) | \((1,2,1,2,2,2,2)\); \((2,2,2,2,2,2,2)\) | 4 |

The cutoff-free check certified generators for each real weak Horn cone by exact facet enumeration. Every independent seven-generator basis had index 1 or 2 in the integral trace lattice. Subtracting whole generator multiples to leave each positive coefficient in \((0,1]\) preserves strictness. Enumerating those bounded representatives and testing weak-Horn differences gave exactly the minima above.

Exhaustive LR-tableau enumeration gave four tableaux at each minimum. Every other strict boundary is a listed minimum plus a weakly feasible integral boundary. By saturation the latter has an integral hive; adding that hive to the four distinct hives at the minimum preserves their distinctness. Thus **no strict boundary reaches the premise \(H(1)=3\)**, independently of any assumption about stability or fiber dimension.
