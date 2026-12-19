REPORT:

No counterexample. **Every planar odd ring in the proposed family has \(\chi_f=5/2\)**, strictly below \(8/3\). With weights repeated on each copy and normalized to sum to one per copy, the exact minimum of \(\alpha_w\) is \(2m/5\). It exceeds the counterexample threshold \(3m/8\) by \(m/40\). The odd closure does cost one vertex in the unweighted spoke ring, but it does not reduce fractional coverage.

Label \(a_i=i,\ b_i=8+i\) in \(GP(8,2)\). Join \(R_j\) of each copy to \(L_j\) of the next. The four-state recurrence gave:

| Deleted endpoints | \(L\) | \(R\) for the planar matching | \(\alpha\) at \(m=3,5,7\) |
|---|---|---|---|
| Spoke \(0,8\) | \(1,7\) | \(10,14\) | \(17,29,41\) |
| Outer \(0,1\) | \(7,8\) | \(9,2\) | \(18,30,42\) |
| Inner \(8,10\) | \(0,14\) | \(2,12\) | \(18,30,42\) |

The listed ports occur around a disk in order \(L_0,L_1,R_1,R_0\), up to reversal. The opposite matching is nonplanar for every odd \(m\ge3\): take disjoint paths from \(L_j\) to \(R_j\) in each piece. The reversed seams join these paths into one cycle. Retaining a path between the two paths in just three pieces gives a six-cycle with three opposite chords after suppression, namely \(K_{3,3}\).

**Exact fractional certificates.** Every piece contains the pentagon \(3,4,5,13,11,3\). For unit weights on its vertices and zero elsewhere, all 16 entries of \(F\) are \(2\), so \(\alpha_w=2m\) at total weight \(5m\). Thus no distribution can give every vertex marginal greater than \(2/5\). The following distributions attain \(2/5\) for every odd \(m\ge3\).

For the **outer and inner** rings, the digits \(0,\ldots,9\) encode the two-element subsets of \(\{0,1,2,3,4\}\) in lexicographic order. Each word assigns a pair to each surviving vertex in increasing vertex order.

| Opening | \(A\) | \(B\) | \(C\) |
|---|---|---|---|
| Outer | `35826705730473` | `76285373374037` | `90853430492149` |
| Inner | `07353709614691` | `70919073854835` | `15808516370397` |

Use the cyclic word \((AB)^{(m-1)/2}C\). Adjacent vertices have disjoint pairs, including at the four seam types \(AB,BA,BC,CA\). Choose one of the five elements uniformly and select every vertex whose pair contains it. This is an independent set with marginal \(2/5\) at every vertex.

For the **spoke** ring, each hexadecimal mask below is a local independent set, with bit \(v\) denoting vertex \(v\). Write \(m=2k+3\). Choose a row uniformly, concatenate \(k\) copies of its two-mask block with one copy of its three-mask block, then rotate uniformly among the \(m\) copies.

| Two-mask block | Three-mask block |
|---|---|
| `18a4 3248` | `6294 8c52 18a4` |
| `c42a 9824` | `6294 c42a 3248` |
| `6294 8c52` | `46a8 3248 8c52` |
| `6294 8c52` | `6294 304a 8c52` |
| `3248 44aa` | `9824 18a4 c42a` |

Both blocks close legally, and their final right masks agree within each row, so they also splice legally. Across the five rows, **each** surviving vertex occurs exactly four times in the two-mask column and six times in the three-mask column. Its marginal after rotation is therefore \((4k+6)/(5m)=2/5\).

This rules out the entire proposed odd-ring family, not just the three sampled lengths. It does not settle the conjecture for other graphs.
