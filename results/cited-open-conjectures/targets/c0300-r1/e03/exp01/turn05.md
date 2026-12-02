REPORT:
No counterexample. Every tested join admitted a distribution on independent sets with every vertex marginal **exactly \(3/8\)**. Incompatible port distributions did occur, but in every such case a different local distribution repaired the join.

The search covered all connected triangle-free subcubic planar patches on at most nine vertices, plus patches from the sharp examples obtained by deleting a cubic vertex or an adjacent cubic pair. Only joins with at least twelve degree-three vertices were counted.

| Cofacial ports | Noncrossing matching presentations checked directly | Presentations certified including spanning subgraphs |
|---|---:|---:|
| 3 | 226,476 | 1,431,636 |
| 4 | 748,320 | 3,554,256 |

These count presentations, not distinct graphs. Every direct check found eight equiprobable local independent sets on each side and a perfect matching of their rows with disjoint port masks. This gives an exact rational coupling: each matched row pair has mass \(1/8\). Deleting edges preserves the certificate.

**The sharp-patch tests distinguish failure of a fixed coupling from failure of the conjecture.** Of 348 matching presentations, 48 had incompatible inherited distributions, all with four ports. Their exact Hall deficits were \(1/8\) in 24 cases and \(2/8\) in 24. After allowing the distributions to change, 40 of those joins had \(\chi_f=5/2\) and eight had \(\chi_f=8/3\).

One of the eight equality cases can be rebuilt as follows. On the left take the cycle \(1-2-5-4-3-1\) and paths \(1-8-9-2\), \(4-0-7-6\). On the right take \(K_{2,2}\) between \(\{16,17\}\) and \(\{18,19\}\), and add paths \(16-20-21-17\), \(18-10-11-19\), \(11-13-12-15-14\). Match \(0\) to \(12\), \(3\) to \(10\), \(5\) to \(14\), and \(6\) to \(13\). Five inherited left rows had only four compatible right rows. Nevertheless, the following eight equiprobable **joint** independent-set masks contain each vertex exactly three times, with bit \(v\) denoting vertex \(v\):

`219540, 219540, 1189379, 1839436, 1867881, 2205346, 2394217, 2647570`

Unit weights on \(\{10,11,16,17,18,19,20,21\}\), zero elsewhere, give \(W=8\) and exact maximum independent-set weight \(A=3\). Thus \(8A=3W=24\): the join is sharp, not a violation. The incompatibility hypothesis is ruled out for the tested patch families; the general conjecture remains unsettled by this computation.
