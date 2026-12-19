REPORT:

No counterexample to Conjecture 1.1 was found, and no nine-point antichain was found with \(6D_9<t_4\). The missing-trace strategy **rules out every auxiliary failure with at least two unshattered pairs** throughout \(86\le |B|\le108\). It also rules out every one-pair case with \(|B|\ge91\).

**Two missing pairs.** For disjoint pairs, exact inclusion-poset widths over all 16 choices of forbidden traces had maximum **85**. For overlapping pairs the maximum was **90**; only forbidding \(00\) on both pairs, or \(11\) on both, gave width above 85. In those cases the smaller slice has at most 20 members, so the opposite eight-point slice has size at least 66. Its exhaustive enumeration gave:

| Dense slice size | 66 | 67 | 68 | 69 | 70 |
|---|---:|---:|---:|---:|---:|
| Permutation orbits | 95 | 16 | 4 | 1 | 1 |
| Minimum shattered four-sets | 61 | 64 | 66 | 68 | 70 |
| Minimum distinct anchors, either slice orientation | 60 | 64 | 66 | 68 | 70 |

Thus the size-86 profile allowing only two anchors is impossible in this branch. More generally, the dense slice shatters every triple, and the smaller slice shatters at least six pairs on its six free coordinates. This gives \(h_2\ge34,\ h_3\ge62\). Writing \(a=h_4-t_4\), the exact score is
\[
14(6D_9-t_4)=756+63h_2+48h_3+14(h_4+a)-84|B|.
\]
The resulting lower bounds at sizes \(86,87,88,89,90\) are respectively **344, 358, 330, 302, 274**.

**One missing pair.** A forbidden mixed trace has width 91, and all feasible sizes in the target window were excluded. A forbidden \(00\) or \(11\) has width 105; sizes **91–105** were excluded. At size 90 the completed search left three uncertified containers. One can be rebuilt by taking \(T=\{1,2,8\}\), selecting all six four-sets containing \(T\), and choosing 84 of the 90 five-sets that meet \(\{8,9\}\) and do not contain \(T\). The deletion bound for this container was \(-275\), **not** an observed negative score for any choice of the 84 sets. The size-86–89 search was incomplete.

**No missing pair.** Dense-fiber bounds did not settle roots of size three or four. For example, at size 86 with every triple shattered, the required inequality is \(h_4+a\ge12\); for a four-set missing its empty trace, the rooted relaxation certified only \(h_4\ge3\). The evidence favors the auxiliary inequality, but neither a surviving container nor a relaxed count vector is a counterexample to it or to the conjecture.
