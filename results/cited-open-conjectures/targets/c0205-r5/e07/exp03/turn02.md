REPORT:
**No counterexample.** The sparse-heavy construction has no vertex of indegree and outdegree \(k\), but every heavy arc is dispensable. Its exact minimality defect is \(d=h=k(m+1)=n/2+k\).

I tested every original graph and every single-arc deletion against every vertex set of size at most \(k-1\), for \((k,m)=(2,2\text{–}3),(3,2\text{–}6),(4,2\text{–}4),(5,2)\). All 11 original graphs were strongly \(k\)-connected. At \(k=3\), the dispensable counts were **9, 12, 15, 18, 21** for \(m=2,\ldots,6\). In the smallest such case, all 79 vertex-deletion sets passed for the original graph and for each of the nine dispensable arc deletions; the other 33 arcs were critical.

The certificate extends to every \(k,m\ge2\). Take the stated cycle of \(2m\) bidirected \(k\)-cliques, with each bundle a matching joining equal labels, and add the \(m\) bundles \(Y_i\to X_i\). Every \(X\)-vertex has \((d^+,d^-)=(k,k+1)\), and every \(Y\)-vertex has \((k+1,k)\). The heavy arcs are precisely the added bundles and the return bundle \(Y_m\to X_1\).

After at most \(k-1\) vertex deletions, each clique remains nonempty and strongly connected, and each intact bundle retains an arc because its \(k\) arcs are vertex-disjoint. Thus **all added bundles can be omitted together**: the bag cycle still works. **Separately, the return bundle can be omitted**: the surviving bundles \(Y_m\to X_m\to Y_1\to X_1\) replace that step. Every remaining arc is critical by degree: after deleting it, removing the other \(k-1\) out-neighbors of its tail or in-neighbors of its head witnesses failure. Hence exactly \(2k^2m-k\) of the \(km(2k+1)\) arcs are critical.

This family is ruled out, not just unsuccessful at small orders. For rewiring that preserves the stated profile and reverse perfect matching, the supplied obstruction also gives \(d\ge km-3k>0\) when \(m>3\). Neither result settles the general \(k\ge3\) question.
