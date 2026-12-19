REPORT:

**No counterexample exists in the tested family for any \(s\ge4\):** this rules out every nine-vertex singleton fringe at \(n=s+10\), and every enlargement of exactly one bag to two vertices at \(n=s+11\).

At both orders, Theorem 2.1 gives \(\operatorname{sat}(n-s,P_6)=n-s-1\), so the strict edge screen is exactly \(L>e(B)\), counting actual fringe vertices after enlargement. Every edge of \(K_s\vee P_6\) lies in a \(K_{s+2}\). Thus every missing edge must have a common \(s\)-clique **before** insertion. No negative-excess candidate passed even this necessary condition; none required a six-vertex path test.

| Fringe | Skeleton cases in edge range | After degree bounds | Mask multisets reaching exact common-clique test | Passed |
|---|---:|---:|---:|---:|
| Nine singletons | 274,412 | 1,431 | 44,375 | 0 |
| One adjacent twin pair | 2,299,199 marked cases | 2,865 | 25,720 | 0 |

The enumeration generated all **274,668** unlabeled nine-vertex graphs. There was no arbitrary cutoff on \(s\). To see why the search is finite, take a fringe vertex missed by the maximum number \(D\) of core vertices and consider a repair there with a missing core neighbor. If a common \(s\)-clique uses \(h-1\) fringe vertices, at most \(h\) core masks meet those vertices or the repaired fringe vertex, and the repaired core mask meets only the latter. Hence \(D\le h\) and \(L\le(f-h)D+r(h-1)+1\), where \(f\) is the fringe order and \(r\) the maximum number of actual fringe vertices missed per row. Together with \(L\le fD\), this gives \(s+1\le L\le29\) for singletons and \(s+1\le L\le40\) for the adjacent pair.

A **nonadjacent** twin pair reduces to the singleton computation. Any counterexample must have minimum degree at least \(s+1\): a vertex of degree below \(s\) fails the common-clique test, and at degree \(s\) that test forces all its neighbors to be universal. Removing those \(s\) universal vertices leaves a \(P_6\)-saturated graph, so the host cannot beat the bound. Deleting one nonadjacent twin therefore removes at least as many fringe edges as missing core edges, preserving \(L>e(B)\). It also preserves every required common clique: if the deleted twin was used, substitute its mate. The singleton enumeration rules this out.

The hypothesis is therefore **dead through the first enlargement**. Larger bags or several enlarged bags remain unresolved; this is not a proof of the full conjecture.
