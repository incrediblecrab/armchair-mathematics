REPORT:

**No counterexample.** Every connected four-clique cyclic difference-mask board with layer size \(5\le q\le11\) has \(c(G)\le3\). Every connected five-clique board with \(q=11\) has \(c(G)\le4\). These bounds do not require path-freeness: the tested families are ruled out at \(k=6\) and \(k=7\), respectively. The general conjecture remains unresolved.

**Exact path search.** Of the 194,580 four-block multisets over \(\mathbb Z_{11}\), 191,750 gave connected boards. Of those, 178,955 had no dominating triple in three distinct layers, but **all 191,750 contained an induced \(P_6\)**.

For independent masks, the counts below are extension orbits with the fourth layer marked, starting from a \(P_6\)-free three-layer board containing an \(A,A,B,B,C,C\) induced cycle. No extension survived to require a three-cop fixed-point computation.

| \(q\) | No dominating triple in distinct layers | Also has a cycle missed by a fourth-layer vertex | Also \(P_6\)-free |
|---:|---:|---:|---:|
| 5 | 1 | 1 | 0 |
| 6 | 199 | 189 | 0 |
| 7 | 26 | 26 | 0 |
| 8 | 5,853 | 5,366 | 0 |
| 9 | 28,477 | 28,408 | 0 |

**Stronger game certificate.** Place one cop in every layer except \(J\). If the robber starts at \(J0\), move the cop from \(I\) into \(Jw\). The only possible safe replies are in \(T=N_I(J0)\). The moved cop covers \(T+w\) there; the other cops can simultaneously choose any translates of their incoming masks to cover the remainder.

For four layers, I enumerated all incoming mask triples modulo independent translations and permutation. Let \(b_{IJ}\) count starts in \(I\) from which no such winning move exists against \(J0\). After excluding immediate domination, every triple had a zero \(b_{IJ}\) except \((99,165,341)\) at \(q=10\) (bit \(t\) denotes residue \(t\)). Its bad-start counts were \((2,2,5)\). Thus even at \(q=10\) every row product is at most 20, so some omitted-layer column product is at most 20. For that layer, independent uniform cop starts leave an expected at most \(20/10^2<1\) robber starts defeating all swaps. Hence a placement defeats **every** robber start.

For five layers modulo 11, **30,777 of 51,494,751** nonempty proper incoming mask multisets passed the domination filter; **none** survived the swap. Choose a smallest incoming mask \(T\) and omit its source layer. For another mask \(S\), averaging over shifts gives
\[
\min_s |T\setminus(S+s)|\le |T|-\left\lceil |T||S|/11\right\rceil\le2.
\]
The remaining two cops can cover one leftover point each. This certifies capture within two cop turns. A full mask gives immediate domination with \(m-1\) cops; for an empty layer pair, guard all other layers and send the free cop to the robber’s confined clique. Thus neither boundary case supplies a candidate.
