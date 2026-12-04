REPORT:
**No counterexample found.** Positive line heights do make the proposed triple nef, and a big example attains \(Q=0\). The search disfavors the hypothesis but does not exhaust it: **120 branches remain open**, all with maximum hyperplane height \(h=6\).

Of 7,322 pairwise-spanning triples, there are 61 symmetry orbits. Enumerating every anchor excluded 42 orbits: 37 had a point intersection and five had an empty intersection, whereas the overload \(e=\sum_i z(R_i)-8>0\) requires every intersection to have height at least \(e\). The 19 surviving orbits represent 2,100 labelled triples. In each, the anchor forces positive heights on all three of its lines; other heights were left free.

| Sorted triple heights | \(h\) | Corrected exact result |
|---|---:|---|
| \((3,3,3)\) | 4 | All 19 branches excluded \(Q<0\) |
| \((3,3,3)\) | 5 | All 95 branches excluded \(Q<0\) |
| \((3,3,3)\) | 6 | 287 of 323 branches excluded \(V>0,\ Q<0\); 36 not started |
| \((3,3,4)\) | 6 | All 84 branches not started |

The open branches were not started before the run budget expired; they are **not** counted as UNSAT. The earlier apparent closure at \(h=6\) used an incorrect interval guard and is superseded. The corrected run used 725 exact interval cuts and 165 exclusions from certified nef vectors of volume zero. For \(h=7\), the Euler polynomial gives \(Q=0\); for \(h=8\), the Chow polynomial gives \(V=0\). Anchor bounds force \((3,4,4)\) into those two cases and force \((3,3,5)\) and \((4,4,4)\) to \(h=8\). No other profiles or smaller \(h\) remain.

**Rebuildable boundary examples.** On the specified dual, take \(A=124\) and \((R_1,R_2,R_3)=(123,145,246)\). For \(q=1,2,3\), set
\[
z_q(F)=q\max(0,|F\cap A|-1)
 +(3-q)\sum_i\mathbf1_{R_i\subseteq F}
 +(q-1)\mathbf1_{F=E}.
\]
All three marked heights are 3. Exact Chow and independent LLPP calculations give \((V,Q)=(1968,23),(1289,13),(424,0)\), respectively. In the last example, replacing \(2\mathbf1_{F=E}\) by \(2\mathbf1_{R_3\subseteq F}\) gives heights \((3,3,5)\) and **\((V,Q)=(0,-3)\)**: the sign turns negative, but bigness is lost.

These examples have integer witnesses on all 1,326 strict intervals. On \([P,B]\), put \(q\) on each new element of \(A\), omitting one if \(P\cap A=\varnothing\) and there is a new one. For each indicator support \(S\subseteq B\) not contained in \(P\), put its coefficient on the least element of \(S\setminus P\). Thus the equality and negative examples are both nef; neither contradicts the conjecture.
