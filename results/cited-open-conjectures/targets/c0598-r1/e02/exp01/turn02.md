REPORT:
**No attachment mask survives.** Of the 1,023 nonempty choices for \(N(x)\cap H\), exactly 762 produce an induced \(P_6\) in \(H+x+v\). In all 261 remaining cases, two cops on \(H+x\) can catch a robber confined to \(H\). With optimal initial placement, 66 masks require exactly one cop turn in the worst case and 195 require exactly two.

The Petersen core \(H\) itself has **cop number 3**. Checking vertex subsets for connectivity and path degree sequence found 60 induced \(P_5\)s and no induced \(P_6\). Against two cops, all 210 states in which the robber starts outside both closed cop neighborhoods survive at the fixed point, with at least one such state for each of the 55 unordered initial cop pairs, including repeated vertices. The three vertices \(\{1,2\},\{1,3\},\{2,3\}\) dominate \(H\), certifying the upper bound.

For each attachment game, the fixed-point test started with \(S_1(C)=V(H)\setminus N[C]\). It retained \(r\in S_t(C)\) exactly when every legal cop move \(C\to D\) allowed a reply in \(N_H[r]\cap S_t(D)\), including passes. For every \(P_6\)-free mask, the fixed point was empty for **every** cop pair.

Thus a Petersen component of \(G-N[v]\) cannot shelter the robber against three cops in a connected \(P_6\)-free extension: one cop stays at \(v\), and the other two use only \(H+x\). This rules out the proposed core as a refuge, not other components or the conjecture in general. No counterexample was found.
