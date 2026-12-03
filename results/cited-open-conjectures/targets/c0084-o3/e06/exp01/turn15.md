REPORT: **The unrestricted affine \(\widetilde G_2\) counterexample query was UNSAT.** For every \(x\le w\) in this type, if \(q_w(x)=0\) and some \(z\in[x,w]\) has positive defect, then an upward reflection neighbor of \(x\) has positive defect. There was no bound on top length or corank. This rules out the proposed counterexample in affine \(G_2\), including its finite-parabolic quotients by the stated coset reduction; it does not settle other types.

For each top, let \(Z=\{x\le w:q_w(x)=0\}\), let \(P=I_w\setminus Z\), and write \(\operatorname{Pre}(S)=\{x\in I_w:\exists\,y\in S,\ x\to y\}\). The detected zero bases are \(D=Z\cap\operatorname{Pre}(P)\). The exact query was
\[
(Z\setminus D)\cap\operatorname{Pre}(D)\ne\varnothing.
\]
This tests existence of a failure, not merely a proxy: on a saturated chain from an undetected zero to a positive vertex, the first vertex outside \(Z\setminus D\) must lie in \(D\). Conversely, an edge from \(Z\setminus D\) to \(D\) gives a positive vertex two upward edges away and none one edge away.

| Dominant top coordinates | Tops or unbounded templates | With detected zeros | With a failure |
|---|---:|---:|---:|
| \(0\le A,B<3\) | 876 finite tops | 40 | 0 |
| \(A\ge3,\ B=0,1,2\), respectively | 72, 144, 144 | 25, 20, 0 | 0 |
| \(B\ge3,\ A=0,1,2\), respectively | 72, 144, 144 | 4, 0, 0 | 0 |
| \(A,B\ge3\) | 144 | 0 | 0 |

**Why the computation is unbounded.** In simple-root evaluation coordinates, the fundamental translation words were `0212012121` and `021212`. For each word \(U\), exact subword enumeration gave \(I_{U^3}=\bigcup_{v\in V}t_v I_{U^2}\), where \(V\) is the finite Weyl orbit of its translation vector. The interval sizes were \(352\to852\) and \(112\to276\), respectively. Appending another block preserves the equality by the subword property, and the orbit of translations commutes setwise past any prefix. Thus clipping \(A,B\) at 3 leaves only exact orbit-addition recurrences.

For each finite orientation, interval membership was encoded by the twelve signed-root support inequalities on its translation. The seed polygons were checked against **1,555,173 exact subword incidences**. All **12,096** polygon-update identities, reduced by symmetry to 952 classes, had empty integer set difference at unrestricted parameters. In each of the six reflection directions, the destination polygon cuts out an integer interval of mirror indices; its cardinality is zero if empty and otherwise \(\max-\min+1\). Summing those six counts gives \(d_w\), including noncovers. Exact Presburger emptiness checks then gave the table above.

**Near-miss certificate.** For \(w=(01212)^9\,1\) and \(x=212(012)^{11}\), independent subwords gave \(|I_w|=2068\), \(\ell(w)=46\), \(\ell(x)=36\), and \(d_w(x)=46\). All six covers have degree 46. Of the four upward neighbors three ranks higher, the \(\alpha_1\) mirrors at levels \(-1,2\) give degree 46, but the \(\alpha_2\) mirrors at levels **\(-7,1\)** both give **47**. Thus checking only covers would miss the positivity; checking all upward reflection neighbors detects it exactly as the corrected statement requires.
