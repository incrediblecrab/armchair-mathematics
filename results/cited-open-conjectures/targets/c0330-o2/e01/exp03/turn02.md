REPORT:

**No counterexample exists in the specified two-class cyclic family.** The exact search covered all 3,735,552 raw \((t,s,A,B,C)\) choices. Of these, 3,657,206 had strictly fewer edges than the conjectured value, and **none was saturated**.

Each table entry lists results for \(s=t-2,t-1,t\), in that order. Counts include all rotations of \(C\).

| \(t\) | Conjectured edge counts | Strictly below bound | Passed common-clique test | Saturated below bound |
|---:|---|---|---|---|
| 8 | 83, 91, 98 | 60,653; 64,020; 65,203 | 0, 0, 4 | 0, 0, 0 |
| 9 | 107, 116, 124 | 121,670; 127,858; 130,238 | 0, 0, 2 | 0, 0, 0 |
| 10 | 134, 144, 153 | 1,006,680; 1,035,444; 1,045,440 | 0, 0, 4 | 0, 0, 0 |

The common-clique test is necessary: every edge of \(K_s\vee P_5\) lies in a \(K_{s+2}\), so the endpoints of any missing edge must already have an \(s\)-clique in their common neighborhood. This alone eliminated every below-bound graph with \(s<t\).

The ten survivors at \(s=t\) have a single explicit description: up to exchanging layers, \(A=\mathbb Z_t\setminus\{0\}\), \(C=\mathbb Z_t\), and \(B=\varnothing\) or, for even \(t\), \(B=\{t/2\}\). **Adding the missing edge \(01\) in the \(B\)-layer fails in every case.** That layer was empty or an antipodal matching, so after the addition its largest component has at most four vertices. It cannot contain \(P_5\). Nor can a different center rescue a copy: the \(t\) universal vertices of the \(A\)-layer can always replace its center, swapping roles with any universal vertices used on the path. This rules out the hypothesis, not the conjecture outside this family.
