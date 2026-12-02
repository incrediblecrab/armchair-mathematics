REPORT:
**No counterexample exists in the specified \(B_7,B_8\) marked-triple scan.** Exactly 947 pairs had \(q_w(x)=0\) and positive defect somewhere in \([x,w]\). In 945 of them, the right-descent filter excluded at least one positive upward reflection neighbor. It never excluded them all.

| Type | Maximal tops | Comparable maximal pairs | Pairs with \(q_w(x)=0\) | Of those, positive somewhere above \(x\) | Positive neighbors retaining \(K\): counts for 1, 2, 3, 4 survivors |
|---|---:|---:|---:|---:|---|
| \(B_7\) | 840 | 192,003 | 85,223 | 360 | 235, 117, 4, 4 |
| \(B_8\) | 1,344 | 474,432 | 194,216 | 587 | 381, 196, 5, 5 |

A \(B_8\) near miss had **one survivor out of 20**. In signed windows, take \(x=(1,3,2,-4,-5,-6,-7,-8)\) and \(w=(1,-2,-4,-3,-5,-6,-7,-8)\). Here \(\ell(x)=26\), \(d_w(x)=\ell(w)=48\), and \(K=D_R(x)\cap D_R(w)=\{s_2,s_4,s_5,s_6,s_7,s_8\}\). The unique positive upward neighbor retaining \(K\) was
\[
y=s_3x=(1,4,2,-3,-5,-6,-7,-8),\qquad \ell(y)=27,\qquad d_w(y)=49.
\]
Thus \(y\) itself, not just its maximal coset lift, detects defect \(1\).

The scan checked quotient Bruhat lower sets by both signed-prefix ranks and subword recurrence. It counted all \(n^2\) left reflection labels for degrees and tested descents on the actual endpoints \(tx\). Since every \(J\) for which \(x,w\in M_J\) is contained in \(K\), a survivor for \(K\) is a detector for every such \(J\). This rules out the proposed mechanism for these pairs, not in general.
