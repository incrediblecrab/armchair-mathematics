REPORT:

No counterexample: the frame \(U=-2^{-1}I\) attains the minimum central overlap, but an explicit \(4q\)-term zero sum rules out the entire family for every odd prime power \(q\ge5\).

**Certificate.** Put \(f=(q-1)/2\) and \(c=(q-5)/2\). In lower-point order \((0,e_1,e_2,e_3,\mathbf1)\) and upper-point order \((0,fe_1,fe_2,fe_3)\), select multiplicities
\[
(4,c,c,q-1,2)\ ;\ (0,q-1,q-1,2).
\]
Each layer contributes exactly \(2q\) terms. With the layer coordinate first, their integer coordinate sum is \((2q,fq,fq,2q)\), hence zero in \(C_q^4\). At the endpoint this single profile contributes exactly
\[
\binom{q-1}{4}\binom{q-1}{c}^{2}\binom{q-1}{2}^{2}>0
\]
indexed subsequences. It also survives every allowed loss parameter for this frame: it uses only two lower marks and no upper origin.

**Exact computation.** I enumerated all upper profiles and lower mark counts, weighting each feasible profile by its product of binomial coefficients. The central overlap counts distinct targets; \(N_{4q}\) counts indexed subsequences across **all** splits.

| \(q\) | Central upper targets | Lower holes hit | Central overlap | \(N_{4q}\) |
|---:|---:|---:|---:|---:|
| 5 | 68 | 0 | 68 | 13,254,300 |
| 7 | 133 | 4 | 129 | 162,005,497,536 |
| 9 | 218 | 1 | 217 | 3,075,891,246,759,520 |

Independent group-ring multiplication reproduced both indexed totals at \(q=5,7\) and gave \(N_q=0\) in both cases.

The overlap formula matched at all 12 tested values \(q=5,7,9,11,13,17,19,23,25,27,31,49\):
\[
\frac{5q^2+5q-14}{2}-h(q-1)-h(q),\qquad
h(s)=3\bigl(\lfloor s/3\rfloor-\lfloor s/4\rfloor\bigr)-2\mathbf1_{3\mid s}.
\]
The lower holes have sorted coordinates \((x,x,s-2x)\) with \(s\in\{q-1,q\}\) and \(s/4<x\le s/3\). Every coordinate is below \(q/2\), so \(a=2y\) and \(b=2(q-s)\in\{0,2\}\) reach every hole without wrap. No frame can lose more targets than there are holes. Yet even this optimal alignment removes only \(q/2+O(1)\) targets: at \(q=49\), it removes 22 of 6,118. This construction is therefore ruled out, not the general conjecture.
