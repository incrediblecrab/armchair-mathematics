REPORT:

**No counterexample exists in this family.** For \(r=k=4\), every odd prime power \(q\ge5\), every \(0\le D\le q-5\), and every invertible upper frame, the length-\(8q-4\) sequence has
\[
N_q=0,\qquad N_{4q}\ge \frac{11(q-3)(q-1)}8>0.
\]
Thus concentrated loss is ruled out as a counterexample mechanism here; the general conjecture remains unresolved.

Keep whichever of \(e_1\) and \(u\) has more copies. Either forms an invertible simplex with \(0,e_2,e_3\), and its cap is \(q-1-d\), where \(d=\min(D,q-5-D)\). The exact number of distinct targets reachable with \(2q\) retained lower terms is
\[
F_q(d)=[z^{2q}](1+\cdots+z^{q-1-d})(1+\cdots+z^{q-1})^3.
\]
Indeed, the target determines the three non-origin counts modulo \(q\), their caps determine them as integers, and the length fixes the origin count. The upper simplex likewise reaches \(F_q(0)\) targets. Every lower target whose negative is reached upstairs gives a distinct \(4q\)-term count profile and hence at least one indexed witness. Since \(F_q(d)\) decreases with \(d\), the weakest bound occurs when the two competing caps are equal. Exact coefficient extraction there gives
\[
F_q((q-5)/2)+F_q(0)-q^3=\frac{11(q-3)(q-1)}8.
\]

For an indexed check, take \(q=9\), upper base \((2,1,3)\), and frame columns \((1,1,1),(1,2,1),(1,1,2)\). Summing \(\prod_g\binom{M_g}{x_g}\) over all zero-sum profiles of length \(36\) gave **\(N_{36}=4{,}523{,}626{,}445{,}392{,}704\)** at the equal-cap case \(D=2\), and **\(N_{36}=9{,}265{,}887{,}074{,}294{,}400\)** at \(D=4\), where retaining \(u\) is better. Both have \(N_9=0\): nine terms summing to zero must lie in one layer, where either the binary lower coordinates force all selected points to coincide or the upper frame forces every count to be divisible by nine. Neither is possible under the caps.
