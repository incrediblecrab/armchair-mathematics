REPORT:

**No counterexample exists at size 15.** The exact computation certified Schur positivity for all 155 sources outside the paper’s hook and width-at-most-two classes, for every negative integer \(k\). Together with the paper’s theorems and the earlier computations, this extends the exhaustive frontier from size 14 to size 15. It supports Wilson’s conjecture but does not prove it in general.

For the priority case \(\mu=(6,4,3,2)\), \(k=-1\), the shift is \(q^{31}\). Of the 98 strictly dominated Schur targets, 51 vanished identically. Across all 98 there were 1,130 positive scalar coefficients, 2,986 zero, and none negative. The diagonal also vanished, but the unique dominance-maximal surviving target was \(\lambda=(4,4,3,2,1,1)\), with exact coefficient
\[
[s_\lambda]\frac{q^{31}J_{(6,4,3,2)}(x;q,q^{-1})}{(q-1)^{15}}
=q^{16}(1+q)^7(1+q+q^2).
\]
Thus the seven resonant cells kill the diagonal, not the integral form.

For the full sweep, vertical Pieri reconstruction followed by (1.1) gave the generic integral-form coefficients for **11,892 dominated source–target pairs**, before specialization. With \(m=-k\), \(D=\sum_c\operatorname{arm}(c)\), and \(B=\sum_c(\operatorname{leg}(c)+1)\), the scan used shift \(q^{Bm}\). For \(1\le m\le D\), all 3,870 source–parameter pairs divided exactly by \((q-1)^{15}\), yielding **194,371,786 positive coefficients, 13,819,882 zero, and none negative**.

For \(m>D\), exact division at \(m=D+1,\ldots,D+15\) certified divisibility identically: the numerator’s order-\(j\) derivative at \(q=1\) is a polynomial in \(m\) of degree at most \(j\), for \(0\le j<15\). All **166,234,620 fixed-residue** and **45,290,160 mixed** forward differences in the tail certificate were nonnegative. Their Newton expansions therefore cover every remaining \(m\), not just the sampled values.
