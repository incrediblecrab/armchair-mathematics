REPORT:

No counterexample was found. In all **339 trials** where the larger top \(U\) gave zero defect at \(x\) and every old eligible neighbor, an independent scan found **zero defect throughout \([x,U]\)**. No new eligible neighbor was positive either. The proposed search is exhausted for the tested tops at gains \(1,2,3\); the result supports the assertion but does not prove it.

Of the 216 cover failures, 192 had a single eligible positive witness, giving 48 seed pairs up to diagram symmetry. The counts below are seed–top trials on those representatives, after excluding the reconstructed radius-two neighborhood and the other identified prior searches.

| Length gain | Trials after exclusions | Reached after intermediate pruning | Zero at \(x\) and all old eligible neighbors | Positive anywhere in \([x,U]\) among those survivors |
|---:|---:|---:|---:|---:|
| 1 | 398 | 398 | 38 | 0 |
| 2 | 3,464 | 1,753 | 68 | 0 |
| 3 | 19,620 | 6,694 | 233 | 0 |

The intermediate pruning rule mattered: **150 of the 233 gain-three survivors** would have been missed by requiring zero defect at every watched vertex at each intermediate top.

For an exact gain-three example, take \(m_{cd}=2\), all other off-diagonal exponents \(3\), \(J=\{c,d\}\), and
\[
w=\mathtt{cabcabcabdc},\qquad x=\mathtt{adc},\qquad U=\mathtt{cabcabacabdbcb}.
\]
At \(w\), \(d_w(x)=11=\ell(w)\), and the unique eligible positive neighbor is \(y=\mathtt{bcbadc}\), of degree 12. At \(U\), \(A_U(x)=3\) and \(A_U(y)=2\), so both have degree \(14=\ell(U)\). The complete eligible upward endpoint list is `abacabdc`, `abdc`, `badc`, `bcbadc`, `cadc`, each of full reflection degree 14. Separately, **all 228 vertices** of \([x,U]\) have degree 14: neutralizing the old witness removed the positivity that a counterexample would need to retain.
