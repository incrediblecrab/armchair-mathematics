REPORT:
**No counterexample among the 16 affine \(A_5\) tops through depth six.** Of 53,375 pairs \((x,w)\) with \(x\in M_J\), 29,591 had \(q_w(x)=0\). Exactly 800 of those had positive defect somewhere in \([x,w]\). Every one had a positive upward reflection neighbor in \(M_J\): 200 had exactly one and 600 had exactly two. All 800 occurred at \(m=4\).

The predicted obstruction did not occur. In 592 of the 800 pairs, every positive upward neighbor retained both decreasing triples. In 104 pairs a positive neighbor retained only the first triple, and in 104 a positive neighbor retained only the second. Those two losses never occurred at the same base.

**An exact one-survivor example** is \(m=4\) with no swaps:
\[
w=(25,2,-21,28,5,-18),\qquad x=(5,-15,-16,28,25,-6).
\]
Here \(\ell(x)=58\) and \(d_w(x)=\ell(w)=64\). The complete list of eligible upward products, by left reflection label \(t_{a,b}\), is:

| \((a,b)\) | \(t_{a,b}x\) | \(d_w(t_{a,b}x)\) |
|---|---|---:|
| \((3,8)\) | \((5,-10,-21,28,25,-6)\) | 64 |
| \((3,12)\) | \((5,-6,-16,28,25,-15)\) | **65** |
| \((5,25)\) | \((25,-15,-16,28,5,-6)\) | 64 |
| \((6,8)\) | \((5,-15,-18,28,25,-4)\) | 64 |

The other positive product, \(t_{6,9}x=(5,-18,-16,28,25,-3)\), also has degree 65 but loses the first triple. Thus it is \(t_{3,12}x\) that witnesses the assertion.

The scan detected positive vertices along cover paths and counted **all** upward reflection edges by reduced-word deletion, including nonreduced deletion products. At depth \(h\), the exact defect is the upward count minus \(h\), since every upward endpoint is retained. Direct enumeration of periodic **value** swaps using the rank criterion of Proposition 6.2 independently reproduced the example’s degrees. This rules out the proposed bounded family as a source of counterexamples, not the possibility of a counterexample deeper in these intervals or elsewhere.
