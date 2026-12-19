REPORT:

**No counterexample.** The exact computation gives \(g(D(31,q))=g(D(32,q))=36\) for every prime power \(q\ge4\). The scale-one affine lift also succeeds at half-length \(54\), certifying girth \(108\) at \(k=103,104\) outside the exceptional characteristics listed below. The general conjecture remains open.

**Half-length 18.** Write \(B(a)=(-1-a,a,1)\). Concatenating \(B(a)\) for
\[
a=-5/4,\;-13/5,\;-8/13,\;5/8,\;1/15,\;4
\]
gives an 18-weight tuple \(Z\) with exact transfer trace \(X^{18}\). Starting with \(w_1=1\) and setting \(w_{i+1}=1/(Z_iw_i)\) gives the half-word
\[
w=(1,4,-1/5,-5,-1/8,40/13,13/40,-8,13/64,64/13,-1/8,-64/5,-5/64,12,5/4,4/5,-1/4,-1).
\]
The full increment word is \(w\Vert(-w)\), with no reversal. Its letters reduce to nonzero elements in every characteristic except \(2,3,5,13\). The following replacement halves cover all four exceptions; powers denote concatenation.

| Characteristic | Half-word \(w\) |
|---|---|
| \(2\) | \((a,1^7,a+1)^2\), for any \(a\notin\{0,1\}\) |
| \(3\) | \((1,1,-1,-1)^4\Vert(1,1)\) |
| \(5\) | \((1,2,3,2,4,2,3,1,3,2,4,2,3,1,3,2,3,4)\) |
| \(13\) | \((1,3,3,9,5,8,5,7,6,11,5,7,2,9,4,10,10,12)\) |

Over \(\mathbb F_{13}\), exactly **8 of 132** scale/start pairs gave legal cyclic orbits: \((3,3),(3,9),(4,7),(9,3),(9,9),(10,3),(12,5),(12,9)\). The first gave the orbit \((3,1,9,3,4,9)\) used for the table. Over \(\mathbb F_5\), only \((4,1)\) worked among 12 pairs, giving \((1,2,2,2,2,3)\). Neither field required a factorization search.

**Graph certificate.** At each of \(k=31,32\), replay started at the zero edge, incremented \(l_0,r_0\) alternately starting on the left, and solved (1) in increasing coordinate order, setting \(l_1=l_2\) immediately after coordinate 2. For every word above, both endpoints returned to zero after 36 moves, with 18 distinct vertices recorded per part. The characteristic-two replay was a polynomial identity in \(\mathbb F_2[a]\). On specialization or reduction, every increment remains nonzero under the stated conditions, including the last right increment and first left increment at the cyclic join. Thus the replay certifies a BC, and the paper’s lower bound makes it a girth cycle.

**Half-length 54.** For the explicit \(Z\) above, the affine return map was exactly \(y\mapsto-4y+557/4\). Its fixed point gives \(x_1=1/y=20/557\). Iterating \(x_{i+1}=-1-Z_i/x_i\) avoided \(0,-1\) at all 18 inputs; the last was \(x_{18}=-557/577\), and \(x_{19}=20/557\) closed the orbit. To rebuild the certificate, concatenate \(B(x_1),\ldots,B(x_{18})\), recover \(w\) by the same reciprocal recurrence, and use \(w\Vert(-w)\). Its transfer trace was exactly \(X^{54}\); replay at both \(k=103,104\) returned the zero edge after 108 moves with 54 distinct vertices per part.

The rational half-length-54 certificate reduces legally in every characteristic except
\[
2,3,5,7,11,13,19,31,67,71,179,461,547,557,577,661.
\]
These are exceptions to **this certificate**, not counterexamples to the conjecture.
