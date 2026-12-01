REPORT:

**The conjecture is false.** Take \(S=WBB,\ T=WWBB,\ U=ST,\ V=TS\), and \(P=UUVV\). Its 28 rotations are distinct, so \(P\) is primitive. The reduced denominator of \(H_P\) has degree **exactly 21**, not 28.

**Exact certificate.** Set
\[
F=(x^2+2x^3)(x^2+2x^3+3x^4),\qquad Q=(1-F)(1+F^2).
\]
Then \(H_P=R/Q\), where the coefficients of \(R\), in ascending degree, are
\[
\begin{aligned}
(&28,12,24,40,41,-12,-87,-84,61,247,988,2552,\\
 &4664,6645,7968,7667,3603,-5182,-13257,-13486,-5944,1112,2112,288).
\end{aligned}
\]
Exact polynomial arithmetic gives \(\gcd(R,Q)=1\).

**How to reproduce the certificate.** For each rotation, write its periodic bits as \(b_i\) with \(B=1\). In the recurrent partition for \(P^k\), original row \(i\) has size \(28k-h\), where \(h=i-b_i\). The reverse rule permits first label \(h\le 2-b_{28}\) and, after label \(h\), a next label \(h'\le h+2\): the removed size becomes the new length, and each surviving row grows by one. Thus through depth 84 no label exceeds 168. For sufficiently large \(k\), newly appended ones remain too small to play, so these label words count the limiting inverse walks.

Process labels \(h=0,\ldots,168\) in order, starting with the empty word. The available multiplicity is \(b_1\) at zero and \(1-b_h+b_{h+1}\) thereafter. If the preceding two label counts are \(a,z\), there are \(s=a+z+\mathbf1_{h\le2-b_{28}}\) slots for inserting runs of \(h\). Using \(r\) copies contributes \(\binom{s+r-1}{r}x^r\) and updates the counts to \((z,r)\); zero copies always has weight one. Sum over rotations and multiply by \(1-x\): depth-\(d\) walks count partitions of level **at most** \(d\), since each partition has a unique forward path.

The resulting level counts start \(28,12,24,40,69,112,181,304\), also verified by direct partition enumeration through depth 7. Multiplying the exact series prefix by \(Q\) gives the displayed \(R\) followed by zeros in every degree **24 through 84**.

This finite check proves the identity, rather than merely fitting a recurrence. By Theorem 1.2, write \(H_P=A/B\) with degrees at most \(56,28\), respectively, and \(B(0)\ne0\). Then \(AQ-BR\) vanishes through degree 84 but has degree at most \(\max(56+21,28+23)=77\). Hence it is zero, certifying the predicted seven-degree cancellation and no further reduction.
