REPORT:

**No counterexample exists among the specified one-cut rectangular tops in \(B_n\).** The only zero-defect starts with positivity above occur for the unit rectangle \(r=C=1\). Each has exactly one positive upward reflection neighbor in \(M_J\), and that neighbor is a cover of defect \(1\). This settles the tested family, not the general assertion.

The exhaustive full-group computation in \(B_2,\ldots,B_6\) checked **70 tops and 5,056 comparable maximal pairs**. Of 2,438 zero-defect starts, 35 had positivity above; all 35 had the unique detector. The interval and degree computations used all \(n^2\) reflections, filtering by maximality only when selecting detectors.

**Exact count in every rank.** For \(x=w_0h(V)\), let \(F\) count reflections \(t\) for which \(tx\not\le w\). Then \(q_w(x)=rC-F\), since \(\ell(w)=n^2-rC\). In reversed order, a reflection is missing precisely when it takes \(b\) below \(r\). At \(b=r\), the four ways to gain good letters give
\[
F=r(C-d)+d+d(r-d)+\binom d2=rC-\binom d2.
\]
At \(b=r+1\), only correcting two small negatives at once suffices, so \(F=\binom d2\); at \(b\ge r+2\), \(F=0\).

Thus a zero start at \(b=r\) has \(d\le1\) and no positivity above: both terminal-segment counts \(b,d\) can only decrease in reversed order, and interval membership requires \(b\ge r\). This also covers nonmaximal witnesses, since membership and the reflection count depend only on the first \(k\)-set. At \(b=r+1\), the bound \(d\le1+\min(r,C)\) makes the defect strictly positive except when \(r=C=1,\ d=2\). The balanced family \(r=C=m\) attains defect \(\binom m2\), not zero for \(m>1\).

**Why the last detector survives.** In the exceptional case \(a=k\), the first block of \(h(V)\) consists of the positives in \([1,k]\setminus\{i,j\}\), followed by \(-j,-i\), with \(i<j\). A positive upward move must keep \(b=2\) and lower \(d\). Its labels are exactly the \(4(n-k)\) signed swaps between one of \(i,j\) and an index \(c>k\). To keep the suffix positive and increasing requires the ordinary swap with \(c=k+1\); to keep the first block sorted requires swapping \(j\), not \(i\). Hence the sole detector is **the ordinary left value swap \((j,k+1)x\)**. It has \(b=2,d=1\), hence defect \(1\). In \(B_{30}\), all 4,060 exceptional starts were checked: 125,860 positive upward neighbors before filtering, 4,060 afterward, of which 3,654 were nonsimple covers.

For a reproducible instance, take \(n=6,\ k=a=4,\ r=1,\ (i,j)=(1,2)\). Then
\[
w=(-1,-2,-3,-5,-4,-6),\qquad x=(-3,-4,2,1,-5,-6).
\]
Here \(d_w(x)=\ell(w)=35\). Of eight positive upward neighbors, only \(y=(2,5)x=(-3,-4,5,1,-2,-6)\) retains \(J\); it has \(d_w(y)=36\) and \(\ell(y)=22=\ell(x)+1\).
