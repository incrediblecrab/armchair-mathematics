REPORT:

The Steiner refinement is a sharp extremizer, **not a counterexample**. Writing \(R=B^2/(4AC)\) for the discriminant ratio of the gamma quadratic \(G(t)=A+Bt+Ct^2\), I obtain
\[
R=\frac{28}{5}+\frac{117}{25k}+O(k^{-2}).
\]
Every finite member of the specified family has \(R>28/5\), well above the failure threshold \(1\). Its dual Chow polynomial has four distinct negative roots.

**Exact computation.** Put \(Q_s=\binom{s}{4}\) and
\[
V(s)=\left(\binom{s-1}{3},\;4\binom{s}{3}-2s+3,\;\binom{s}{2}-1\right).
\]
For \(b=Q_n/Q_k\) and \(j=\lfloor16b/(3k)\rfloor\), the exact answer is
\[
(A,B,C)=(b-j)V(k)+jQ_kV(4)-V(n).
\]
This follows from Theorem 4.9: every flag \(h\)-entry contributing to \(A,B,C\) includes rank \(4\). In flag inclusion-exclusion, chains containing rank \(4\) are counted inside one hyperplane; chains omitting it are subtracted on the whole ground set. Below a size-\(s\) hyperplane the ranks \(1,2,3\) are ordinary subsets, giving the three entries of \(V(s)\). Thus the computation applies to the **first actual design** requested, without assuming that divisibility suffices for existence.

**Finite certificate.** Let \(h(s)=(s-4)(13s-21)\). The coefficient formula gives
\[
2(5B-20A-7C)=(b-j)h(k)-h(n).
\]
For \(k\ge6\), \(b-j\ge b/9\), \(h(k)\ge3k^2\), and \(b\ge(n/k)^4\). Hence for \(n\ge k^3\),
\[
(b-j)h(k)\ge \frac{n^4}{3k^2}>13n^2>h(n).
\]
Both \(A\) and \(C\) are positive because the first and third entries of \(V(s)/Q_s\) are strictly decreasing in \(s\). Consequently
\[
R>\frac{(20A+7C)^2}{100AC}\ge\frac{28}{5}.
\]
Thus \(G\) has two distinct negative roots, each lifting to two negative roots of \(H^*\) via \(t(1+x)^2=x\).

**Sharpness.** For \(j=\lfloor\lambda b/k\rfloor\) with fixed \(\lambda>0\), expansion of the exact formula gives
\[
\frac{k}{Q_n}(A,B,C)
=(4+\lambda,16+11\lambda,5\lambda)
+\frac1k(-4\lambda,48-16\lambda,12)+O(k^{-2}).
\]
The error is uniform for \(n\ge k^3\): subtracting \(V(n)\) costs \(O(k/n)\) after normalization, and rounding costs \(O(k/b)\). In particular,
\[
\lim_{k\to\infty}R-\frac{28}{5}
=\frac{(3\lambda-16)^2}{20\lambda(4+\lambda)}.
\]
Only \(\lambda=16/3\) attains the bound, with limiting \(A\)-weight \(4/7\) from size-four blocks and \(3/7\) from size-\(k\) blocks.

The lower bound also holds asymptotically for **all rank-five paving histograms**. Indeed, \(h(s)/Q_s\) decreases for \(s\ge5\), so after distributing the ground-set subtraction by four-subset counts, only size-four blocks can contribute negatively to \(5B-20A-7C\). Their exact contribution relative to their \(A\)-weight gives
\[
\frac{5B-20A-7C}{A}\ge
-\frac{12(13n-21)}{(n-1)(n-2)(n-3)}.
\]
The right side tends to zero, yielding \(\liminf R\ge28/5\). The proposed construction therefore establishes a sharp exclusion in this regime; it does not settle Conjecture 7.3 for general matroids.
