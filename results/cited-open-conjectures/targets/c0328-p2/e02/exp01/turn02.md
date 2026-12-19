REPORT:

No counterexample. The restricted KOH sum had **positive surplus at all 5,835,960 ranks tested**, and an interval argument shows that these summands suffice for every \(m\ge2,\ s\ge5\), not just in the finite search.

For all 4,524 pairs \(2\le m\le40,\ 5\le s\le120\), I summed the gains of the specified partitions other than \((3^m)\) and subtracted \(R(k)\). The minimum surplus was \(1\) in both regions:

| Region | Ranks tested | Minimum attained at \((m,s,k)\) | Other KOH gain | \(R(k)\) |
|---|---:|---|---:|---:|
| \(s<k\le d\) | 5,655,000 | \((2,5,6)\) | 3 | 2 |
| \(d<k<d+2m-1\) | 180,960 | \((2,5,11)\) | 2 | 1 |

At these two witnesses, the defining Gaussian products give gains \(10-7\) versus \(7-5\), and \(25-23\) versus \(15-14\), respectively. Both full gain differences are exactly \(1\).

**Why the bound works in general.** Through the midpoint, the residual can be written as
\[
R(k)=\sum_{r=0}^{m-1}
\left(\mathbf1_{k=6r}+\mathbf1_{6r+2\le k\le d+2r}\right).
\]
Indeed, \(p(k)-p(k-6m)\) counts solutions with \(v<2m\). Pairing \(v=2r,2r+1\) gives one solution exactly when \(k=6r\) or \(k\ge6r+2\). The difference of the two \(F\)-terms removes the latter contribution when \(k>d+2r\).

For each \(r\), the partition \((3^r,1^{3(m-r)})\) supplies gain \(1\) at its first rank \(6r\). To cover the interval, take \((3^r,2^j,1^t)\) with \(1\le j\le m-r\) and \(t=3(m-r)-2j\). By (23), its summand is
\[
q^eG(1,A)G(1,B)G(1,C),\qquad
e=6r+2j,\quad A=r(s-4),\quad B=A+j(s-2),\quad C=B+ts.
\]
Since \((1-q)G(1,C)=1-q^{C+1}\) and \(C\ge B\), its gain at \(e+n\) is at least \(1\) for every \(0\le n\le B\). Thus \(j\) covers
\[
[\,6r+2j,\ (r+j)s+2r\,].
\]
These intervals leave no gaps: their starts advance by two and \(B\ge3\). The first starts at \(6r+2\); the last ends at \(ms+2r=d+2r\).

Different \(r\) use distinct partitions, so simultaneous contributions to \(R(k)\) are covered without double counting. All omitted KOH gains are nonnegative through the midpoint. Hence the full Gaussian difference has nonnegative gains there; symmetry and its zero constant term give nonnegative, unimodal coefficients throughout this family.
