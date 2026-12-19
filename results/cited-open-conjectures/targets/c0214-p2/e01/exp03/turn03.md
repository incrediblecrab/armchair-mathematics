REPORT:

No counterexample was found. For **102,102 five-row cores**, every coefficient of \(\lvert\mathrm{ShPP}_{\lambda/\mu}(t-1)\rvert\) is nonnegative for **every** first-row extension length \(n\ge0\). The search exhausts cores \(\lambda=(m,m-1,a,b,c)\) with \(5\le m\le13\), \(m-1>a>b>c>0\), and all contained nonempty strict \(\mu\) with at most three parts and \(\mu_1<m\). At \(n=0\), exactly 17,160 of these cores had zero linear coefficient; none had a negative one.

The same all-length result held for \((7,6,4,2)/(3,1)\), for \((b+2,b+1,b,3,1)/(b,2)\) at \(b=5,\ldots,20,24,30\), and for all six additional five-row cores tested. For example, at \(b=5\) the exact linear coefficient for \((7+n,6,5,3,1)/(5,2)\) is
\[
[t]\Omega_n(t)=
\frac{48(n^3+50n^2+971n+5410)}
{(n+5)\prod_{j=7}^{13}(n+j)}.
\]
It is strictly positive even as it tends to zero with increasing arm length.

**Exact certificate used.** For a \(d\)-cell core, I enumerated ideals as strict partitions \(\mu\subseteq\nu\subseteq\lambda\), recording the first step \(s\) at which \(\nu_1=\lambda_1\) in each strict chain of \(k\) inclusions. With those counts \(A(k,s)\), I expanded
\[
\frac{(d-1)!(n+d)!\,\Omega_n(t)}{\prod_{i=0}^{n}(t+i)}
=
\sum_{k,s} A(k,s)\frac{(d-1)!}{(k-s)!}
\prod_{j=1}^{k-s}(n+j)
\prod_{j=k+1}^{d}(n+j)
\prod_{j=1}^{k-1}(t-j).
\]
Every monomial coefficient on the right was nonnegative in every tested core. Restoring the removed factors therefore certifies **all degrees in \(t\)**, not just the linear term or a finite sample of arm lengths. The proposed search is exhausted for these cores and supports the conjecture; it does not settle untested \(b\) or general skew shifted shapes.
