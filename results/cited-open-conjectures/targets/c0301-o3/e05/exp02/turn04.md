REPORT:

**No counterexample: the fifth-inequality test gives exact agreement for every \(t\ge32\), not just for the sampled levels.** At \(D=10t+11\), the two normalized array coefficients have exactly the predicted difference of \(2\), and each separately meets its target.

| Profile | \([q^D]V_5\) | Arrays removed by the first omitted inequality | Full normalized coefficient | Proposed product, normalized |
|---|---:|---:|---:|---:|
| \((0,t,0)\) | \(t+1\) | \(t+1\) | \(0\) | \(0\) |
| \((1,t-2,1)\) | \(t+3\) | \(t+1\) | \(2\) | \(2\) |

**All-\(t\) certificate.** Write the profile as \((a,t-2a,a)\), and let \(J_{<10,t}\) be the normalized theta sum restricted to \(i^2+j^2<10\). The five-triple transfer uses the 324 filters of the 15 frequency vertices ordered by the path edges. A filter’s cost \(s\) is the sum of the part sizes of its minimal vertices. If \(r_s\) is the longest strict chain of filters of cost \(s\), the triangular transfer is annihilated by \(\prod_s(E-q^s)^{r_s}\), where \(E\) advances \(t\) by one.

The factors with \(s<10\) have total order 19; those with \(s\ge10\) form an operator \(P\) of order 77. For each profile, applying \(P\) to \(V_{5,t}-J_{<10,t}\) gave 19 consecutive **zero polynomials**, so the order-19 recurrence makes the result identically zero. Since \(r_{10}=3\), \(P\) also annihilates \((t+1+2a)q^{10t+11}\). Exact transfer then verified
\[
V_{5,t}-J_{<10,t}-(t+1+2a)q^{10t+11}
\equiv 0\pmod{q^{10t+12}}
\qquad(32\le t\le108).
\]
These 77 consecutive checks suffice: the coefficient of \(E^{77-j}\) in \(P\) is divisible by \(q^{10j}\), so the recurrence propagates the congruence as the cutoff rises by 10 per level. Thus the two diagonal generating functions for \([q^{10t+11}]V_{5,t}\), starting at \(t=32\), are exactly
\[
\frac{z^{32}(33-32z)}{(1-z)^2},
\qquad
\frac{z^{32}(35-34z)}{(1-z)^2}.
\]

The first omitted inequality removes nothing below \(D\). At \(D\) it removes precisely the arrays with \(t\) parts of size 10 and one of size 11: there are \(t+1\) splits of the size-10 parts between the two colours. On the product side, only \(i^2+j^2=10\) can reach \(D\), and equality requires \((2a+1)i=9\). This gives no points for \(a=0\) and exactly \((3,\pm1)\), both positive contributions, for \(a=1\). The proposed contrast is therefore **ruled out as a source of counterexamples**; it does not settle either conjecture in general.
