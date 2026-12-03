REPORT:

No counterexample occurs for \(\mathrm{PSU}_n(q)\) on totally singular Hermitian lines. **For \(n\ge3\), the minimum is \(39/112\), attained at \(\mathrm{PSU}_3(3)\)**, exceeding \(89/325\) by \(2707/36400\). Including dimension two, the minimum is \(1/3\), attained at \(\mathrm{PSU}_2(5)\). This excludes the proposed family, not other actions of these groups or Question 2.24 in general.

**Exact computation.** The determinant-sensitive recurrence screened 1,289 simple actions: every prime power \(q\le128\), with \(2\le n\le64\) for \(q\le9\) and \(2\le n\le24\) otherwise. Direct enumeration independently found that exactly **2,106 of the 6,048** elements of \(\mathrm{PSU}_3(3)\) fix none of its 28 singular lines. At \((n,q)=(6,2)\), the determinant correction gives \(41177/93555-20/1701=4453/10395\). The apparent violation at \((3,2)\) is genuine numerically—8 derangements out of 72—but the group is not simple.

**Why larger parameters cannot lower the minimum.** For \(n\ge3\) and \(q\ge5\), let \(X\) count fixed singular lines of a uniform element of \(\mathrm{SU}_n(q)\). Scalars do not affect \(X\). If a fixed line has eigenvalue \(\lambda\) of norm different from one, then \(\lambda^{-q}\ne\lambda\) is another field eigenvalue, and its eigenline is also singular. Thus a *unique* fixed line must have norm-one eigenvalue. Its stabilizer realizes all \(q^2-1\) scalings equally often: scale a hyperbolic pair by \(\lambda,\lambda^{-q}\) and correct the determinant on a nondegenerate line in its complement. Counting marked fixed lines therefore gives \(\Pr(X=1)\le(q+1)/(q^2-1)\). Transitivity gives \(\mathbb E X=1\), so
\[
\delta\ge\frac{1-\Pr(X=1)}2\ge\frac{q-2}{2(q-1)}\ge\frac38>\frac{39}{112}.
\]

For \(q=2,3,4\), the exact minima through dimension 40 among simple cases with \(n\ge3\) were respectively \(19/45,\ 39/112,\ 126/325\). To certify the remaining dimensions, put \(\epsilon_r=[r=1]\) and
\[
D_r(u)=(1-u)^{\epsilon_r}\sum_{k\ge0}a_r(k)u^k.
\]
The recurrence gives \([u^j]\log D_r=(b_r(j)-\epsilon_r)/j\), with zero linear term. At \(R=3/2\), the sum of absolute log coefficients weighted by \(R^j\) is at most
\[
\sum_{j\ge2}\frac{3(1/2)^j+4(3/4)^j}{j}\le\frac{21}{4}.
\]
Hence \(\sum_k |[u^k]D_r|R^k<3^6\). For \(r=1\), \(a_1(n)\) is a partial sum of the coefficients of \(D_1\); for \(r>1\), \(a_r(n)\) is a single coefficient. Since \(\sum_{r\mid q+1}\varphi(r)=q+1\le5\), every \(n>40\) satisfies
\[
\delta(n,q)\ge a_1(40)-5\cdot3^6(2/3)^{41}
>\frac{43}{100},
\]
using the computed \(a_1(40)\ge435976/10^6\) in all three fields.

Finally, in dimension two the recurrence simplifies to \(\delta(2,q)=(q+1-\gcd(2,q+1))/(2(q+1))\), giving the stated simple minimum \(1/3\).
