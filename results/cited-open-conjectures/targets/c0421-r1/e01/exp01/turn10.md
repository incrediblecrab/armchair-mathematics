REPORT:

**No counterexample was found.** The prescribed Frobenius class gives the predicted quadratic number of distinct prefix hits, but it also forces \(p\) to be too large for that prefix to cover all nonresidues. Every tested prime with the prescribed signed cycle pattern had a survivor through the full range \(m=(p-1)/2\).

| Auxiliary \(\ell\) | Search bound on \(p\) | Good-reduction signed matches | Matches with a certified survivor |
|---:|---:|---:|---:|
| 3 | 1,024 | 89 | 89 |
| 5 | 16,384 | 121 | 121 |
| 7 | 1,000,000 | 180 | 180 |

For **\(\ell=7,\ p=239\)**, the only nonresidue hits through row \(6\) were \(139\) in row \(4\) and \(56,78,215\) in row \(6\): exactly four hits, with no overlap. Through row \(119\), there were \(71\) hits counting multiplicity, \(54\) distinct hits, and **65 survivors**. One exact certificate is
\[
7^{119}\equiv-1\pmod{239},\qquad \prod_{r=0}^{119}Q_r(7)\equiv146\pmod{239}.
\]
The product is reproducible from \(Q_0=Q_1=1\) and \((r+1)Q_{r+1}(c)=(2r+1)c^{r\bmod 2}Q_r(c)-rQ_{r-1}(c)\).

**The size obstruction is intrinsic.** For \(\ell\ge5\), the required Frobenius makes \(\ell\) the *least* positive quadratic nonresidue modulo \(p\). Indeed, if \(D_r\) is the product of the roots of \(Q_r\), then \(\sqrt{D_r}\in K\), and the Legendre coefficients give \(D_r/D_{r-1}=1/(2r-1)\) for even \(r\), \(r^2/(2r-1)\) for odd \(r\). Thus \(K\) contains \(\sqrt q\) for every odd prime \(q<2\ell-1\); the discriminant of \(Q_4\) also supplies \(\sqrt{30}\), hence \(\sqrt2\). On these quadratic fields the prescribed inertia power acts nontrivially only for \(q=\ell\). Now put \(t=\lceil p/\ell\rceil\). Since \(0<t\ell-p<\ell\), the number \(t\ell-p\) is a residue, so \(t\) is a nonresidue. Hence \(t\ge\ell\) and **\(p>\ell(\ell-1)\)**.

For **\(\ell=8191\)**, the coefficient valuations and reductions checked out in all \(4095\) Newton polygons. The resulting **4,194,304** distinct hits are conditional on a qualifying prime, not a counterexample at an explicit \(p\). In fact, the forced character signs give **\(p\ge175,204,161,382\)**, leaving **at least 87,597,886,387 prefix survivors**. For this bound, set \(N=2,000,000\) and mark \(b_z=1\) if every prime factor of \(z\) is below \(2\ell-1\) and none equals \(\ell\); otherwise mark \(b_z=-1\). Over all length-\(N\) windows in \([1,8,000,000]\), the sum of squares of the positive parts of the window sums was exactly \(175,202,161,381,597,004\). Since \(b_z\le(\frac zp)\), these windows and their disjoint reflections contribute at least twice that value to the complete quadratic-character second moment \(N(p-N)\).

Thus **exhaustion by the forced prefix is ruled out**, not merely unobserved. The later rows remain uncontrolled; the full-range computations favor the conjecture on the tested primes but do not prove it.
