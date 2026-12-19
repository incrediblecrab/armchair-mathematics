REPORT:

No counterexample occurs in either proposed Grassmann family. Their exact minimum is \(2/7\), attained by the plane actions of \(\mathrm{PSL}_3(2)\) and \(\mathrm{PSL}_3(4)\), equivalently their dual line actions. This exceeds \(89/325\) by \(27/2275\). The search hypothesis is ruled out; Question 2.24 for other actions remains unresolved.

The exact scan covered 510 parameter choices: planes for \(q=2^e\), \(1\le e\le12\), \(3\le n\le36\), and every \(1\le k\le\lfloor n/2\rfloor\) for \(q=4\) and \(3\mid n\le36\), counting overlaps and the dual seed once. For the shared target \((n,q,k)=(6,4,2)\), the result was
\[
\delta=\frac{149904371541344256000}{361310134959341568000}
      =\frac{2433278}{5864859}.
\]
At every tested multiple of three over \(\mathbb F_4\), \(k=1\) minimized the proportion.

**Certificate beyond the scan.** Put \(t=q-1\). Let \(B_m(a)\) be the proportion in \(\mathrm{GL}_m(q)\) with determinant \(a\) and no characteristic-polynomial factor of degree \(\le k\). Let \(L_j(a)\) be the fraction of \(\mathbb F_{q^j}^{\times}\) having norm \(a\) and degree \(>k\) over \(\mathbb F_q\). The logarithmic derivative of the rational-canonical-form mass product gives the exact recurrence
\[
mB_m=\sum_{j=1}^m L_j*B_{m-j},\qquad B_0(a)=\mathbf1_{a=1},
\]
where convolution multiplies determinants. A degree-\(d\) irreducible contributes its \(d\) roots to the logarithmic derivative precisely when \(d\mid j\).

Write \(D_j=1-\sum_aL_j(a)\). If \(tL_j(a)\ge u\) for \(j>k\) and \(\sum_{j>k}D_j\le D\), induction gives
\[
tB_m(a)\ge C=\frac{u}{2k+1+D}\qquad(m>k).
\]
Indeed, the \(j=m\) term contributes at least \(u\) to \(mtB_m(a)\); the terms \(k<j<m-k\) contribute at least \(C(m-2k-1-D)\). For \(n\ge2k\), each small-factor primary dimension \(s=0,\ldots,k-1\) gives a disjoint derangement event: an invariant \(k\)-space cannot fit in that component or project nontrivially onto the remaining component. The unrestricted \(\mathrm{GL}_s\) mass is one, so each event has determinant-one conditional mass at least \(C\). Scalars fix every subspace, hence \(\delta(\mathrm{PSL}_n(q))\ge kC\) in this action.

| Parameters | \(u\) | \(D\) upper bound | Result for \(n\ge2k\) |
|---|---:|---:|---:|
| \(q\ge4,\ k\ge2\) | \(3/4\) | \(2/9\) | \(\delta\ge27/94>2/7\) |
| \(q=2,\ k=2\) | \(4/5\) | \(4/7\) | \(\delta\ge56/195>2/7\) |

For the first row, discarded elements lie in proper subfields, giving \(tD_j\le q^{1-\lceil j/2\rceil}\) for \(j>k\). Since norm fibers are equal, \(tL_j(a)\ge1-tD_j\); summing the geometric bound from \(j=3\) gives \(D\le2/9\). For the second row, \(D_j=(2^{\gcd(2,j)}-1)/(2^j-1)\), at most \(1/5\) for \(j\ge3\), with sum at most \(1/7+(24/7)\sum_{j\ge4}2^{-j}=4/7\).

Two boundary cases finish the certificate. For \(q=4,k=1\), the conditional masses \(3B_m(a)\), with determinant one first, are \((2/5,2/5,2/5)\) at \(m=2\) and \((2/7,1/3,1/3)\) at \(m=3\). Here \(D_j=3/(4^j-1)\), so \(D\le4/15\); for \(j\ge4\), \(3L_j(a)\ge82/85>(2/7)(3+4/15)\). The same induction therefore gives a strict bound above \(2/7\) from \(m=4\) onward.

Finally, in dimension three a plane derangement has irreducible characteristic polynomial. The norm-one subgroup of \(\mathbb F_{q^3}^{\times}\) has order \(T=q^2+q+1\) and contains exactly \(\gcd(3,q-1)\) base-field elements. Thus \(\delta=(T-\gcd(3,q-1))/(3T)\): it equals \(2/7\) at \(q=2,4\) and is at least \(70/219>2/7\) for every even \(q\ge8\).
