REPORT:

**No counterexample. The symmetric-pair hypothesis succeeds as an exclusion:** no integer progression with \(q\ne0\) can have square hits at all eight indices \(S=\{0,1,3,8,46,51,53,54\}\), at any height. This removes **36 distinct 13-hit masks** surviving the reconstructed filters. It does not settle \(Q(N)=Q(N;24,1)\) for \(55\le N\le57\).

**Rank certificate.** Put \(x=a/q\) and \(U=(x+27)^2\). For \(d=19,24,26,27\), the paired hits make \(U-d^2=(a+(27-d)q)(a+(27+d)q)/q^2\) a rational square. Thus a realization gives a finite rational point on
\[
C:\quad W^2=\prod_{r\in R}(U-r),\qquad R=(0,361,576,676,729).
\]
Split 2-descent used five coordinates on the squareclass generators \((-1,2,3,5,7,13,17,19,23,43,53)\). Starting with the 11 product-square equations, the cumulative constraint ranks at \(\infty,2,3,5,7,13,17,19,23,43,53\) were respectively
\[
13,\ 19,\ 23,\ 27,\ 31,\ 35,\ 39,\ 43,\ 47,\ 50,\ 50.
\]
The local images are reproducible from the branch-point classes and the integers \(-64\le U\le64\) with nonzero locally square right-hand side. The kernel has dimension \(55-50=5\): four independent rational 2-torsion classes and the class of \(D=[(936,3229200)-\infty]\), with squareclasses \((26,23,10,65,23)\). Hence the Jacobian has **rank exactly one**.

**Infinity-disk certificate.** The eight indices are distinct modulo 11. If \(x\) were 11-integral, the nonzero residues of \(x+i\) would all have square ratios, but zero together with either quadratic-character class has only six elements. Thus \(v_{11}(U)<0\), forcing the point into the unique infinity disk; the five branch roots are distinct modulo 11.

For the differentials \(dU/W,U\,dU/W\), the logarithm of \(8D\) is \((1683,3201)\bmod 11^4\). A first-order check uses the Mumford pairs of \(5D,13D\), in ascending coefficients modulo \(121\):
\[
((71,55,1),(93,23)),\qquad ((104,55,1),(115,12)).
\]
In \(\mathbf F_{11}[U]/(U^2+5)\), the matched-root displacement divided by \(11W\) is \(5+5U\). Its trace and the trace after multiplication by \(U\) are \(10,5\), respectively. The rank-one annihilator therefore normalizes to \((b+U)dU/W\), with \(b\equiv1303\pmod{1331}\). In the infinity parameter \(t=U^2/W\), this differential starts with \(-2\,dt\). Its integral has a unit linear coefficient and no zero on \(11\mathbf Z_{11}\) except \(t=0\). Infinity itself is therefore the only rational point in that disk, excluding every finite realization.

**Marginal coverage.** The 36 masks have six representatives up to translation and reflection. Rebuild them by adjoining one of the following five-index sets to \(S\), reflecting or not about \(27\), then translating by \(0,1,\) or \(2\):
```text
7,14,25,34,47    7,20,22,29,47    7,20,25,34,47
7,20,28,29,47    14,20,25,31,40   14,22,23,29,40
```
All have minimal length 55, avoid the 24 prior sextuple shapes, pass the reconstructed length and rigidity filters, and have explicit positive-square witnesses for every normalized five-subset of span at most 18. Their benchmark overlaps are only 2–5, so none was counted in the earlier pool requiring at least ten benchmark hits. The count of 36 is relative to the reconstructed filters, not an asserted intersection with an unavailable historical survivor list.
