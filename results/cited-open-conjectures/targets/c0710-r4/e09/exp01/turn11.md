REPORT:

**No counterexample.** For \(S=\{0,3,4,10,13\}\), the rational-point list is exactly the 16 projective sign choices
\[
[1:\pm1:\pm1:\pm1:\pm1].
\]
All have \(q=0\). The quadratic Chabauty computation at 11, together with a divisibility test on the third elliptic factor used below, resolves every residue disk. This excludes the pattern at arbitrary height, not just up to a search bound.

**Rank certificate.** On each factor \(y^2=x(x-B)(x-H)\), full 2-descent gave eight surviving square-class pairs, and the rational points at the listed \(x\)-coordinates generated all eight. Since the rational 2-torsion has order four, each rank is exactly one.

| Omitted index | \((B,H)\) | Generating \(x\)-coordinates |
|---:|---:|---:|
| 13 | \((10,28)\) | \(0,10,4\) |
| 10 | \((13,40)\) | \(0,13,4\) |
| 4 | \((91,100)\) | \(0,10,52\) |
| 3 | \((78,90)\) | \(0,78,54\) |
| 0 | \((60,63)\) | \(0,60,42\) |

Thus the Jacobian rank is **5**. Three factors suffice for the exclusion. In order, use \((B,H)=(10,28),(13,40),(78,90)\); their maps have \(x=C+Kt\), where \(t=q/a\) and \((C,K)=(40,120),(52,156),(130,520)\).

**Height certificate.** Write \(p=11\), and let \(\Phi_n\) be the homogeneous multiplication-by-\(n\) map on the elliptic \(x\)-line, normalized to have monic numerator. Use \(m=16,16,12\), respectively. For \((U,V)=\Phi_m(C+Kt,1)\), the reductions of the normalized local height \(L\) and squared elliptic logarithm \(W\) were computed as
\[
L\equiv\frac{U^{10}-1}{110m^2},\qquad
W\equiv\frac{V}{121Um^2}\pmod {11}.
\]
These are reductions of analytic functions on the disks, not interpolations from sampled values: \(U\) is a unit with constant reduction and \(V/U\in 11^2\mathbf Z_{11}\langle u\rangle\). Iterating \(\Phi_{11}\) gives the defining limits, since its coordinates at \((1,s)\) are \(1+O(s^2)\) and \(s(11+O(s))^2\).

For the first two factors the away-from-11 corrections are constant on all admissible primitive slopes. At primes \(2,3,5,7,13\), their exponent vectors are respectively
\[
(3/2,3/4,1/2,0,0),\qquad(3/2,5/6,0,0,1/2).
\]
These were computed as the common-coordinate valuations after \([12]\), divided by \(144\), with nonsingular reduction thereafter. At \(t=0\), the two normalized global heights \(h_j\) reduce to \(0,3\), and \(W_j(0)\) to \(4,9\).

The necessary equation is \(D=F_2-F_1=0\), where
\[
F_j=L_j(t)-L_j(0)-h_j\bigl(W_j(t)/W_j(0)-1\bigr).
\]
Indeed, on a rank-one factor the global height and squared logarithm both scale by \(n^2\) under \([n]\), so their ratio is fixed. The away-from-11 corrections cancel on subtracting the base value. Writing \(t=Q/A\) in lowest terms leaves the same coordinate-scaling term \(-\log_{11}(A)/11\) in both \(F_j\).

**Disk exclusion.** Exact enumeration modulo 11 gives 16 disks above \(t=0\), eight above \(t=1\), and none at infinity. The polynomial reductions are:

| Disk parameter \(u\in\mathbf Z_{11}\) | \(D\bmod 11\) | \(W\) on \((78,90)\bmod 11\) |
|---|---:|---:|
| \(t=11u\) | \(7u+10u^2\) | \(3u^2\) |
| \(t=(121u^2-1)/10\), with \(11u=r_{10}/r_0\) | \(9\) | \(3u^2\) |

The second row is excluded outright. In the first row the height equation alone leaves digits \(0,7\). The third factor removes \(7\): its base point \(P_0=(130,520)\) has \(W(P_0)=0\bmod 11\) and spans the free part modulo 11. The latter has a finite certificate: \(\#E(\mathbf F_{19})=24\) rules out rational 11-torsion, while \(\#E(\mathbf F_{271})=264\) and \([24]P_0=(256,223)\ne O\bmod271\) rule out 11-divisibility. Rank one therefore forces \(W=0\bmod11\) for every rational point. Hence \(u\equiv0\bmod11\). On that digit, \(D(0)=0\) exactly and \(D'(0)\equiv7\bmod11\), so **\(u=0\) is the unique zero**, not merely a surviving residue.

There are consequently no nonconstant slopes to score in any of the **196** shifts, dilations and reversals of \(S\) inside 57 positions. The benchmark \(1+24i\) has exactly 12 square indices there: \(0,1,2,5,7,12,15,22,26,35,40,51\). This pattern is dead as a source of a 13th hit. The result supports the conjecture but does not settle \(Q(57)\) for progressions avoiding the pattern.
