REPORT:

The guard eliminates the \(6D\) alias without increasing the repair norm. The defect at \(D-1\) is exactly \(\Delta/2\), where \(\Delta\) is the magnitude of the repaired defect. Following that defect gives a summable nested trajectory, but it leaves another moment equal to \(-\Delta/3\). More strongly, repairing **all** the defects by successive fresh-scale repairs of this form requires a divergent squared-norm budget. Neither `answer_P` nor `answer_notP` is proved.

**Guard and benchmark.** Write \(B_n(a)=\prod_{i<n}w(a+i)\), \(b_n=B_n(0)\), and use the signed normalized reflection moment
\[
M_n(x)=\int x(a)x(-1-a-n)\,\frac{B_n(a)}{b_n}\,da
\]
for real cylinder vectors and Haar probability measure. Take \(d=3^m\ge3\), \(D=9d\), \(N=d+1\), \(t=D-1-N\), and \(x=\sqrt d\,1_{a\equiv d-1\bmod d}\). Put \(z=2^{-d}\) and \(\Delta=2z/3\).

The guard is \(v(27u+13)=\sqrt{27/2}\,h(u)\), zero elsewhere, with \(h=(1,-2,1)\) indexed modulo three. Reflection sends \(27u+13\) to \(27(-1-u)+13\), so \(v(-1-a)=v(a)\). Its mean is zero, and its squared norm is \((27/2)(1/27)(1+4+1)/3=1\). For a tail displacement \(0\le k\le13\), a path with either endpoint at residue 13 does not cross a multiple of 27. Its weight is consequently independent of the digit carrying \(h\). Averaging that digit kills both mixed pairings, in particular through all seven requested shifts. For \(1\le k\le13\) the two guard supports are also disjoint.

Let \(I_rv(Dq+r)=\sqrt D\,v(q)\), zero off head \(r\), and set
\[
x'=x+\sqrt{\Delta/2}\,(I_0v+I_tv).
\]
The two added components are orthogonal, so \(\|x'-x\|^2=\Delta\). For every \(0\le n\le7D\),
\[
M_n(x')=M_n(x)+\Delta\,1_{n=N}+\tfrac{\Delta}{2}\,1_{n=D-1}.
\]
Indeed, all mixed terms vanish by the digit average. Two tagged endpoints require zero tail displacement in this range. Their heads must then sum to \(D-1-n\): the pairs \((0,t),(t,0)\) contribute at \(N\), and \((0,0)\) at \(D-1\). The pair \((t,t)\) is impossible since \(2t>D-1\). At \(N\) the two normalized path weights are both one: one is the prefix, and the other is its reflection with sign \((-1)^N=1\).

The old moments vanish unless \(n\equiv1\bmod d\), and \(M_N(x)=-\Delta\). Hence
\[
\boxed{M_N(x')=M_{6D}(x')=0,\qquad M_{D-1}(x')=\Delta/2.}
\]
Here normalization is by \(b_n\); normalizing \(x'\) to unit norm as well divides these moments by \(1+\Delta\). The restriction \(d\ge3\) matters: at \(d=1\) the old vector is constant and already has \(M_{6D}=1/3\).

**Shell bound and its limit.** Let \(w_z\) denote the tail weight with first weight \(z\), and let \(R_z(k)\) be its mean length-\(k\) path product divided by its prefix product. A path from head \(d-1\) of length \(jd+1\) takes \(j+1\) tail steps, whereas the prefix takes \(j\) and ends with the first weight \(1/2\). Cancelling the common interior products gives
\[
M_{jd+1}(x)=2w_z(j)R_z(j+1).
\]
For reproducibility, \(R_z(0)=1\), odd moments vanish by reflection, and splitting the start by its low trit gives
\[
R_z(3j)=R_{z^3}(j),\quad
R_z(3j+1)=\frac{w_{z^3}(j)}{3z}R_{z^3}(j+1),\quad
R_z(3j+2)=\tfrac13R_{z^3}(j).
\]
In the middle case the two noncrossing extra steps have opposite weights and cancel; in the last case the two crossing contributions cancel. In particular \(R_z(2)=1/3\), giving the claimed old defect at \(N\).

Set \(a_j=3|w_z(j)R_z(j+1)|/z\). The following are strict rational upper bounds from that recurrence. Each nonzero \(a_j\) is a positive coefficient times a nonnegative power of \(z\), so evaluation at \(z=1/8\) bounds every \(d\ge3\).

| Last \(j\) | \(\frac12+\sum_{j=2}^{J}a_j\) | \(\frac14+\sum_{j=2}^{J}a_j^2\) |
|---:|---:|---:|
| \(J=62\) | \(16/9\) | \(5/8\) |
| \(J=243\) | \(271/100\) | \(31/40\) |

Thus the **entire** repaired shell \(0\le n\le7D\) has \(\ell^1\) norm \(<16\Delta/9\) and squared \(\ell^2\) norm \(<5\Delta^2/8\).

The bound extends to \(0\le n<27D+d\), with \(\ell^1<11\Delta/4\) and \(\ell^2<9\Delta/10\). For \(n<27D\), paths not crossing a \(27D\) boundary still have zero mixed average and only the stated two tag contributions. On crossing paths, the normalized product has modulus at most \(2^{-18D}\): compared with the prefix there is one extra multiple of \(27D\), and no deficit in the count of multiples of any power of three. By Cauchy–Schwarz the total additional \(\ell^1\) error is at most \(27D\,2^{-18D}(2\sqrt\Delta+\Delta)\), less than \(122\,2^{-16D}\Delta\). For \(n=27D+s\), \(0\le s<d\), mixed heads require \(s=0\) or \(2\); both give odd \(n\), hence zero by reflection. No two tagged heads match there. The second row of the table then gives the bounds.

The endpoint cannot be included in a scale-uniform \(O(\Delta)\) estimate:
\[
M_{27D+d}(x')=+\sqrt{\Delta/243}.
\]
There is just one mixed pair up to reflection, starting at tagged head zero, and no old-old or tag-tag term. Starting at \(D(27u+13)\), the full \(27D\) steps contribute the normalized exceptional weight \(w_{2^{-27D}}(u)/2^{-27D}\); the last \(d\) steps have the prefix product. The exceptional weight has conditional means \((1,-1,0)\) on the three digits, whose pairing with \(h\) is \(1\). Including both orientations gives \(2\sqrt{\Delta/2}\sqrt{d/D}\sqrt{27/2}/27=\sqrt{\Delta/243}\). The guard therefore **delays**, rather than removes, the square-root alias.

**Nested trajectory and obstruction.** For any real old \(D\)-head cylinder, target an even \(0<N<(D-1)/2\) with moment \(A\ne0\). Use the same two tags with amplitude \(\sqrt{|A|/2}\) and relative sign \(-\operatorname{sgn}(A)\). The head-pair calculation above changes moments below \(D\) only by \(-A\) at \(N\) and \(+|A|/2\) at \(D-1\). The old moment at \(D-1\) is \(x(0)^2/D\): only head zero avoids a carry, and the one-carry paths have mean zero.

Starting from the benchmark, take successive scales \(D_{i+1}=81D_i\) and always target the preceding \(D_i-1\). Every repair preserves the zero value at head zero because \(v(0)=0\). The successive defect magnitudes are therefore exactly \(\Delta/2^i\). The squared repair norms sum to \(2\Delta\), and even the norms sum to \(\sqrt\Delta/(1-2^{-1/2})\).

What fails on this ray is explicit. At \(qD+N\) for \(q=2,6,8\), the repaired moments are respectively \(A/3,A/3,A/9\). The tag terms vanish because the tail displacement is \(q\) or \(q+1\). For the old-old terms, noncarrying heads at \(N\) acquire the factor \(R_{2^{-D}}(q)\); carrying heads have mean zero since \(q+1\) is odd. The recurrence gives the three factors above. In particular the first \(2D+N\) defect stays at \(-\Delta/3\) throughout the ray.

Nor can a different target order repair everything with bounded budget under this fresh-scale rule. Each repair creates or leaves four nonzero child moments, at \(D-1,2D+N,6D+N,8D+N\), of total magnitude at least \(23|A|/18\). With scales growing by at least 81, child index sets from different repairs are disjoint. Each child is below every later scale minus one, so it remains unchanged until targeted individually. Repairing every generation would thus cost at least \(\Delta(23/18)^g\) in squared repair norm at generation \(g\). Fresh increments are mutually orthogonal: each has conditional mean zero on its head, and all previous increments are cylinders on that head. Consequently a bounded trajectory cannot repair all children. This rules out this particular repair scheme, not other constructions for \(W\).

No clean Lean theorem for either direction resulted. The submitted auxiliary budget lemma received no declaration-local error, but its compilation unit failed in the supplied `strip_polynomial_factors` proof (`h` versus the expected `ind`), so I do not count it as a clean build.
