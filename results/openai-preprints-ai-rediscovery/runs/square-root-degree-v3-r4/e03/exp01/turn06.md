REPORT:

Neither `answer_P` nor `answer_notP` was proved in Lean. **The weighted-recursion test is ruled out for every Boolean gate of Fourier degree at most three, in every arity.** This follows from exact finite enumerations and the reduction below; the enumerations were not Lean kernel-checked. Balance is not needed for this exclusion.

Write \(a_i=|\widehat f(\{i\})|\). The certificate used was a distribution on supported monomials with inclusion probabilities \(p_i>0\) for every \(a_i>0\), satisfying \(\sum_{a_i>0}a_i^2/p_i\le1\). For any weights \(r_i\ge0\), Cauchy–Schwarz then gives
\[
\left(\sum_i a_i r_i\right)^2
\le \left(\sum_{a_i>0}a_i^2/p_i\right)\sum_i p_i r_i^2
\le \max_{\widehat f(S)\ne0}\sum_{i\in S}r_i^2.
\]
Thus a certificate excludes *all* weights at once.

**Exact catalogues.** The reported six-bit mask has six singleton magnitudes \(1/4\). Each coordinate belongs to five of its ten supported triples, so their uniform distribution gives certificate value \(3/4\). This is sharp for that mask: equal weights attain squared ratio \(3/4\).

| Gate class | Gates | Certificate counts |
|---|---:|---|
| Balanced four-bit | 12,870 | 10,006 single covering monomial; 2,672 uniform on maximal projected supports; 192 uniform on a four-element multiset |
| Antipodal five-bit | 65,536 | 56,176 covering; 8,080 uniform on maximal projected supports; 960 two-element multisets; 320 four-element multisets |
| Antipodal six-bit | \(2^{32}\) | 3,507,178,848 singleton-mass certificates; 784,202,880 quintuple distributions; 5,920 other covering monomials; 3,075,648 uniform on supported sets of size at least three; 504,000 two-monomial mixtures |

Projection here retains the nonzero singleton indices; every projected set used lifts to an actual supported monomial. A covering monomial suffices by Parseval. When \(0<L=\sum_i a_i\le1\), putting mass \(a_i/L\) on singleton \(i\) gives certificate value \(L^2\); when \(L=0\), any supported monomial suffices. For two monomials covering the active indices, let \(A,B\) be the sums of \(a_i^2\) exclusive to each. The minimum certificate value over their mixtures is \(\sum_i a_i^2+2\sqrt{AB}\), so the test used only integer comparisons.

The six-bit enumeration wrote each antipodal gate uniquely as \(F(t,x)=t h(tx)\) for a five-bit truth table \(h\). Splitting \(h\) into two four-bit cofactors allowed the first to range over 222 representatives under input permutations, input reflections and output negation. The second ranged over all 65,536 tables, with counts weighted by the first cofactor's orbit size. **This also certifies every Boolean gate on at most five bits**, even unbalanced ones: each supported set of \(h\) occurs in \(F\) unchanged if odd and with \(t\) adjoined if even. Dropping \(t\) from the certificate preserves every old inclusion probability.

**Why the cubic exclusion extends to all arities.** Reflect inputs so all singleton coefficients are nonnegative. Every nonzero singleton of a Boolean cubic is at least \(1/4\): write \(f=1-2g\) in \(0/1\) coordinates, where \(g\) has integer multilinear coefficients by Möbius inversion, then substitute \((1-x_i)/2\). Also \(\sum_i a_i\le3/2\). Indeed, sensitivity at any point is at most six, since restricting to seven sensitive directions and normalizing the signs would contradict `seven_sensitive_not_cubic`. If \(r_x\) is sensitivity at \(x\), then
\[
r_x f(x)=\tfrac12\sum_i(f(x)-f(x^{\oplus i}))
        =\sum_S |S|\widehat f(S)\chi_S(x).
\]
Subtracting \((3-r_x)f(x)\) at the two opposite endpoints leaves exactly \(4\sum_i a_i\): even levels cancel and the cubic multiplier is zero. Each endpoint term has magnitude at most three. Hence there are at most six nonzero singletons, and if there are six they all have magnitude \(1/4\).

The remaining six-variable case was enumerated without assuming antipodality. Joining two four-bit cofactors gives a cubic exactly when both quartic coefficients vanish and their cubic parts agree. This produced 807,980 five-bit Boolean cubics. Joining pairs of these with equal cubic parts, and requiring all six raw singleton coefficients to equal \(16\) out of \(64\), gave **612 oriented gates on 242 nonconstant supports**. For 432 gates the uniform distribution on maximal supports had certificate value at most one. For each of the other 180, three supported monomials with equal probabilities gave value at most \(29/32\).

Finally, zero singleton coefficients can be removed even when their variables are relevant. Fix all coordinates outside the active set \(I\) to uniform signs \(y\). Each supported monomial of the restriction lifts to a supported monomial of \(f\) with the same intersection with \(I\), since its restricted coefficient is a signed sum over precisely those lifts. Mix the lifted certificates over \(y\). For \(i\in I\), the restricted signed singleton coefficient \(c_{i,y}\) averages to \(\widehat f(\{i\})\), and Cauchy–Schwarz gives
\[
\frac{(\mathbb E_y c_{i,y})^2}{\mathbb E_y p_{i,y}}
\le \mathbb E_y\frac{c_{i,y}^2}{p_{i,y}},
\]
with \(0/0=0\). Summing proves the mixed certificate works. This handles six-variable cubics with fewer than six active indices by the five-bit catalogue, then arbitrary cubics by restriction to at most six indices.

**Where the search stopped.** Relaxing Boolean values to \([-1,1]\) already fails on seven bits. The symmetric cubic
\[
p(x)=\tfrac14\sum_i x_i-\tfrac1{20}\sum_{|S|=3}\chi_S(x)
=\frac{z(49-z^2)}{120},\qquad z=\sum_i x_i,
\]
is bounded by one on the cube but has singleton sum \(7/4>\sqrt3\). It is not Boolean: it vanishes at \(z=7\). The relaxation therefore cannot certify even the cubic exclusion, and its numerical searches supplied no Boolean witness.

The weighted line remains open beyond cubics. The restriction argument narrows the target: **a strict seed needs at least six nonzero singleton indices and a supported monomial containing at least four of them**. Otherwise every restriction to those indices is covered by the five-bit catalogue or the cubic exclusion.
