REPORT:

**No counterexample occurs in the proposed rank‑6 comparison.** For every \(r,s,t,P,Q,R\ge0\), the expansion of \(p_{14}^r p_{47}^s p_{17}^t p_{13}^P p_{46}^Q p_{07}^R\) in \(T=(03,36,06,02,35,68)\) is log-concave and unimodal in all six coordinate directions. This rules out the proposed chart and family as a source of failure; it does not settle seed independence in other charts.

**Exact computation.** Direct Ptolemy multiplication agreed with the proposed coefficient formula at all 210,795 nonzero coefficients of the 127 products with parameter vectors in \(\{0,1\}^6\cup\{1,2\}^6\). None of the 559,611 nonzero coordinate slices had a gap or a decrease followed by an increase. All 387,885 consecutive positive triples satisfied the **strict** log-concavity inequality.

**Why the result extends to arbitrary powers.** For the kernel \(K\) in the hypothesis, extracting \(Y^j\) and substituting \(Z=z/(1+x)\) gives the row polynomial
\[
\sum_i K(i,j,k)x^i
=(1+x)^{r-j+k}
[z^k u^{r+s-j}](1+z)^t(u+x)^r(u+1+x+z)^s.
\]
Every linear factor on the right is nonzero when \(x,z,u\) all have positive imaginary parts. Coefficient extraction preserves real stability or gives zero: differentiate in the extracted variable and specialize it to zero. Thus the extracted univariate polynomial is real-rooted or zero. If \(r-j+k<0\), the identity gives **exact division** by a power of \(1+x\), which only removes roots at \(-1\). This cancellation case occurred in 1,260 of the 7,146 nonzero rows checked for \(0\le r,s,t\le5\); exact Sturm counts found no nonreal roots.

Consequently every nonzero \(K\)-row has only nonpositive roots, since its coefficients are nonnegative. Its coefficients are therefore log-concave with interval support. In the full \(d\)-slice, indexed by \(i=-\deg_d-P\), this row is multiplied pointwise by
\[
\binom{i+P}{A+r-j+k}
\binom{j+Q}{B+s+i-k}
\binom{k+R}{C+t-i+j}.
\]
The first factor has fixed lower index \(h\); on its positive support its successive ratio is \((i+P+1)/(i+P+1-h)\), nonincreasing in \(i\). The other two are shifted or reversed binomial rows. Their product thus preserves log-concavity and interval support, which together imply unimodality. Rotation handles \(e,f\); fixing the ear exponents makes each \(a,b,c\) slice a scaled binomial row.

**Near equality is genuine, not a reversal.** With the proposed \(r=2m-1,\ t=m,\ s=rt,\ L=m^2,\ Q=R=2L-1\), one may even take \(P=m\) so all six factors occur: the first binomial on the specified slice is \(\binom{i+P}{0}=1\). For \(m=2\), the parameters are \((3,6,2,2,7,7)\). At exponents \((-3,-3,3,q,-8,-8)\), the coefficients for \(q=-5,-4,-3\) are exactly \((225792,529200,225792)\). Their middle-to-neighbor-product ratio is \(5625/1024\); in general it is \((1+1/m)^2(1+1/m^2)^4\), tending to \(1\) strictly from above.
