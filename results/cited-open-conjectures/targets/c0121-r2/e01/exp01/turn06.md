REPORT:

**The proposed \(A_6\) family yields no counterexample, for any nonnegative powers \(r,s,t\).** In the specified non-fan seed, every coordinate slice is log-concave and has interval support, hence is unimodal. In the comparison seed \((p_{18},p_{38},p_{58},p_{35},p_{13},p_{68})\), the same \(M\) is a single monomial. This rules out the hypothesis, not counterexamples elsewhere in type \(A_n\).

**Exact search.** Direct multiplication of the Ptolemy numerators covered all 455 triples with \(r+s+t\le12\): 16,389,620 nonzero coordinate slices, no internal gaps, and no violation among 7,433,426 consecutive positive triples. A separate search tested 412,112 triples at sampled powers reaching \(r+s+t=1536\). The closest observed ratio was
\[
\frac{a_q^2}{a_{q-1}a_{q+1}}=\frac{586756}{585225}
=\left(\frac{766}{765}\right)^2>1.
\]
It occurred in direction \(d\), at \((r,s,t)=(512,512,508)\) and middle **Laurent** exponent \((3,-513,-508,-260,510,-1530)\). This near miss is the central triple of binomial row 1530, up to a common factor.

**Why larger powers cannot overturn the result.** With the question’s numerator coordinates and \(h,L,m,N\), put
\[
X=A+B,\quad Y=h-1-C,\quad i=C+Y-L,\quad v=L-A,\quad
u=F-C-B+1,\quad J=s+1-v,
\]
and write \(X_k=\binom{X-k}{A}\) and \(H=\binom r u\binom{N-F}{D-N+h-2}\). Pascal’s identity regroups the four shifts, for \(C,Y\ge0\) and \(C+Y\ge1\), as
\[
S=H\sum_{k=0}^1
 \binom{t+k}{i}\binom{C+Y-1}{C-1+k}\binom{s+1-k}{v}X_k .
\]
The common factor \(H\) is log-concave in every coordinate: in each binomial, at least one of the top index, bottom index, or their difference stays fixed.

- **Directions \(a,b\).** For \(C,L\ge1\), the first two binomials in the sum equal
  \[
  (t+k)!\,W_{L-1}(i)V(t+k-i)V(C-1+k)V(Y-k),
  \]
  using the paper’s zero-extended factorial weights. In direction \(a\), the last two equal \((s+1-k)!\,W_{r-u}(J-k)V(v)V(A)V(B-k)\), since \(X=J+r-u\); the degree \(r-u\) is fixed and nonnegative whenever \(H\ne0\). In direction \(b\), they equal \(\binom{s+1-k}{v}V(A)W_A(B-k)\), with \(v,A\) fixed. Thus every varying factorial weight has fixed degree and an affine argument with \(k\)-slope \(0,\pm1\). The factors depending only on \(k\), restricted to \(\{0,1\}\), are log-concave. Lemma 3.5 applies to the binary sum.
- **Directions \(c,e,f\).** The same sum, before multiplication by \(H\), factors as
  \[
  \binom{t+1}{i}\binom{s+1}{v}\frac{(C+Y-1)!}{C!\,Y!}
  \left(X_0C\frac{t+1-i}{t+1}+X_1Y\frac{J}{s+1}\right).
  \]
  The parenthesis is affine in each of these three directions and nonnegative on the binomial support, so it is log-concave there. In direction \(c\) the factorial ratio is \(W_{Y-1}(C)/Y!\) for \(Y\ge1\); in direction \(e\) it is \(W_{C-1}(Y)/C!\) for \(C\ge1\); in direction \(f\) it is constant. In **direction \(d\)** only \(H\) varies.

The boundary cases require no extrapolation of factorials. At \(C=0\) the four shifts give \(S=H\binom{t+1}{i}\binom{s}{v}X_1\); at \(Y=0\) they give \(S=H\binom ti\binom{s+1}{v}X_0\). These single products cover the exceptional slices above, including the intersection. For the \(a,b\) argument, \(L<0\) gives empty support; \(L=0\) forces \(A=v=0\) on support, leaving at most one \(a\)-entry and, for \(C\ge1\), the log-concave \(b\)-slice \(H\binom tC\binom{t+1-C}{i-C}\).

Finally, **internal zeros were not discarded**. Positivity of each shifted \(G\) is given by coordinate nonnegativity and the two slack inequalities for each binomial. In every direction their slopes are \(0,\pm1\); for each inequality, its constant term varies by at most one across the four shifts. Thus each nonempty shifted support is an integer interval, and its left endpoint differs by at most one from that of any other nonempty shift. Their union has no gap. Subtracting the Laurent denominator vector only translates these intervals, so the conclusion applies to the slices in Definition 3.6.
