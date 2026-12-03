REPORT:

**Neither mate can be a counterexample, for any admissible \(k,a,t\).** With \(c=6at/k\), both satisfy the exact gap bound
\[
\frac{61}{192}c<R-\lambda_2-1\le c.
\]

To bound \(D=k-R\), write \(h=k-1\), let \(b_v=d_v-h\) be the cross-degree, and put \(z_v=h^{-1/2}-d_v^{-1/2}\ge0\). The edge formula gives
\[
2D=\sum_{uv\in E}(z_u-z_v)^2
\le\sum_v d_vz_v^2
=\sum_v\bigl(\sqrt{1+b_v/h}-1\bigr)^2
\le\frac{\sum_v b_v^2}{4h^2}.
\]
The two left cross-degree patterns have the **same sum of squares**: \(t(3a)^2+3ta^2=3t(2a)^2=12ta^2\). The right contributes \(3a(2t)^2=12at^2\). Thus, for either mate,
\[
\frac Dc\le\frac{k(a+t)}{4h^2}\le\frac{35}{192},
\]
using \(a+t\le h/3+h/4\) and \(k/h\le5/4\).

For the common spectral deficit \(S=k-1-\lambda_2\), substituting \(s=c/2\) into the supplied quartic gives
\[
\frac{F(c/2)}{9a^2t^2}
=\left(1-\frac{3at}{k^2}\right)^2
-4\left(1-\frac ak\right)\left(1-\frac tk\right)<1-2=-1.
\]
Since \(F\) increases to its zero \(S\) on \([0,c]\), this certifies \(c/2<S\le c\). Subtracting \(D\) proves the stated gap.

The margin therefore has order \(at/k\): fixed \(a,t\) approach equality from above, while growing both proportionally to \(k\) makes the margin grow linearly. This rules out the entire switching family, not the conjecture for other graphs.
