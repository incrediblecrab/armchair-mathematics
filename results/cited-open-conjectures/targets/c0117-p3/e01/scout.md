I don’t have a counterexample. The classical hook-length formula does rule out **the entire \(r=2\) family**, with no cutoff on \(n\). It also shows that for every fixed \(m\ge2\) and \(r\ge1\), the coefficient at degree \(m+n-r\) is eventually positive. Neither result settles the conjecture.

1. **Unequal indices near the mode — Robinson–Schensted and Young’s branching rule.** The exact row is \(P_{s,k}=\sum_{\lambda\vdash s,\ \lambda_1=k}(f^\lambda)^2\), with \(f^\lambda\) computed by removing corners. An independent check that is sensitive to *degree*, not just row totals, is \(P_{s,1}+P_{s,2}=\frac1{s+1}\binom{2s}{s}\) for \(s\ge1\): the left side counts permutations avoiding \(123\). The Baik–Deift–Johansson limit law motivates looking near \(2\sqrt s\), but it does not determine the sign of a difference of adjacent finite-size convolution coefficients.

2. **Balanced splits — Gessel’s determinant and Rains’s unitary integral.** Write \(U_h(s)=\sum_{j\le h}P_{s,j}\). Gessel’s 1990 determinant computes these cumulative counts exactly. Rains’s classical-group formulation gives a useful distinction: \(U_h(s)=\int_{U(h)}|\operatorname{tr}V|^{2s}\,dV\), with normalized Haar measure. Thus \(U_h(s)^2\le U_h(s-1)U_h(s+1)\) by Cauchy–Schwarz. This is an exact check on the determinant output, **not** a sign test for the balanced contribution: \(P_{s,h}=U_h(s)-U_{h-1}(s)\) is a difference of moment sequences. The full degree-\(2k\) convolution is still needed.

3. **Fixed distance from the top — the Frame–Robinson–Thrall hook-length formula.** For \(\mu\vdash a\), \(\ell=\ell(\mu)\), and \(t\ge2a\), the formula rearranges to
   \[
   f^{(t-a,\mu)}
   =\frac{f^\mu}{a!}\,t^{\underline{a-\ell}}
     \prod_{i=1}^{\ell}(t-a-\mu_i+i).
   \]
   Consequently \(E_a(t)\) has leading term \(t^{2a}/a!\), since \(\sum_{\mu\vdash a}(f^\mu)^2=a!\). In the proposed \(D(n)\), the \(a=0\) summand is \(E_r(n+1)-E_r(n)\); every other summand has degree at most \(2r-2\). Hence the stable polynomial has **exact degree \(2r-1\) and leading coefficient \(2r/r!\)**. Only \(2r\) interpolation values are needed, and any negative interval on the stable ray must be bounded.

For the exact \(r=2\) check, the only lower shapes are \((2)\) and \((1,1)\). Squaring their hook dimensions gives
\[
E_2(t)=\frac{t^2(t-3)^2+(t-1)^2(t-2)^2}{4}\quad(t\ge3),
\qquad E_2(1)=E_2(2)=0.
\]
Substituting this and \(E_1(t)=(t-1)^2\) into the three convolution terms, and writing \(u=m-2,\ v=n-1\), gives
\[
D(n)=(v-u)(2v^2+2u^2-v-u-2)
       +\mathbf1_{n=2}-\mathbf1_{m=3}.
\]
It is zero at \(m=n=2\). For \(n\ge3\), \(v-u\ge1\) and the second factor is at least \(4\), so \(D(n)>0\). Thus **\(r=3\) is the first unresolved distance in the proposed top-edge search**.
