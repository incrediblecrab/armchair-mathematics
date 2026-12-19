REPORT:
**No counterexample was found.** For every connected core with at most 16 cells, attaching the proposed row gives a nonnegative linear coefficient for **every** integer \(L\ge1\). The search also found cores for which this coefficient tends to zero as an arbitrarily high inverse power of \(L\), without ever becoming negative. The long-row hypothesis looks unpromising; this does not settle the conjecture for arbitrary cores.

**Exact search.** Write \(P_L(t)=|\mathrm{ShPP}_{(b+L,C)/(b,\nu)}(t-1)|\) and \(n=|C/\nu|\). A strict ideal-chain DP counted the core fillings by \((k,j)\), marking the step at which the top-right cell enters. The following ranges overlap:

| Connected cores tested | Exact result for all \(L\ge1\) |
|---|---|
| All 86,147 normalized cores of sizes 1–14 | \((L)_{n+1}[t]P_L\) had positive constant and nonnegative remaining coefficients in \(L-1\). |
| All cores with at least two surviving diagonal cells at sizes 15 and 16: 28,621 and 66,112, respectively | Every beta-integral weight was nonnegative, with at least one positive. |
| All 43,212 normalized cores with \(b\le10\), at least three minima, three maxima, and two surviving diagonal cells | Strictly positive linear coefficient throughout. |
| 1,151 sampled cores with \(10\le b\le16\), of sizes 20–56 | Strictly positive throughout; no root isolation was needed. |

Normalization removes empty trailing rows and redundant horizontal translation while preserving the marked poset. With at most one surviving diagonal cell, the attached diagram has weakly decreasing left and right row endpoints, so the ordinary skew-shape theorem covers the remaining cases at sizes 15 and 16.

**Verification of the sign formula.** Put \(r=k-j\). For one surjective core filling of type \((k,j)\), summing over the actual corner value \(x\) gives the forbidden count
\[
F_{k,j}(t)=\sum_{x=0}^{t-1}\binom{x}{j-1}\binom{t-1-x}{r}\binom{t-1-x+L-1}{L}
=\sum_{m=\max(1,r)}^{L+r}\binom mr\binom{L+r-1}{m-1}\binom t{j+m}.
\]
The second expression is Vandermonde convolution. Using \([t]\binom ta=(-1)^{a-1}/a\) gives
\[
-[t]F_{k,j}
=(-1)^{k-1}\binom{k-1}{r}\int_0^1 x^{L+r-1}(1-x)^j\,dx
=\frac{(-1)^{k-1}j(k-1)!}{r!(L+r)_{j+1}}.
\]
The minus sign is necessary: the unrestricted row-times-core product has zero linear term. This identity was also checked by exact finite differences on 196 individual \((L,k,j)\) types, before cancellation, and against independent full-shape interval-chain counts on the seeds.

**An exact family explaining the near-zeros.** For \(b\ge6\), take
\[
C=(b,b-2,b-4,b-5,\ldots,1),\qquad
\nu=(b-2,b-4,b-5,\ldots,2).
\]
The computed beta kernel was \(2x^3(1-x)^{b-2}\) at the displayed checkpoints through \(b=80\). In fact, for every \(b\ge6\) and \(L\ge1\),
\[
\boxed{[t]P_L=\frac{2(b-2)!(L+2)!}{(L+b+1)!}>0.}
\]
For example, \(b=10,L=96\) gives \(2/32269016025675\).

To derive this, put \(m=b-3\) and fix the rightmost entry of core row 2 to be \(t-1-q\). Its two predecessors separate the forbidden filling count into \(\sum_{q=0}^{t-1}U(t,q)V(t,q)\), where
\[
U=\sum_{u=q}^{t-1}\binom{u+L}{L+1},\qquad
V=\sum_{s=q}^{t-1}(t-2s/m)\binom{s+m-1}{m-1}.
\]
Here \(U\) sums the top pair and forbidden row. In \(V\), the vertical chain has length \(m\) and first entry \(t-1-s\); one additional cell is bounded by its penultimate entry. Averaging over the weak chain tails gives \(t-2s/m\) choices for that cell.

Only the terms independent of explicit \(t\) in \(UV\) contribute to the linear coefficient: summing any polynomial in \(q\) from \(0\) to \(t-1\) already supplies a factor of \(t\). Hockey-stick summation gives \(U(0,q)=-\binom{q+L}{L+2}\) and \(V(0,q)=2\binom{q+m-1}{m+1}\) by polynomial continuation. Finally, for \(p,h\ge2\),
\[
[t]\sum_{q=0}^{t-1}\binom{q+p-2}{p}\binom{q+h-2}{h}
=\int_0^1 x^p(1-x)^h\,dx.
\]
Indeed, summing the left side over \(p,h\ge0\) with weights \(u^pv^h\) gives, by geometric summation,
\((1-u)^2(1-v)^2\int_0^1[(1-xu)(1-(1-x)v)]^{-1}dx\); extracting \(u^pv^h\) gives the identity. Taking \(p=b-2,\ h=L+2\) and subtracting the forbidden count proves the boxed formula. Thus the observed decay \(L^{-(b-1)}\) is genuine, not evidence of an eventual sign change.
