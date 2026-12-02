I don’t know a counterexample from the pre-paper literature. One proposed family can be ruled out exactly: **on the diagonal, the coefficient two degrees below the top is nonnegative for every \(t\ge2\)**. This supports the conjecture on that ray but does not settle it.

1. **Middle degrees: Schensted’s correspondence and Young’s branching rule.** Schensted (1961) gives \(P_{s,k}=\sum_{\lambda\vdash s,\ \lambda_1=k}(f^\lambda)^2\). Corner removal computes the dimensions; the Frame–Robinson–Thrall hook-length formula (1954) gives an independent way to certify a candidate. For a compact certificate, only the rows of widths contributing to the target degree need to be recomputed, but the convolution must include **every** split. Two useful exact row checks are \(\sum_kP_{s,k}=s!\) and \(P_{s,1}+P_{s,2}=\frac1{s+1}\binom{2s}{s}\).

2. **Fixed distance from the top: keep the tail partition fixed.** For a valid shape \((s-j,\mu)\), with \(\mu\vdash j\) and \(\ell=\ell(\mu)\), the hook formula simplifies to
   \[
   f^{(s-j,\mu)}
   =\frac{f^\mu}{j!}\,s^{\underline{j-\ell}}
     \prod_{i=1}^{\ell}(s-j+i-\mu_i),
   \]
   where the underline denotes a falling factorial. This gives the stable polynomial directly, without interpolation. For example, the tails of sizes \(0,1,2\) give \(b_0(s)=1\), \(b_1(s)=(s-1)^2\), and \(b_2(s)=1+12\binom{s}{4}\) for \(s\ge3\). Consequently, for \(t\ge4\),
   \[
   \begin{aligned}
   [x^{2t-2}](P_{t-1}P_{t+1}-P_t^2)
   &=b_2(t-1)+b_2(t+1)-2b_2(t)\\
   &\quad+b_1(t-1)b_1(t+1)-b_1(t)^2\\
   &=4t^2-14t+11>0.
   \end{aligned}
   \]
   The differences at \(t=2,3\) are \(0,4\), respectively. For larger defects, a classical shortcut before Sturm root isolation is to expand the difference in \(\binom{t-(2r+1)}{i}\). If all forward-difference coefficients are nonnegative, the entire stable integer ray is certified; a negative basis coefficient alone is inconclusive.

3. **Off-diagonal shoulder: Gessel’s determinant for exact counts, Baik–Deift–Johansson only for locating the search.** Gessel’s 1990 bounded-subsequence determinant gives \(F_k(y^2)=\det[I_{i-j}(2y)]_{i,j=1}^{k}\). It can check the Toda implementation directly: for a candidate, extract \(u_k(s)=(s!)^2[y^{2s}]F_k(y^2)\), then difference adjacent widths **before** convolving. The Baik–Deift–Johansson theorem (1999) motivates centering near \(2\sqrt{s}\), with fluctuations of order \(s^{1/6}\), but it does not determine the sign of a difference of exact point counts at neighboring sizes. I would use it to choose degrees, not to discard them.
