I know of no pre-paper counterexample. The classical results below give two useful exclusions: **for each fixed \(k\), the diagonal coefficient at degree \(2k\) is eventually strictly positive**, and **degree \(3\) cannot give a strong-only failure**. Neither conclusion settles the proposed finite scans; I have not run them.

1. **Even diagonal degrees: Gessel’s determinant and Rains’s unitary moments.** Gessel’s *Symmetric functions and P-recursiveness* gives an independent exact check on the Toda computation:
   \[
   u_j(s)=(s!)^2[t^{2s}]\det[I_{p-q}(2t)]_{p,q=1}^{j}.
   \]
   Rains’s *Increasing subsequences and the classical groups* gives another description: \(u_j(s)=\int x^s\,d\mu_j(x)\), where \(x=|\operatorname{tr}U|^2\) for Haar \(U\in U(j)\). The distinction is important: this is a **positive** measure for the cumulative count \(u_j\), not necessarily for the exact-width count \(P_{s,j}=u_j(s)-u_{j-1}(s)\).

   Here is the fixed-\(k\) deduction. At degree \(2k\), the full diagonal difference equals
   \[
   \frac12\iint(xy)^{n-1}(x-y)^2\,d\mu_k(x)d\mu_k(y)
   +O_k\!\left((k^2-1)^{2n}\right).
   \]
   The integral is exactly \(u_k(n-1)u_k(n+1)-u_k(n)^2\). The error bound follows from \(u_i(s)\le i^{2s}\): every unbalanced split \(i+j=2k\) has \(ij\le k^2-1\), and replacing the balanced exact counts by cumulative counts introduces widths with product at most \(k(k-1)\). For \(k\ge2\), two separated intervals strictly inside \((k^2-1,k^2)\) can both have positive \(\mu_k\)-mass: varying one eigenangle near the identity gives trace values throughout an interval below \(k^2\). Restricting the integral to those intervals shows it eventually dominates the error. This gives no numerical cutoff, but it rules out a diagonal counterexample at arbitrarily large \(n\) with \(k\) held fixed.

2. **Odd totals: the Catalan family gives an exact check, and Regev’s strip asymptotics identify a search limit.** By Schensted’s correspondence and the two-row hook-length formula, \(P_{s,1}=1\) and \(P_{s,2}=C_s-1\), where \(C_s\) is Catalan. Thus for every \(2\le m\le n\), the *entire* degree-\(3\) certificate is
   \[
   (C_{n+1}-C_n)-(C_m-C_{m-1})\ge0,
   \]
   since Catalan first differences are nondecreasing. For higher fixed \(d\), Regev’s fixed-strip asymptotic \(u_j(n)\sim c_jj^{2n}n^{-(j^2-1)/2}\) shows that, with \(m\ge2\) also fixed, the degree-\(d\) difference is eventually positive for \(d\ge3\). On the larger permutation, width \(d-1\) dominates exponentially; its partner has width \(1\) in both products. This does **not** exclude the proposed bulk regime where \(m\) grows with \(n\).

3. **Fixed deficits: the Frame–Robinson–Thrall hook-length formula reduces the certificate grid.** For an admissible tail \(\mu\vdash a\) of length \(\ell\), the formula rearranges to
   \[
   f^{(s-a,\mu)}
   =\frac{f^\mu}{a!}\,(s)_{\underline{a-\ell}}
     \prod_{i=1}^{\ell}(s-a-\mu_i+i).
   \]
   Apply the admissibility test \(s-a\ge\mu_1\) **before squaring**: an inadmissible tail need not give zero under polynomial continuation. In the stable range, summing squares gives \(H_a(s)\) with leading term \(s^{2a}/a!\), since \(\sum_{\mu\vdash a}(f^\mu)^2=a!\). There is also an exact saving: the shift difference \(D=C(m-1,n+1)-C(m,n)\) has degree at most \(2r-1\), and symmetry makes it vanish identically at \(m=n+1\). Hence its stable polynomial is divisible by \(n-m+1=g+1\). That factor is positive on the search domain, so one can test the Newton binomial coefficients of **\(D/(g+1)\), of degree at most \(2r-2\)**, leaving the threshold cases to the admissible-tail sum. A negative Newton coefficient still requires evaluation at an explicit integer pair before it counts as a counterexample.
