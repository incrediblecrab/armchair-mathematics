I don’t know a pre-paper counterexample to Conjecture 1.2. From memory, the following classical tools give exact tests for all three hypotheses. I haven’t computed the proposed rows, so I have no negative iterate to report.

1. **Delayed failure, \(n=51,55,60\): Robinson–Schensted and Young’s branching rule.** An independent check on the Frame–Robinson–Thrall hook computation is to start with \(f^\varnothing=1\) and compute \(f^\lambda=\sum_{\square}f^{\lambda-\square}\) over removable corners. Robinson–Schensted then gives \(P_{n,k}=\sum_{\lambda_1=k}(f^\lambda)^2\), with \(\lambda\vdash n\). The proposed stopping test can be sharpened: use \(c=(3+\sqrt5)/2\) instead of \(3\). Indeed, if \(a_k^2\ge c\,a_{k-1}a_{k+1}\) throughout a nonnegative row, then \(b=L(a)\) satisfies \((1-1/c)a_k^2\le b_k\le a_k^2\). Hence \(b_k^2\ge(c-1)^2b_{k-1}b_{k+1}=c\,b_{k-1}b_{k+1}\). This certifies every later depth without computing it.

2. **Peak shoulders: Gessel’s determinant (1990) and Baik–Deift–Johansson (1999).** Gessel’s Bessel determinant gives an independent check on the Toda computation: \(F_b(t)=\det[I_{i-j}(2\sqrt t)]_{i,j=1}^b\) counts LIS length **at most** \(b\), so the exact-length count requires the adjacent difference \(F_b-F_{b-1}\). A useful arithmetic simplification is that in the basis \(t^q/(q!)^2\), the operator \(F\mapsto(tF')'\) just shifts the coefficient list \(u_q\mapsto u_{q+1}\), and multiplication uses the integer weights \(\binom{q}{i}^2\). Baik–Deift–Johansson motivates the \(n^{1/6}\) search width, but its distributional limit does not certify even the first local \(L\)-sign. For that, use the shrinking window of exact coefficients.

3. **Fixed defect: Jacobi–Trudi and Newton forward differences.** A first-row expansion of Jacobi–Trudi gives a second polynomial construction, independent of the proposed hook product:
   \[
   f^{(n-d,\mu)}
   =\sum_{i=0}^{\ell(\mu)}(-1)^i\binom{n}{d-i}f^{\mu/(1^i)}
   \qquad(n\ge2d).
   \]
   Here the skew tableau counts depend only on \(\mu\), not on \(n\). Squaring and summing gives \(A_d(n)\) with leading coefficient \(1/d!\), since \(\sum_{\mu\vdash d}(f^\mu)^2=d!\). The degree of \(Q=(L^jA)_d\) is at most \(2^{j+1}d\): at each step both the square and the neighbor product obey that bound. Thus the Newton test has an explicit endpoint. If \(\Delta^iQ(513)\ge0\) through that degree, then \(Q(513+s)=\sum_i\binom{s}{i}\Delta^iQ(513)\ge0\) for every integer \(s\ge0\). Combined with the finite scan, that excludes the specified defect and depth—not the conjecture as a whole.
