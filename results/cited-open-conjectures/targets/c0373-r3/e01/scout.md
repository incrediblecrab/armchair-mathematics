I don’t have an exact counterexample to Conjecture 1.2. The classical constructions do give one useful exclusion: **for each fixed deficit \(4\le d\le12\), all four iterates in the third hypothesis are positive for sufficiently large \(n\)**. This leaves finite exceptions possible, but it means the proposed forward-difference search can be made conclusive without guessing a cutoff.

1. **Modest rows: Young branching, RSK, and an invariant inequality.** Young’s branching rule computes \(f^\lambda\) by corner removal, and RSK gives \(P_{n,k}=\sum_{\lambda_1=k}(f^\lambda)^2\). An exact check on each constructed row is \(\sum_k P_{n,k}=n!\). For the stopping test, one can improve \(3\) to \(R=(3+\sqrt5)/2\). Indeed, if \(a_k^2\ge R a_{k-1}a_{k+1}\) throughout a nonnegative row and \(b=L(a)\), then \(b_k\ge(1-1/R)a_k^2\) and \(0\le b_j\le a_j^2\). Hence \(b_k^2\ge(R-1)^2b_{k-1}b_{k+1}=R b_{k-1}b_{k+1}\). No floating point is needed: with \(u=a_k^2,\ v=a_{k-1}a_{k+1}\), test \(u\ge2v\) and \(u^2-3uv+v^2\ge0\). Uminsky and Yeats’s 2007 work on invariant regions for infinite log-concavity is relevant prior art; the inequality above does not require the LIS row to be symmetric.

2. **Peak shoulder: Gessel’s determinant and a local minor certificate.** Gessel’s 1990 identity gives the cumulative count exactly:
   \[
   C_{n,m}:=\sum_{k\le m}P_{n,k}
   =(n!)^2[t^{2n}]\det\!\bigl(I_{i-j}(2t)\bigr)_{1\le i,j\le m}.
   \]
   The Catalan identity \(C_{n,2}=\binom{2n}{n}/(n+1)\) checks both the coefficient extraction and the factorial normalization. For an order-two candidate there is also a short independent check: Desnanot–Jacobi gives
   \[
   L^2(a)_k=a_k\det(a_{k+i-j})_{0\le i,j\le2}.
   \]
   Thus just five reconstructed consecutive counts certify the sign. Use \(a_k=C_{n,k}-C_{n,k-1}\), **not** the cumulative counts themselves.

3. **Fixed right tail: the hook formula and a terminating polynomial test.** Put \(A_d(n)=P_{n,n-d}\). For \(\mu\vdash d\) of length \(\ell\), the classical dimension formula gives, for \(n\ge2d\),
   \[
   f^{(n-d,\mu)}
   =\frac{f^\mu}{d!}\,n^{\underline{d-\ell}}
     \prod_{j=1}^{\ell}(n-d-\mu_j+j).
   \]
   Squaring and summing gives the exact polynomial \(A_d\). Its leading coefficient is \(1/d!\), since \(\sum_{\mu\vdash d}(f^\mu)^2=d!\).

   Here is why the finite search terminates. The coefficient of \(n^{2^{r+1}d}\) in \(L^r(A)_d\) is \(h_{r,d}=L^r((1/d!)_{d\ge0})_d\): the central square and neighbor product have the same degree bound. Direct application of \(L\) gives
   \[
   h_{1,d}=\frac1{d!(d+1)!},\qquad
   h_{2,d}=\frac2{(d!)^2(d+1)!(d+2)!},\qquad
   h_{3,d}=\frac{4(4d+3)}{(d!)^3((d+1)!)^3(d+2)!(d+3)!}.
   \]
   The last expression is strictly log-concave in \(d\): the positive linear factor and reciprocal shifted factorials are each strictly log-concave. Thus \(h_{4,d}>0\) as well. Every target polynomial therefore has positive leading coefficient, as does each of its forward differences through its degree. Starting at \(n=32\), advancing the exact Newton table must eventually yield either a negative value or a column of nonnegative forward differences certifying the entire remaining tail. This is an exclusion of arbitrarily large failures in that family, not a claim that the finite tables have been checked.
