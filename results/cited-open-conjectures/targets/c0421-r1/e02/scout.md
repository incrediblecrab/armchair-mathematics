I don’t know a counterexample or a classical result that decides Conjecture 1.7. The strongest reduction I can identify is that **the Gaussian sieve is already exact for its selected probes at the true cutoff**. There is also an elliptic quotient that isolates one of the seven curve rows. Neither result establishes full coverage.

1. **Gaussian probes: fold the rows by reciprocity.** The classical Legendre generating function (see Szegő, *Orthogonal Polynomials*, 1939) gives, for \(m=(p-1)/2\),
   \[
   \sum_{r=0}^{p-1}P_r(x)t^r\equiv(1-2xt+t^2)^m\pmod{p,t^p}.
   \]
   The right side is reciprocal of degree \(p-1\), so \(P_{p-1-r}=P_r\bmod p\). The indices have the same parity, hence **\(Q_{p-1-r}=Q_r\bmod p\)** as well. For \(N<p<2N\), every hit in \(m<r\le N\) therefore folds to a hit below \(m\), and every \(r!\) used is a unit. Now write the Gaussian product as \(W=A+Bi\). Since \(p\equiv5\bmod8\) splits in \(\mathbb Z[i]\), \(p\mid\gcd(A,B)\) means that the product vanishes under *both* embeddings \(i\mapsto\pm\sqrt{-1}\); the vanishing rows need not agree. Thus the number of prime factors left after 1, 2, 4 or 8 pairs is already the requested true-cutoff count. A rerun is useful to recover witness rows, not to correct that count.

2. **Seven curve rows: separate the smaller quotients.** The classical tool is the hyperelliptic Cartier–Manin coefficient formula; a reference is N. Yui, *On the Jacobian varieties of hyperelliptic curves over fields of characteristic \(p>2\)* (1978). For \(d=3,5\), the map \(u=T^{15/d}\) gives the quotient \(y^2=1-2xu^d+u^{2d}\). Pulling back \(u^{a-1}du/y\) gives a multiple of \(T^{(15/d)a-1}dT/y\). Thus among the seven indices, \(i=5\) comes from \(d=3\), \(i=3,6\) come from \(d=5\), and \(i=1,2,4,7\) are the primitive order-15 part. Computing the union of roots in each group separately would show *which part* accounts for any excess over the control. There is an independent check for \(i=5\): on the \(d=3\) quotient, \(z=u+u^{-1}\), \(v=y(u+1)/u^2\) give the elliptic curve
   \[
   v^2=(z+2)(z^3-3z-2x).
   \]
   Its differential \(dz/v\) pulls back to \((u-1)du/y\). The two antidiagonal Cartier coefficients on the genus-two quotient agree by reciprocity, so the elliptic Hasse invariant vanishes exactly when \(P_{5k-1}(x)=0\). This checks one row, not all seven.

3. **Parity coverage: use the three-term recurrence to constrain overlaps.** At a nonresidue \(c\) with \(L_r(c)=0\), the recurrence gives \(L_{r+1}(c)\ne0\) and
   \[
   L_{r+2}(c)=(2r+3)c^{(r+1)\bmod2}L_{r+1}(c)\ne0
   \]
   whenever \(r+2\le m\). Thus hits at distance **two** are also impossible. In particular, each proposed control row \(ik+1\) is disjoint from its paired row \(ik-1\), though not necessarily from the other six. For an exact coverage certificate, take \(E\) and \(O\) to be the monic gcds of \(X^m+1\) with the even- and odd-row products. Then \((X^m+1)/\operatorname{lcm}(E,O)\) has **exactly the survivors** as roots: cofactor \(1\) certifies a counterexample, while any root of a nonconstant cofactor certifies that prime is not one.

These are memory-based classical techniques and deductions from the definitions; I have no computed prime counts or full-coverage certificate to report.
