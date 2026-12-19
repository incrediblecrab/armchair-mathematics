REPORT:

**No counterexample. The proposed search cannot produce one:** for \(\ell(\mu)\le m\), the polynomial \(J_\mu(x_1,\ldots,x_m;q,q^{-d})\) vanishes identically whenever any row violates \(\mu_i\le d(m-i+1)\). This rules out the hypothesis, not Wilson’s conjecture.

At \(q=2\), the nonattacking-filling formula (13) gave zero for both seeds on both the principal alphabet and \(X=(1,2,\ldots,m)\). Removing the violating cell gave a nonzero control on \(X\):

| \((\mu,m,d)\) | \(J_\mu(X;2,2^{-d})\) | After removing the violating cell |
|---|---:|---:|
| \(((8,7,1),4,2)\) | \(0\) | \(23295865518253125/32768\) |
| \(((5,4,4,1),5,1)\) | \(0\) | \(10818487575/512\) |

**Exact vanishing certificate.** At generic \(q,t\), take alphabets \(A,B\) of sizes \(a,b\) and define \(p_r(U)=p_r(A)-\frac{1-q^r}{1-t^r}p_r(B)\). The Cauchy kernel from (2.1) factors as
\[
\Pi(Z,U)=\Pi(Z,A)\prod_{y\in B}\prod_{z\in Z}(1-yz).
\]
The first factor has Macdonald support only on partitions of length at most \(a\). Each \(y\)-factor is \(\sum_{s\ge0}(-y)^s e_s(Z)\), so by vertical Pieri it adds at most one cell to row \(a+1\). Thus the coefficient of \(P_\mu(Z)\) is zero if \(\mu_{a+1}>b\). That coefficient is \(Q_\mu(U)\), hence \(J_\mu(U)=0\) **before specialization**.

For a violating row \(i\), take \(a=i-1\), \(A=(x_1,\ldots,x_a)\), and \(B=(q^{-s}x_j: a<j\le m,\ 1\le s\le d)\). Then \(b=d(m-i+1)<\mu_i\). At \(t=q^{-d}\),
\[
-\frac{1-q^r}{1-q^{-dr}}\sum_{s=1}^d q^{-sr}=1,
\]
so \(p_r(U)=\sum_{j=1}^m x_j^r\). No pole of \(P_\mu\) is being discarded: the generic zero identity is specialized in the integral form \(J_\mu\).

The enumeration found **5,475** one-cell violations in the requested range: \(407,800,1227,1376,1665\) for \(m=3,4,5,6,7\), respectively. All have this certificate, so every Schur coefficient visible in \(m\) variables is exactly zero. Conversely, when every row meets the bound, the stated principal-specialization product has no zero factor at \(q=2\). The bound therefore detects vanishing exactly; there is no survivor for alternant extraction.
