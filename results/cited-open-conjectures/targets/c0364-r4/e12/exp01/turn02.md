REPORT:

**The hypothesis holds:** if a triple has \(H(k)=2k+1\) for every \(k\ge1\), its simultaneous conjugate has stretching law \(\binom{M+2}{2}\) for every \(M\ge1\). This rules out the conjugate of **every matched sum with a certified linear law**, not just its split hives. It gives no counterexample to KTT and does not settle KTT for arbitrary triples.

**Exact check.** For \(((4,2),(4,2),(6,4,2))\), exhaustive LR-tableau counts at \(M=1,\ldots,8\) gave \(3,5,7,9,11,13,15,17\). For its conjugate \(((2,2,1,1),(2,2,1,1),(3,3,2,2,1,1))\), they gave \(3,6,10,15,21,28,36,45\). Independently repeating each original row \(M\) times gave \(3,6,10,15,21\) through \(M=5\). The original linear law is exact at every scale: the three skew rows occupy disjoint columns and each has length \(2k\). The first is all ones; the number of twos in the second can be any integer from \(0\) to \(2k\), and each choice forces a valid third row.

**Why the conjugate law follows.** Write \(R_Mp\) for repeating each row of \(p\) exactly \(M\) times. Use three flag arms pointing inward, with standard dimension vector \(\alpha\) of dimensions \(1,\ldots,n-1\) along each arm and \(n\) at the center. Pad so that \(\lambda_n=\mu_n=0\), put \(D=\nu_1\), and set \(\theta=(D-\nu_n,\ldots,D-\nu_1)\). Take central weight \(-D\) and arm weights \(\rho_j-\rho_{j+1}\) for \(\rho=\lambda,\mu,\theta\). In this single convention,
\[
\dim SI(T,M\alpha)_{k\sigma}
=c^{R_M(k\nu)}_{R_M(k\lambda),R_M(k\mu)}.
\]
Indeed, Cauchy decomposition along an arm inserts \(k(\rho_j-\rho_{j+1})\) columns of height \(Mj\), producing \(R_M(k\rho)\). The third partition is the complement of \(R_M(k\nu)\) in the \((kD)^{Mn}\) rectangle, so the central determinant character gives the displayed LR multiplicity. Thus \(M=1\) gives ordinary stretching; \(k=1\) gives stretching of the conjugate because \((R_Mp)'=Mp'\) and simultaneous transposition preserves LR coefficients.

Now write the \(\sigma\)-stable decomposition as \(\alpha=\sum_i m_i\beta_i\). The linear Hilbert function gives moduli dimension one. By the Derksen–Weyman symmetric-product decomposition, that dimension is
\[
1=\sum_i m_i\bigl(1-\langle\beta_i,\beta_i\rangle\bigr).
\]
Each summand in parentheses is the nonnegative dimension of a stable-factor moduli space. Hence exactly one factor \(\delta\) is isotropic, with multiplicity one, and all others are real. Each real factor contributes dimension one at weight \(k\sigma\): it contributes at most one by reality and cannot contribute zero since \(H(k)>0\). Thus \(\dim SI(T,\delta)_{k\sigma}=2k+1\).

Under dimension-vector scaling, the Derksen–Weyman scaling rule repeats each real or isotropic stable factor \(M\) times. The symmetric-power formula therefore gives the **full** multiplicity
\[
\dim SI(T,M\alpha)_{k\sigma}
=\dim\operatorname{Sym}^{M}\!\bigl(SI(T,\delta)_{k\sigma}\bigr)
=\binom{2k+M}{M}.
\]
Setting \(k=1\) proves the claimed conjugate law.
