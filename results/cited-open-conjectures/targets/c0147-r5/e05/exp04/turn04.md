REPORT:

**No counterexample.** For \(k=2\), both proposed Schur coefficients have positive formulas for **every \(r\ge3\)**. For the two \(k=3\) seeds, exact expansion found no negative coefficient. These targets therefore cannot disprove Haglund’s conjecture; the general conjecture remains undecided by this test.

Write \(F_a=[s_{(2^a,1^{|\mu|-2a})}]J_\mu(x;q,q^k)/(1-q)^{|\mu|}\) and \([m]=1+\cdots+q^{m-1}\). For \(\mu=(4,3^r,2,1)\), \(k=2\), put \(L=r+2\), \(N=2L\), and
\[
K=[2][N+4]\prod_{j=1}^{L-2}[2j][2j+2][2j+5].
\]
The exact results are
\[
\begin{aligned}
F_{L+1}=q^L K\big(& (1+q+q^3+q^4)[N-1][N+1]\\
                  & +(q+q^3)[N-2][N+2]+q^2[N]^2\big),\\
F_{L+2}=q^L K\,&[4][N-1][N+2].
\end{aligned}
\]
Every summand is coefficientwise nonnegative. At \(r=3\), both polynomials are positive precisely in degrees \(5\) through \(89\); their respective coefficients at \(q^{47}\) are \(5764724612\) and \(3584534244\).

**Symbolic certificate.** In the prescribed \([z^a](1-z)G\) extraction, rectangle complementation replaces the monic \(P_{(L+1,L,L-1,1)}\) at \((1,q,z,qz)\) by \((qz)^{L-1}P_{(L,2,1)}\) at the same letters. Only residual \(z\)-degrees \(1,2,3\) are needed. The interlacing paths are
\[
(L,2,1)\ \longrightarrow\ (L-d,b,c)\ \longrightarrow\ (L-u,s),
\qquad 1\le b\le2,\quad 0\le c\le1,\quad c\le s\le b,\quad 0\le d\le u\le s,
\]
with residual degree \(3+u-s\). The two adjacent-degree differences use 10 and 24 paths, respectively. After extracting the common principal-specialization factor and clearing denominators, both differences from the displayed formulas were **identically zero in \(\mathbb Z[q,Y]\)** with \(Y=q^{2L-10}\). Thus the family result is symbolic, not inferred from finitely many \(r\).

For **\(k=3\)**, six-letter branching gave the following exhaustive results. Each coefficient is strictly positive throughout the indicated support, zero outside it, and nondecreasing up to the middle.

| \(\mu\) | \(a\) | Support | First coefficient | Middle coefficient |
|---|---:|---:|---:|---:|
| \((5,4,4,3,3,2,1)\) | 6 | \(13\)–\(207\) | 1 | \([q^{110}]F_6=1112951102711968946\) |
| \((6,5,4,3,2,1)\) | 8 | \(14\)–\(168\) | 2 | \([q^{91}]F_8=3702225985559984\) |
