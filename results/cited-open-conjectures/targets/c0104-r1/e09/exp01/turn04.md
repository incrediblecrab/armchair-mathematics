REPORT:

**The \(x^{S-R-2}\) layer is coefficientwise nonnegative for every rank and every pair of index lists.** Some of the 12 Hermite cores have negative ordinary coefficients, but their binomially weighted sum does not. This rules out the entire layer as a source of counterexamples; it does not prove the full conjecture.

For an explicit example of the cancellation, take \(I=(0,1,2,3)\), \(K=(0,1,3,6)\). The \((3,1)\) core at \((a,b)=(1,0)\) is \(-540\), with binomial weight one. But direct extraction from (8.1) gives the following coefficients of \(a^p b^{8-p}\), in increasing order of \(p\), in the full \(x^8\) layer:
\[
(71280,\ 700560,\ 2796300,\ 6013620,\ 7692795,\ 6013620,\ 2796300,\ 700560,\ 71280).
\]

**Reduction to 12 cores.** Write \(A=a+b\), \(h=ab/A^2\), \(R=\binom r2\), \(D=R+2\), and \(F=\prod_{i=0}^{r-1}i!\). To derive the centered generating function from (8.1), put \(e=a-b\) and \(v=y(1+ev)^{a/e}\). Lagrange inversion gives
\[
n![y^n](1+ev)^{x/e}
=x(n-1)![v^{n-1}](1+ev)^{(x+na)/e-1}=P_n(x;a,b).
\]
The resulting polynomial identity extends to \(e=0\). Since the logarithm of this generating function is linear in \(x\), its cumulant of order \(m\) is \(x c_m\), where \(c_m=[x]P_m\). Centering and rescaling therefore gives
\[
\sum_{n\ge0}G_n\frac{y^n}{n!}
=\exp\!\left(\sum_{m\ge2}c_m t^{m-2}\frac{y^m}{m!}\right).
\]
For consecutive rows, binomial inversion on both sides of the moment matrix gives a row factor \(t^R\). A column choice \(\ell_0<\cdots<\ell_{r-1}\) contributes \(t^{\sum\ell_i}\det[\binom{K_j}{\ell_i}]\). Hence, writing \(d=\sum\ell_i-R\), the desired layer is exactly
\[
L_D=\sum_{d\le4}\det\!\left[\binom{K_j}{\ell_i}\right]
[t^{4-d}]\det[G_{i+\ell_j}].
\]

**Exact weighted formula.** Index the cores by \(\lambda_{r-i}=\ell_i-i\), with \(i=0,\ldots,r-1\). Normalize each core by dividing by \(F A^D\prod_{(i,j)\in\lambda}(r+j-i)\), and call the result \(q_\lambda(h)\). At \(A=1\), I computed the Gaussian density correction through \(t^4\) by replacing each \(y^k\) in the non-Gaussian exponential factor by the monic Hermite polynomial \(\mathrm{He}_k\). Integrating the Schur alternant against the resulting squared-Vandermonde Gaussian weight by Wick contraction gives polynomials in symbolic \(r\); there is no interpolation in rank.

With \(m=r(r-1)(r-2)(r-3)\), the first four results below list the coefficients of \(288q_\lambda\) in **ascending** powers of \(h\):
\[
\begin{array}{c|l}
\lambda & 288q_\lambda\text{ coefficient vector}\\ \hline
\varnothing&m\big(4(r^2-1),\,8(2r^2+1),\,4(3r^2-8),\,-4(2r^2-11),\,r^2-25\big)\\
1&(r-2)(r-1)\big(48r(r-1),\,24(5r^2-5r+6),\,24(r^2-r-5),\,-12(r-3)(r+2)\big)\\
2&(r-1)\big(24r(r+4),\,48(r^2+r+2),\,-12(r-3)(r-2)\big)\\
11&(r-2)\big(-24(r-6)(r-1),\,-48(r^2-4r+5),\,12(r^2+2r+3)\big).
\end{array}
\]
The other eight are
\[
(q_3,q_{21},q_{111})=\frac{1+h/2}{6}(3r-1,-2,5-3r),\qquad
(q_4,q_{31},q_{22},q_{211},q_{1111})=\tfrac18(1,-1,2,-1,1).
\]

To retain the binomial weights, let \(\nu_{r-i}=K_i-i\), \(n=|\nu|\), \(N=\binom n2\), and let \(B,T\) be the sums of the contents \(j-i\) and their squares over the boxes of \(\nu\). Put \(W(K)=\prod_{i<j}(K_j-K_i)\). The full sum is \(L_D=W(K)A^D Q(h)\), where
\[
\begin{aligned}
Q(h)={}&q_\varnothing+nq_1+(N+B)q_2+(N-B)q_{11}\\
&+(1+h/2)\big((r-1)(n-2)B+T-N\big)
+\tfrac12(B^2-3T+2N).
\end{aligned}
\]
Indeed, after the factorials cancel, the multiplier of \(q_\lambda\) is the falling-factorial alternant \(\det[(K_j)_{\underline{\ell_i}}]/W(K)=s^*_\lambda(\nu)\). In the shifted-character expansion, the size-three terms combine to \((1+h/2)((r-1)p^\#_{21}/2+p^\#_3/3)\), and the size-four terms to \(p^\#_{22}/8\). The content identities are \(p^\#_{21}=2(n-2)B\), \(p^\#_3=3(T-N)\), and \(p^\#_{22}=4(B^2-3T+2N)\).

**Finite certificate covering all ranks and indices.** For \(r\ge4\), it suffices to check \(A^8Q(ab/A^2)\), since the remaining factor is \(A^{D-8}\). As a polynomial in the multiplicities of the column heights of \(\nu\), \(Q\) has degree at most four: \(n,B,T\) have degrees at most one, two, three, respectively. Thus only Newton differences of orders \(k=0,\ldots,4\) are needed.

For reproducibility, take selected heights \(g_1\ge\cdots\ge g_k\ge1\). Compute their mixed difference at zero by summing the displayed formula for \(Q\) over all subsets of the \(k\) labeled columns with sign \((-1)^{k-|\mathrm{subset}|}\), including when heights repeat. Use gap coordinates
\[
y=(r-g_1,g_1-g_2,\ldots,g_{k-1}-g_k,g_k-1),
\]
or \(y=(r-1)\) for \(k=0\). For each \(0\le p\le4\), the resulting ordinary \(a^p b^{8-p}\) coefficient is a polynomial \(v_p(y)\) of total degree at most six by the formula for \(Q\). I computed every Newton coefficient
\[
\sum_{z\le\alpha}(-1)^{|\alpha|-|z|}\binom{\alpha}{z}v_p(z),
\qquad |\alpha|\le6.
\]

| Column-difference order \(k\) | Positive | Zero | Negative |
|---:|---:|---:|---:|
| 0 | 20 | 15 | 0 |
| 1 | 85 | 55 | 0 |
| 2 | 145 | 275 | 0 |
| 3 | 115 | 935 | 0 |
| 4 | 35 | 2275 | 0 |

These are all coefficients, not a sample: Newton reconstruction first in the gaps and then in the column multiplicities uses only products of nonnegative integer binomial coefficients. Symmetry covers \(p>4\). For \(r=1,2,3\), using the actual degree \(D\) instead of eight, the corresponding column-multiplicity checks gave respectively \((4,6,0)\), \((24,6,0)\), and \((102,3,0)\) positive, zero, and negative coefficients.

Finally, the Littlewood–Richardson reduction preserves \(r\) and \(S\) and has nonnegative multiplicities. The certificate therefore transfers from consecutive rows to arbitrary \(I,J\). **There is no candidate counterexample in this layer.**
