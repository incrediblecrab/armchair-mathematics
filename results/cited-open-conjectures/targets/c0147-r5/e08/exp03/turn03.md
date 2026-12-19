REPORT:
**No counterexample occurs in the specified mirror family.** At \(k=2\), the exact scan covered all 47 admissible \((m,a,b)\) with \(6\le m\le10\). Across degrees zero through the nominal degree, the normalized Schur coefficients gave **7,605 positive integers, 476 zeros, and no negatives**. This rules out the proposed counterexample in the tested range, not for larger \(m\), and does not prove Haglund’s conjecture.

Every tested polynomial had gapless support \([r,D-r]\), where
\[
r=2m-a-b,\qquad D=\frac{3(m^2+5m-2)}2.
\]
Its first nonzero coefficient was \(1\) if \(a=b\) and \(2\) otherwise. All 47 were reciprocal and nondecreasing up to the middle. For the starter \(\mu=(9,8,7)\), \(\lambda=(8,6,5,3,2)\), the support was \([5,148]\), with
\[
[q^5]F=2,\qquad [q^6]F=49,\qquad
[q^{76}]F=[q^{77}]F=448962701046050678.
\]

For reproducibility, put \(d=x_1x_2x_3\), \(f=s_\lambda[X+qX]\), and \(U=[5]_q(2+\sum_{i\ne j}x_i/x_j)+q+q^3\), obtained by orthogonalizing \(m_{21}\) against \(e_3\) using (2.1). The common denominator was exactly
\[
\operatorname{CT}(U^2\Delta)=6(1+q^2)^2[5]_q[7]_q.
\]
I computed the weights of \(f\) by successive tableau branching on \((x_i,qx_i)\) and divided exactly to obtain
\[
F=
\left(\prod_{c\in\mu}[\operatorname{arm}(c)+1+2\operatorname{leg}(c)]_q\right)
\frac{[5]_q\,\operatorname{CT}(d^{-m}fU\Delta)}
     {\operatorname{CT}(U^2\Delta)}.
\]
Opposite weights agreed coefficient by coefficient as predicted. But even **before** restoring the cell product, none of the 47 summed constant-term numerators had a negative coefficient: the mirror symmetry held without producing the proposed sign failure.
