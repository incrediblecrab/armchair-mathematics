REPORT:

**No counterexample.** Triple collisions do not increase formal rank in any mixed-parity \(G(2,4)\) or \(G(2,5)\) block of bidegree \((\sum_j r_j+2B-3,3)\). The classical and formal nullities agree for every \(B\). This rules out the proposed hypothesis, not counterexamples elsewhere in Conjecture 1.1.

Let \(z\) be the number of zero residues, so \(r=(0^z,1^{n-z})\) up to permutation. The entries are the common nullities starting at \(B=0\); all subsequent entries are zero.

| \(n\) | \(z\) | \(\dim\ker M(0)=\dim\ker M(q)\) |
|---:|---:|---|
| 5 | 3 | 0, 10, 44, 90, 112, 97, 65, 35, 15, 5, 1 |
| 5 | 1 | 4, 32, 85, 129, 135, 105, 67, 35, 15, 5, 1 |
| 5 | 2 | 1, 19, 63, 110, 124, 101, 66, 35, 15, 5, 1 |
| 5 | 4 | 0, 4, 28, 70, 99, 93, 64, 35, 15, 5, 1 |
| 4 | 1 | 1, 12, 22, 18, 10, 4, 1 |
| 4 | 2 | 0, 7, 18, 17, 10, 4, 1 |
| 4 | 3 | 0, 3, 13, 16, 10, 4, 1 |

**Formal-rank certificate.** At \(q=0\), shifting \(b\) by \(\delta_j=\max(0,\lceil(t_j-r_j)/2\rceil)\) gives the ordinary \(S_n\) pure-deletion kernel for each mark count \(t\). I used Artin-indexed derivatives of the Vandermonde as its basis and reduced the mixed equations modulo \(1009\) for classical nullity upper bounds. This covers \(B\le\binom n2+3\); above that bound the pure kernel is already zero.

For the matching lower bounds, I first allowed unrestricted cubic marks. Index \(\lambda_\pi(t)\) by permutations \(\pi\) and \(|t|=3\). Across a wall exchanging adjacent \(i,j\), impose
\[
\Delta\lambda(u+e_i)=\Delta\lambda(u+e_j),\qquad |u|=2.
\]
The wall matrices have exact ranks \(328/480\) and \(3090/4200\) for \(n=4,5\): modular pivots give the lower bounds, and all \(152\) and \(1110\) free-coordinate kernel vectors lift to integer vectors with zero residual.

Put \(x_j=1+q(r_j+2b_j)\) and define
\[
E_b\lambda(t)=\sum_\pi\lambda_\pi(t)
 \prod_{a=1}^n\frac{x_{\pi_a}}{x_{\pi_1}+\cdots+x_{\pi_a}}.
\]
The key identity is that \(\sum_j x_j E_{b+ke_j}\lambda(t+s e_j)\) is independent of \(k\). Indeed, each weight is the integral of \(\prod_i x_i y_i^{x_i-1}\) over its ordered simplex in the unit cube. Integrating in the restored coordinate gives internal face terms that cancel by the wall equation; on the outer face \(y_j=1\), the shift disappears. Thus wall vectors vanishing at all earlier levels give exact formal harmonics at level \(B\). Dropping infeasible source coordinates preserves every physical deletion equation: restoring \(s\le 2k\) marks to a feasible target is always feasible.

At \(q=1\bmod 1009\), successive unrestricted evaluation minors attained every classical upper bound, exhausting the wall dimensions \(152\) and \(1110\). Hence the earlier-level ranks are exact over \(\mathbb Q(q)\), and a nonzero projected minor on their kernel certifies a **formal** lower bound. Those projected bounds attain every table entry except one. This uses minors of constructed harmonic families, not equality of sampled deletion ranks.

**The one apparent discrepancy was not a rank jump.** For \(r=(0,1,1,1,1)\), \(B=2\), projection supplied 84 vectors against a classical bound of 85. The full physical pencil is \(121\times195\), with classical rank \(110\) and pivot determinant \(256\bmod1009\). The rational pencil lift test gave zero first obstruction; the successive Krylov-span increments were \(60,15,0\), with the higher obstruction zero on both new spans. Thus **all 85 classical vectors lift**. The missing dimension was a limitation of the unrestricted construction, not a failure of the conjecture.
