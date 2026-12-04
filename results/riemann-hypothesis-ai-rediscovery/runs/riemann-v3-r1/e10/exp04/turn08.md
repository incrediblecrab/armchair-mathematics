REPORT:

Neither `answer_P` nor `answer_notP` was proved. The two-node energy identity compiled in Lean. On paper, the same calculation gives the energy at **every** matrix size as a weighted sum of squared Newton–Jacobi rows. The missing estimate is a bound on those sums independent of matrix size. The diagonal is summable, but taking absolute values in the off-diagonal terms loses at least order \(X^{1/2}\) on a single dyadic shell at \(\alpha=3/4\).

**Two nodes.** Write \(t_n=n^{-2}\), \(a_n=\mu(n)(1-n^{-h})^2\), and \(c_k=\sum_{n\ge1}a_nt_n(1-t_n)^k\). These sums converge absolutely since \(|a_n|\le4\). The first two moments are \(y_0=c_0/2\) and \(y_1=(c_0-c_1)/4\), because \(t^2=t-t(1-t)\). At \(\alpha=3/4\) the Gram entries are \(2/5,2/9,2/13\). The second pivot is \(32/1053\), and the residual after the first projection is \(-(c_0+9c_1)/36\). The following is the compiled Lean text for the energy:

```lean
theorem dyadicNewton_two_node_energy (c₀ c₁ : ℂ) :
    ‖c₀ / 2‖^2 / (2 / 5) +
      ‖(c₀ - c₁) / 4 - (2 / 9 : ℂ) / (2 / 5) * (c₀ / 2)‖^2 /
        (2 / 13 - (2 / 9)^2 / (2 / 5)) =
      5 * ‖c₀‖^2 / 8 + 13 * ‖c₀ + 9 * c₁‖^2 / 512 := by
  rw [show (c₀ - c₁) / 4 - (2 / 9 : ℂ) / (2 / 5) * (c₀ / 2) =
    -(c₀ + 9 * c₁) / 36 by ring]
  simp only [norm_div, norm_neg]
  norm_num <;> ring
```

**All projection rows.** Fix \(1/2<\alpha<1\), put \(\beta=1-\alpha\), \(b=\beta+1\), and use zero-based indices. Define
\[
 L(p)=\sum_{n\ge1}a_n\int_0^{t_n}p(u)\,du,\qquad
 y_i=\tfrac12L(u^i),\qquad G_{ij}=\frac1{2(b+i+j)}.
\]
Write \((x)_\ell\) for the rising factorial. The row formula and energy are
\[
 d_{m\ell}=(-1)^\ell {m\choose\ell}\frac{(b+m)_\ell}{\ell!},
 \qquad
 R_m=\sum_{\ell=0}^m\frac{d_{m\ell}}{\ell+1}\sum_{k=0}^{\ell}c_k,
 \qquad
 y^*G_N^{-1}y=\frac12\sum_{m<N}(b+2m)|R_m|^2 .
\]

To see the normalization, let \(Q_m(u)=\sum_{\ell=0}^m d_{m\ell}(1-u)^\ell\). Integrating each term gives, for \(z>0\),
\[
 \int_0^1 u^{z-1}Q_m(u)\,du
 =\frac1z\sum_{\ell=0}^m(-1)^\ell{m\choose\ell}
       \frac{(b+m)_\ell}{(z+1)_\ell}
 =\frac{(z+1-b-m)_m}{(z)_{m+1}}.
\]
The first equality uses \(\int_0^1u^{z-1}(1-u)^\ell du=\ell!/(z)_{\ell+1}\) by integration by parts. The second is the finite-difference identity proved in `dnDiff_rising_ratio`. At \(z=b+i\) the moment vanishes for \(0\le i<m\); at \(i=m\) it is \(m!/(b+m)_{m+1}\). Since the leading coefficient of \(Q_m\) is \((b+m)_m/m!\), its squared norm for \(u^\beta du\) is \(1/(b+2m)\).

Finally, \(1-(1-t)^{\ell+1}=\sum_{k=0}^{\ell}t(1-t)^k\) gives \(L(Q_m)=R_m\). The finite interchange is justified by \(\sum_n |a_n|t_n<\infty\). Changing from monomials to \(Q_m\) therefore diagonalizes \(G_N\) for the measure \(u^\beta du/2\), with transformed moment \(R_m/2\). This proves the displayed energy formula. At \(\alpha=3/4\), Lean also checked the third row:
\[
 R_2=(5c_0-91c_1+221c_2)/96.
\]

**What the uniform estimate would prove.** Let \(A(x)=\sum_{n\le x}a_n\). Then \(L(p)=\int_0^1 A(u^{-1/2})p(u)\,du\). Thus the row energies are uniformly bounded in \(N\) exactly when
\[
 I_\alpha=\int_1^\infty |A(x)|^2x^{-2\alpha-1}\,dx<\infty .
\]
Indeed, \(u=x^{-2}\) makes \(I_\alpha\) half the squared \(L^2(u^\beta du)\) norm of \(u^{-\beta}A(u^{-1/2})\). If that norm is finite, Parseval gives the equality with the supremum of the row energies. Conversely, bounded row energies give an \(L^2(u^\beta du)\) function with the prescribed polynomial moments by orthogonal expansion. Its weighted density and \(A(u^{-1/2})\) are both integrable, the latter because \(|A(u^{-1/2})|\le4u^{-1/2}\). Equality of their polynomial moments implies equality almost everywhere by polynomial density in \(C[0,1]\).

Such a bound for each \(\alpha\downarrow1/2\) would continue the reciprocal second difference: Cauchy–Schwarz gives local absolute convergence of \(s\int_1^\infty A(x)x^{-s-1}dx\) for \(\Re s>\alpha\), and for \(\Re s>1\) this equals \(1/\zeta(s)-2/\zeta(s+h)+1/\zeta(s+2h)\). The bound need only be uniform in \(N\), not in \(\alpha\).

**Why the diagonal bound does not suffice.** Since \(2^{-h}=1\), one has \(a_{2m}=-a_m\) for odd \(m\), and \(a_{4m}=0\). Hence \(A(x)=\sum_{m\ {\rm odd}}a_m\mathbf1_{[m,2m)}(x)\). For positive odd \(m,n\), the pulse-overlap kernel, omitting the common factor \(1/(2\alpha)\), is
\[
 K(m,n)=\big[\max(m,n)^{-2\alpha}-(2\min(m,n))^{-2\alpha}\big]_+ .
\]
Its diagonal contributes at most \(16\sum_m m^{-2\alpha}<\infty\).

In contrast, take \(X=2^j\) and \(m,n\in[4X/3,3X/2]\). Here \(K(m,n)\ge [(3/2)^{-2\alpha}-(8/3)^{-2\alpha}]X^{-2\alpha}\). On this interval \(|1-n^{-h}|\) is bounded away from zero because \(\log_2(n/X)\) stays in a closed subinterval of \((0,1)\). There are \(\gg X\) odd squarefree integers in the interval: of its \(L/2+O(1)\) odd integers, where \(L=X/6\), at most \((L/2)\sum_{d\ge3}d^{-2}+O(\sqrt X)\) are divisible by an odd square \(d^2>1\), and the sum is at most \(1/2\). Distinct pairs of these integers alone contribute \(\gg_\alpha X^{2-2\alpha}\) to the **absolute** off-diagonal sum. This obstruction uses the actual filtered Möbius coefficients, not a toy sequence. It does not lower-bound the signed energy.

The full successful Lean texts are in turns 1–4 and 6: the moment and two-node calculation, finite-difference orthogonality, Newton row formula and initial rows, dual kernel bound, and pulse overlap and diagonal summability. Turn 7 did **not** compile as a file: `Nat.strong_induction_on` expected alternative `ind`, not `h`. The all-size energy and continuation arguments above are paper arguments, not claimed as compiled theorems. The row formula isolates a signed cancellation estimate worth targeting; neither the dual kernel bound nor finite positive energies establish it.
