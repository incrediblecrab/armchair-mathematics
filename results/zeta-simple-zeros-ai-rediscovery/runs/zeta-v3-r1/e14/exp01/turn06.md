REPORT:

**\(\kappa=0\) is the strongest unconditional density bound I verified.** With the definitions unchanged, the Lean declaration is:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

The axiom audit for `Problem.answer` lists exactly `propext`, `Classical.choice`, and `Quot.sound`. The inequality holds at every height: for \(\varepsilon>0\), its left side is \(-\varepsilon N(T)\le 0\), and its right side is a natural-number count.

**The proposed finite off-diagonal estimate works.** Turns 1–3 compiled cleanly. The reusable Lean lemmas are `GroupedOffDiagonal.row_bound`, `ProductBlockSchur.finite_block`, and `ProductDivisorEnergy.squared_divisor_mass`, with their proofs in those turns. Together they give the requested block constant \(16\). There is also a way to dispense with the common dyadic block altogether.

To see this, let \(I_{q,r}=\int_a^b W(t)e^{it\omega}\,dt\), where \(\omega=\log q-\log r\), \(q,r\) are distinct positive integers, \(W,W'\) vanish at both endpoints, and \(\int_a^b|W''|\le D/T\). Two integrations by parts give \(\omega^2|I_{q,r}|\le D/T\). For \(u\ge1\), the derivative of \(\log u-2(u-1)/(u+1)\) is \((u-1)^2/[u(u+1)^2]\ge0\), and its value at \(1\) is zero. Taking \(u=\max(q,r)/\min(q,r)\) therefore gives
\[
 |I_{q,r}|\le \frac DT\frac{(q+r)^2}{4(q-r)^2}
 =\frac DT\left(\frac14+\frac{qr}{(q-r)^2}\right).
\]
The weight may vary with the factorization: only its derivative bound must be uniform.

On \(L\le q,r\le2L\), the first expression is at most \(4DL^2/[T(q-r)^2]\). Each row and column of the inverse-square kernel has sum at most \(4\): there are at most two entries at distance \(j\), and \(1/j^2\le2(1/j-1/(j+1))\) for \(j\ge1\). If \(a_q,b_r\) are the grouped absolute coefficient sums, Cauchy–Schwarz applied to \(\sqrt{K_{q,r}}a_q\) and \(\sqrt{K_{q,r}}b_r\) now gives **\(16DL^2\|a\|_2\|b\|_2/T\)**.

More generally, on \(qr\le P\), each row or column has at most \(\lfloor P\rfloor\) entries. Thus the kernel \(\frac14+P/(q-r)^2\), restricted to this region off the diagonal, has row and column sums at most \(P/4+4P=17P/4\). The same Cauchy–Schwarz argument bounds the **whole truncated off-diagonal** by
\[
 \frac{17DP}{4T}\,\|a\|_2\|b\|_2 .
\]
For \(a_q\le A\,d(q)/\sqrt q\) and \(b_r\le B\,d(r)/\sqrt r\), the norm product is at most \(AB\,H_{\lfloor P\rfloor}^4\). Indeed, each pair \(h,k\mid q\) injects, together with \(q\), into the quadruple
\[
 \bigl(g,h/g,k/g,q/\operatorname{lcm}(h,k)\bigr),\qquad g=\gcd(h,k).
\]
Its product recovers \(q\), and its first coordinate times its second and third recovers \(h\) and \(k\), respectively. Summing reciprocal products over the enclosing box proves \(\sum_{q\le X}d(q)^2/q\le H_X^4\). Since \(qr=hkmn\le T^{1.999}\), the resulting bound is \(O(T^{0.999}\operatorname{polylog}T)\) **if** \(A,B,D\) are polylogarithmic.

**Verification boundary:** Turn 5 corrected Turn 4’s derivative error; `twice_parts`, `mean_log_gap`, `hyperbolic_kernel`, and `hyperbolic_row` elaborated. The file as a whole did not pass: `product_kernel`’s last `linarith` failed to turn \(4(q-r)^2|I|\le(4L)^2(D/T)\) into the divided bound. The global estimate above is a mathematical consequence, not a claim of a clean end-to-end Lean build.

The grouping argument is promising for the truncated sum. It does not establish uniform derivative bounds for the actual shifted zeta weights, control the tails and dual term, or prove the counting inequality for **simple** critical-line zeros. Without those steps, the power saving does not imply a positive \(\kappa\).
