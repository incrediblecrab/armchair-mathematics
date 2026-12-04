REPORT:

**Exact rational computation excludes every two-weight direction on at most eight inputs, including for unbalanced Boolean functions.** Specifically, if \(n\le8\), \(f\) is Boolean, and the nonnegative \(w_i\) have at most two distinct positive values, then
\[
\sum_i w_i|\widehat f(\{i\})|
\;\le\;
\sqrt{\max_{\widehat f(S)\ne0}\sum_{i\in S}w_i^2}.
\]
Thus an eight-input weighted amplification gadget would need at least three distinct positive weights. **Neither `answer_P` nor `answer_notP` was proved.**

**Why the computation covers the continuum.** Reflect inputs to make singleton coefficients nonnegative. If a coordinate contributes zero, the objectives of its two restrictions average to the old signed objective, so one restriction does at least as well. Restriction cannot increase the support cap: each new coefficient comes from the two old supports obtained by omitting or including the fixed coordinate. Repeat, reflecting again if necessary. Zero or one remaining coordinate is immediate. Otherwise normalize the weights to \(h\) copies of \(t\ge1\) and \(m\) copies of \(1\); equal weights are included at \(t=1\).

Write \(A,B\) for the two group singleton sums and \(x=t^2\). A tight cap has the form \(kx+l\). Turn 5 tested every intersection \(x\ge1\) of distinct support-cost lines separately, every intervening interval, and the final unbounded interval. On each open interval the allowed support types are fixed. For a fixed pair \(A,B\), the derivative of
\[
\frac{tA+B}{\sqrt{kt^2+l}}
\]
has the sign of \(Al-kBt\). Thus endpoints, the limit at infinity, and the interior critical point when present suffice. At finite rational \(x\), strict victory is tested exactly: with \(v=kx+l-A^2x-B^2\), it is equivalent to \(v<0\) or \(v^2<4A^2B^2x\). The squared critical point is rational as well.

**Why the finite exclusions apply to actual Boolean tables.** Let \(H,L\) be the heavy and light sign sums, and let \(\Phi_{ij}\) be the sum of all characters using \(i\) heavy and \(j\) light inputs. For forbidden types, \(\mathbb E[f\Phi_{ij}]=0\). Hence for any rational multipliers on forbidden types,
\[
pA+qB\le
\mathbb E\left|pH+qL-\sum_{ij}\lambda_{ij}\Phi_{ij}\right|.
\]
This needs no symmetry assumption on \(f\). The right side is a binomially weighted sum over pairs of Hamming layers. The LP solver only *proposed* multipliers: Turn 5 rationalized them and computed the residual absolute sum exactly. No solver assertion of optimality is needed.

For a coordinate \(i\), let \(d_i\) be the greatest allowed support size through \(i\). Its half-difference derivative is integer-valued and has degree at most \(d_i-1\). In \(0/1\) coordinates its multilinear coefficients are integers by finite differences. Averaging each monomial therefore gives
\[
\widehat f(\{i\})\in 2^{1-d_i}\mathbb Z.
\]
A positive singleton is at least one lattice step; unless \(f\) is a dictator it is also at least one step below \(1\). The checker enumerated the resulting lattice values of \(A\). At each \(A\) it sufficed to test the largest lattice \(B\) permitted by the cuts, since the objective increases with \(B\).

| Inputs | Cap/domain cases | Dictator | Unshifted cuts | Forbidden-row cuts | Additional cubic bound | Left |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 2 | 2 | 0 | 0 | 0 |
| 3 | 20 | 7 | 8 | 5 | 0 | 0 |
| 4 | 59 | 15 | 43 | 1 | 0 | 0 |
| 5 | 154 | 30 | 80 | 44 | 0 | 0 |
| 6 | 315 | 48 | 175 | 92 | 0 | 0 |
| 7 | 627 | 77 | 297 | 240 | 13 | 0 |
| 8 | 1125 | 113 | 558 | 454 | 0 | 0 |

For the 13 cubic cases, odd-lift \(f\) to \(zf(zx)\), reflect to align singletons, and pad to nine inputs. The lift still has degree at most three: odd monomials retain their degree and even ones acquire \(z\). Write \(U,V\) for its singleton and cubic sums, so \(U\ge A+B\). On the layer with two minus signs, the mean of each singleton is \(5/9\); the mean of each cubic is zero because \(\binom73-2\binom72+\binom71=0\). Thus \(U\le9/5\). For the diagonal polynomial \(J(s)=Us+Vs^3\), \(J(1)\) is a sign and \(J'(1)\) is the sum of the integer half-differences at the all-plus corner. Hence \(2U=3J(1)-J'(1)\) is integral, giving \(A+B\le3/2\). This closes the lower-arity cases without invoking the prior unrestricted seven-input exclusion.

The Boolean step matters. At eight equal weights the bounded-real cubic \(g=(9\sum_i x_i-\sum_{|S|=3}\chi_S)/40\) has singleton sum \(9/5>\sqrt3\). Its absolute values at absolute sign sums \(0,2,4,6,8\) are respectively \(0,3/5,1,1,2/5\). It is a witness for the relaxation, not a Boolean witness.

**Lean status.** The reusable Lean text is the Turn 7 block through `cap_lt_triple`, followed by `end EightFold`; that prefix elaborated without errors. In particular, `objBound` gives the bound \(t-2+95/32\) for two heavy inputs and six light inputs when \(t\ge2\). Its exact moment checks are \(\sum_x|x_0+x_1|=256\) and \(\sum_x|2x_0+2x_1+\sum_{i=2}^7x_i|=760\). The final arithmetic lemma was:

```lean
private theorem cap_lt_triple {t D : ℝ} (ht : 2 ≤ t)
    (hwin : Real.sqrt D < t - 2 + 95/32) : D < 2*t^2+1 := by
  by_contra! h
  have hd : 0 ≤ D := (show 0 ≤ 2*t^2+1 by positivity).trans h
  have hlt : Real.sqrt D < t+1 := by linarith only [hwin]
  have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg D) hlt
  have ht0 : 0 ≤ t := by linarith only [ht]
  nlinarith only [Real.sq_sqrt hd, hsq, h, mul_nonneg ht0 (sub_nonneg.mpr ht)]
```

Consequently a putative winner in that interval cannot support a heavy-heavy-light triple. Identifying the two heavy inputs then preserves the objective: their singleton coefficients add, and no such triple can contribute to a light singleton. The equal-weight identification also preserves cap feasibility. The general lemmas `objFold` and `capFold` elaborated, but the assembled `lossless` theorem did **not**: Lean could not infer the singleton container in `1 ∉ insert 0 {a}`. Annotating `{a} : Finset (Fin 8)` was not retested. The full two-weight exclusion is an exact computational result, not a Lean theorem about `P`.
