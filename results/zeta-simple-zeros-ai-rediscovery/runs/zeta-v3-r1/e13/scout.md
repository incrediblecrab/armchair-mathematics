**The unconditional Lean bound I can give is \(\kappa=0\).** A positive literature target is **\(407/1000\)**: from memory, Pratt, Robles, Zaharescu and Zeindler prove more than \(40.7\%\) of the zeros are **simple and on the critical line**. This is a separate estimate from their \(5/12\) bound for zeros on the line. I do not have a Lean proof of the positive estimate.

With the definitions unchanged, this replacement for `answer` inlines the supplied verified nonpositivity argument and needs no additional library lemmas:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro T
  have hκε : κ ≤ ε := (le_of_eq hκ).trans hε.le
  have hmul : (κ - ε) * (zeroCount T : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hκε) (Nat.cast_nonneg _)
  exact hmul.trans (Nat.cast_nonneg _)
```

**1. Shifted mollifier diagonal — the closest route to a published proof.** The relevant literature is Levinson’s mollifier method, the twisted mean-square work of Balasubramanian–Conrey–Heath-Brown, Conrey’s *More than two fifths of the zeros of the Riemann zeta function are on the critical line*, and the later mollifiers of Bui–Conrey–Young and Pratt–Robles–Zaharescu–Zeindler. For the simple-zero target, the important distinction is the use of an **affine** differential polynomial: a multiple zero of \(\zeta\) is a common zero of \(\zeta\) and \(\zeta+a\zeta'\). An on-line proportion obtained with a general higher-degree differential polynomial cannot simply be relabeled a simple-zero proportion.

The proposed local cancellation is exact. Put \(W=p^{-1-\alpha-\beta}\). For the four valuation pairs of \((h,k)\), in the order \((0,0),(1,0),(0,1),(1,1)\), the contributions have numerators \(1,-X,-Y,Z\) over the common denominator \(1-W\). Dividing out the stated zeta factors gives
\[
 A_p=\frac{(1-Z)(1-X-Y+Z)}{(1-X)(1-Y)},\qquad
 A_p-1=-\frac{(Z-X)(Z-Y)}{(1-X)(1-Y)}.
\]
On the specified polydisc, integration along the straight segment from \(\beta\) to \(v\) gives \(|Z-X|\le |v-\beta|(\log p)p^{-7/8}\); the segment from \(\alpha\) to \(u\) gives the other bound. Thus the proposed estimate holds with \(C=(1-2^{-7/8})^{-2}\). In particular, with \(\delta=|u-\alpha||v-\beta|\) and \(B=C\sum_{n\ge2}(\log n)^2n^{-7/4}<\infty\), every finite prime set \(S\) satisfies
\[
 \left|\prod_{p\in S}A_p-1\right|\le e^{B\delta}-1.
\]
This gives the uniform quadratic error for the **residual** product, not convergence of the unextracted diagonal at zero shifts. The most useful missing result for Lean is the short-mollifier mean-square estimate, including the dual main term and off-diagonal error, together with the Levinson simple-zero counting inequality. The supplied `AffineMoment.margin` already handles the numerical step for a \(1/3\) target.

**2. Signed curvature — use one-dimensional bounded-variation integration by parts.** For a non-identically-zero real analytic \(F\) on a neighborhood of a compact interval, the zero list is finite. On each complementary interval integrate the derivative of \(\phi g(F')\) with the constant sign of \(F\). The endpoint terms vanish, and the coefficient at an interior zero \(r\) is the **right sign minus the left sign**. At a simple zero this is \(2\operatorname{sign}F'(r)\); at a multiple zero the weight \(g(F'(r))\) vanishes, whether or not the sign jumps. This proves the proposed identity without applying a delta-function substitution at a multiple root. For the test polynomial the entire answer is \(16\phi(0)/\sqrt{\lambda^2+64}\), since \(F'(0)=-8\).

The classical specialization is Hardy’s real \(Z(t)=e^{i\vartheta(t)}\zeta(1/2+it)\): at a zero its derivative is \(i e^{i\vartheta(t)}\zeta'(1/2+it)\), so simplicity transfers exactly. What is missing is a **lower** bound for the signed integral. I do not know a published estimate for this statistic that gives positive density; an upper moment bound for \(|Z'|\) or \(|Z''|\) alone does not control its sign.

**3. Third-order flatness — the finite-cell loss is justified.** Strictly opposite endpoint signs force an odd-order interior zero. If the cell has no simple zero, at such a root \(r\) one has \(f(r)=f'(r)=f''(r)=0\). Taylor’s theorem with \(\|f'''\|_\infty\le6\) gives \(|f(x)|\le |x-r|^3\). The intersection of \([r-1/4,r+1/4]\) with \([0,1]\) has length at least \(1/4\). Thus every spoiled cell costs at least \(1/4\) in the sublevel statistic, while successful cells with disjoint interiors supply distinct simple zeros. This yields the proposed factor \(4\).

Hardy–Littlewood and Selberg’s critical-line sign-change methods are relevant to the endpoint count; the Riemann–Siegel formula is relevant to finite-block tests. The obstacle is the **joint normalization**: for \(f_j(x)=Z(a_j+\Delta_jx)/A_j\), the Taylor argument needs \(A_j\ge\Delta_j^3\sup_{I_j}|Z'''|/6\), but increasing \(A_j\) also enlarges the bad set \(\{|Z|\le A_j/64\}\). Selberg’s one-point central limit theorem for \(\log|\zeta|\) does not estimate that coupled event. I know no established positive margin for this cell statistic. The local-factor, curvature, and cell calculations above are mathematical reductions, not additional Lean density bounds.
