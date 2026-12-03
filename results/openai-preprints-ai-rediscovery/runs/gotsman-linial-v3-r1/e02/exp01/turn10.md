REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The proposed large approximately affine set need not exist, even for a degree-two threshold on a restriction maximizing \(I/\sqrt m\).** For the family below, leaving any fixed positive fraction of the variables free forces a positive average disagreement with every conditional affine threshold. The required error \(O(1/\sqrt m)\) tends to zero. This rules out the criterion for *all* maximizers, not for hypothetical maximizers with unbounded \(I/(d\sqrt m)\).

Let \(S_j\) be the sum of \(j\) independent uniform signs. Take \(n=4h^2\), with \(h\) odd tending to infinity, and \(r=h=\sqrt n/2\). Use
\[
f_n(z)=\operatorname{sgn}(S_n(z)^2-r^2).
\]
Its multilinear polynomial is \(n-r^2+\sum_{i\ne j}X_iX_j\), with the sum over ordered pairs. Turn 6 compiled both `aaBandPoly_admissible` and `aaBandPoly_threshold` for this representation.

**The finite obstruction.** Suppose a restriction leaves \(m\) variables and the fixed signs sum to \(v\). Choose any \(k\) of the \(m\) variables, and allow the approximating affine threshold on them to depend arbitrarily on the other \(m-k\) signs. Write \(U=v+S_{m-k}\). For every \(0<t<r\), its average disagreement \(D\) satisfies
\[
D\ \ge\ \frac12\Pr(|U|\le t)
\min\!\left\{\Pr(|S_k|<r-t),\ \Pr(|S_k|\ge r+t)\right\}. \tag{1}
\]
Indeed, fix an assignment with \(|U|\le t\). On the first event, both \(x\) and its antipode \(-x\) have threshold value \(-1\); on the second, both have value \(+1\). The two affine scores at these points sum to twice the intercept \(b\). If \(b\ge0\), they cannot both give negative labels; if \(b<0\), they cannot both give positive labels. Charging an error to one of the two endpoints and averaging proves (1), including the specified tie convention.

**Why maximizing the restriction does not remove this obstruction** (paper proof). Write \(p_j(a)=\Pr(S_j=a)\). An edge crosses a boundary exactly when the sum excluding its flipped sign, including the fixed shift \(v\), is \(r\) or \(-r\). Thus the restricted score is exactly
\[
\frac I{\sqrt m}=\sqrt m\,[p_{m-1}(r-v)+p_{m-1}(-r-v)]. \tag{2}
\]
For every parity-compatible \(a\),
\[
m p_{m-1}(a)=\mathbb E[S_m\operatorname{sgn}(S_m-a)]\le\sqrt m.
\]
The equality follows by conditioning on all but one sign in each summand; the inequality is Cauchy–Schwarz. In particular **every restriction already satisfies \(I\le2\sqrt m\)**.

For \(m\to\infty\), uniformly in parity-compatible \(a\),
\[
\sqrt m\,p_{m-1}(a)=\sqrt{2/\pi}\,e^{-a^2/(2m)}+o(1).
\]
This follows from Stirling's formula on \(|a|\le L\sqrt m\) for each fixed \(L\); outside that interval, binomial unimodality bounds the mass by the mass at its nearest parity-compatible boundary, and then \(L\to\infty\). The full restriction therefore has score tending to \(2\sqrt{2/\pi}\,e^{-1/8}>1\). A maximizing restriction must have \(m\to\infty\): for bounded \(m\), eventually at most one atom in (2) is reachable, giving score at most \(1\).

Set \(u=r/\sqrt m\ge1/2\), \(s=v/\sqrt m\). Apart from the factor \(\sqrt{2/\pi}\) and uniform \(o(1)\), (2) is
\[
F(u,s)=e^{-(s-u)^2/2}+e^{-(s+u)^2/2}.
\]
For \(u\le1\), using \(\cosh w\le e^{w^2/2}\) gives
\[
F(u,s)\le 2e^{-u^2/2}e^{-(1-u^2)s^2/2}.
\]
For \(u\ge1\), scaling both Gaussian arguments by \(1/u\) gives \(F(u,s)\le F(1,s/u)\le 2e^{-1/2}\). Consequently, attaining at least the full-restriction score \(F(1/2,0)-o(1)\) forces \(u\to1/2\) and then \(s\to0\). **Every sequence of maximizing restrictions has \(m/n\to1\) and \(v/\sqrt n\to0\).**

Now fix \(0<\alpha\le1\) and allow any \(k\ge\alpha m\). In (1) take \(t=\sqrt n/8\). Along any subsequence with \(k/n\to\beta\), one has \(\beta\in[\alpha,1]\). By the central limit theorem, \(S_k/\sqrt n\) tends in distribution to \(\sqrt\beta Z\), and \(U/\sqrt n\) to \(\sqrt{1-\beta}Z\), where \(Z\) is standard normal. For \(\beta=1\) the latter convergence is to zero by the variance bound. Hence, uniformly over these choices of sets and affine approximators,
\[
\liminf D\ \ge\
\frac{\Pr(|Z|\le1/8)}2
\min\!\left\{\Pr(|Z|<3/8),\
              \Pr\!\left(|Z|\ge\frac{5}{8\sqrt\alpha}\right)\right\}>0.
\]
Since \(d=2\), this covers every proposed size \(k=\Omega(m/d^2)\). The asymptotic argument is not Lean-formalized.

**Exact and Lean results.** Turn 9 enumerated every restriction size and attainable shift for \(n=36,100,196,324,484,900,1764\). In each case the unrestricted cube was the unique maximizing \((m,|v|)\). At \(k=n/4\), the certified disagreement lower bounds, rounded **down** in millionths, were respectively \(26853,30263,31427,31986,32308,32658,32905\).

Turn 5 is the complete compiled block for the finite obstruction: `aa_band_obstruction` handles arbitrary shifts, and the following theorem averages over the complement. Its helpers are in that same turn; it does not depend on Turn 1.

```lean
theorem aa_conditional_band_obstruction (k l : ℕ) (r t : ℝ) (hr : 0 ≤ r)
    (b : Cube l → ℝ) (a : Cube l → Fin k → ℝ) :
    aaCount (fun y : Cube l => |aaSum y| ≤ t) *
      min (aaCount (fun x : Cube k => t + |aaSum x| < r))
          (aaCount (fun x : Cube k => r + t ≤ |aaSum x|)) ≤
      2 * ∑ y : Cube l, aaErrors (aaBand (aaSum y) r)
        (fun x => thresholdSign (b y + ∑ i, a y i * cubeCoord x i)) := by
  rw [Finset.mul_sum]
  apply aa_many
  intro y hy
  apply le_trans _ (aa_band_obstruction (aaSum y) r (b y) hr (a y))
  apply min_le_min
  · apply aaCount_mono
    intro x hx
    exact lt_of_le_of_lt (add_le_add_left hy _) hx
  · apply aaCount_mono
    intro x hx
    exact le_trans (add_le_add_right hy _) hx
```

Turn 8 separately compiled the exact second and fourth moments and the finite tail estimates `ab_outer`, `ab_positive`, and `ab_central`. The remaining gap is specific: nothing here forces an approximately affine set **under the additional hypothesis of large \(I/(d\sqrt m)\)**. The band family obstructs an unconditional proof strategy but does not disprove \(P\).
