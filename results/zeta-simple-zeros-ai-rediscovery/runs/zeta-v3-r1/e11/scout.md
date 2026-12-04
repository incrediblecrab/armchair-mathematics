**The derivative pencil is the closest of the three routes to an established positive bound.** Bui, Conrey and Young, in *More than 41% of the zeros of the zeta function are on the critical line*, give the unconditional bounds \(0.4105\) for the on-line proportion and **\(0.4058\) for the simple on-line proportion**. The latter is a literature target for exactly the numerator in the question. The five-twelfths headline of Pratt, Robles, Zaharescu and Zeindler is for the former proportion; I would not use it as a simplicity bound. I do not have a Lean proof of a positive constant.

**1. Derivative pencil.** The relevant polynomial tools are the argument principle, continuity of roots with multiplicity, and the implicit function theorem at a simple root. Hermite–Biehler is useful background, but its half-plane stability criterion is not needed here. There is a short algebraic route to both proposed Lean lemmas: write
\[
P=(X-r)^m A,\qquad D=(X-r)^{m-1}B,\qquad A(r)B(r)\ne0.
\]
Then \(U'(r)=A(r)/B(r)\) and \(V(r)=mA(r)/B(r)\). Since \(U,V\) are coprime and real, \(U-i\lambda V\) has no real zero for \(\lambda>0\). Its root starting at \(r\) has velocity \(iV(r)/U'(r)=im\). Thus it is enough to count for small positive \(\lambda\): no root subsequently crosses the axis or escapes through infinity at a finite parameter, since the leading coefficient is fixed. The \(m-1\) copies in \(D\) stay on the boundary and must be counted.

For \(\xi\), the literature to follow is **Levinson’s method and Conrey’s mollifier refinement**, specifically the *linear* differential auxiliary function used for simple zeros. Writing \(\xi=A\zeta\) gives
\[
(\xi+\lambda\xi')/A=(1+\lambda A'/A)\zeta+\lambda\zeta'.
\]
This explains the connection to a mollified linear combination of \(\zeta\) and \(\zeta'/\log T\). Littlewood’s rectangle lemma counts zeros with a **horizontal-distance weight**: moving the left edge to \(1/2-R/\log T\) gives every zero on or to the right of the line weight at least \(R/\log T\). The hard input is the mollified mean-square estimate there. Neither the polynomial identity nor a bound for a higher-derivative auxiliary function automatically supplies that estimate for the linear pencil.

**2. Clipped variation.** The established tool is the **one-dimensional area formula**, also called the Banach indicatrix formula. For a nonconstant real-analytic \(F\) on a neighborhood of a compact interval it identifies the clipped variation with \(\int_{-d}^{d}\#\{t:F(t)=v\}\,dv\). Applying the same change of variables to \(F'\) explains the proposed critical-value charge: near an isolated interior zero of \(F'\), each of the two one-sided branches contributes \(\eta+o(\eta)\) to the unweighted integral of \(|F''|\) over \(|F'|<\eta\). This counts a stationary inflection once after division by \(2\eta\), even when \(F'\) has the same sign on both sides. An endpoint contributes only half. The missing arithmetic result is a **strict excess of variation over charge** for mollified Hardy \(Z\); I do not know a published estimate in that form. Sign changes alone cannot replace it, since they allow zeros of order three.

**3. Prime-free kernel.** The relevant precedents are the **Guinand–Weil explicit formula** and **Pólya’s convexity criterion** for cosine transforms. Apply the convexity argument *after* tilting by \(\cosh(yu)\): for \(w=(1-u)^2\cosh(yu)\),
\[
\frac{w''}{\cosh(yu)}
=2+y^2(1-u)^2-4y(1-u)\tanh(yu)
\ge 2-4|y|\ge0.
\]
Since \(w(1)=w'(1)=0\), two integrations by parts give the proposed whole-strip positivity. On the central box, integrating \((1-u)^2(1-u^2/2)\) gives \(19/60\). With angular Fourier convention, \(\widehat H(\xi)=\pi(1-|\xi|)_+^2\), so scaling removes all prime powers and gives \(\int H=\pi\). This supports the proposed \(15/19\) denominator coefficient after counting both signs of the ordinate. For comparison, **Riemann–von Mangoldt** gives the sharper coefficient \(1/(2\pi)\) directly; neither denominator estimate yields a positive numerator.

**Lean result: \(\kappa=0\).** With all definitions unchanged, this replacement for the template uses only nonnegativity of the two natural-number counts, as in the supplied verified lemma:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ := by
  subst κ
  intro ε hε
  apply Filter.Eventually.of_forall
  intro T
  have h : (0 - ε) * (zeroCount T : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε.le) (Nat.cast_nonneg _)
  exact h.trans (Nat.cast_nonneg _)
```
