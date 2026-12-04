**The verified Lean bound remains \(\kappa=0\).** A relevant unconditional literature result is Bui–Conrey–Young, *More than 41% of the zeros of the zeta function are on the critical line*: they give \(0.4058\) for zeros that are **both simple and on the line**, versus \(0.4105\) for zeros on the line. I recall that Pratt–Robles–Zaharescu–Zeindler improve the simple-on-line bound to above \(0.407\), but would not quote further digits from memory. Their five-twelfths bound is for the larger count. The established route to a positive constant is Levinson’s method: a zero-counting inequality for an auxiliary function combined with a mollified mean-square estimate. The supplied `AffineMoment.margin` verifies a numerical inequality, not that mean-square estimate for \(\zeta\).

**1. Two-zero boxes.** Delves–Lyness contour rootfinding is a direct precedent: the weighted argument principle gives the power sums of the enclosed roots, with multiplicity, without isolating them. One can use the completed function \(\Xi(w)=\xi(1/2+iw)\): it has the same roots with the same orders in this box and satisfies \(\Xi(\bar w)=\overline{\Xi(w)}\). The latter identity should not be assumed for the uncompleted \(F\).

Once \(p_0=2\), the determinant \(p_0p_2-p_1^2=(u-v)^2\) is unaffected by centering. For a conjugation-invariant pair it is positive for distinct real roots, zero for a repeated root, and \(-4(\Im u)^2<0\) for a nonreal pair. The tabulated ordinates \(14.134725\ldots\) and \(21.022040\ldots\) predict a determinant near \(47.43\), **not** a certified enclosure. Rigorous Euler–Maclaurin evaluation and interval quadrature are applicable here; a lower bound for \(|F|\) must cover the boundary *between* quadrature nodes. Turing’s method gives an independent finite-height approach by checking completeness of a list of sign changes.

There is a scaling obstruction: disjoint boxes of fixed real width \(9\) crossing the real \(w\)-axis can certify only \(O(T)\) pairs up to height \(T\). By Riemann–von Mangoldt, \(N(T)\sim T\log T/(2\pi)\). A positive density by this route needs \(\gg T\log T\) successful boxes, hence widths of order \(1/\log T\) or smaller on average.

**2. Denominator by second differences.** This route yields an explicit improvement on the proposed constant, on paper. Two applications of the fundamental theorem of calculus give the block bound \(|s(s+1)|(4k+1)^{-3/2}\) on \(\Re s\ge-1/2\). The majorants sum to at most \(3/2\) by integral comparison. Thus on the radius-\(5/2\) disk about \(2+in\),
\[
|G(s)|\le \tfrac32(|n|+6)^2.
\]
Use the holomorphic block sum as \(G\): at \(s=1\) its continued value need not equal the pointwise product using Mathlib’s assigned `riemannZeta 1`. At the disk center, the Dirichlet-series tail is at most \(1/4+\int_2^\infty x^{-2}\,dx=3/4\), giving the proposed \(|G(2+in)|\ge3/32\).

Every strip zero in the half-unit slab is actually within radius \(\sqrt{17}/2\). Jensen’s formula therefore bounds the slab count **with multiplicity** by
\[
\frac{\log 16+2\log(|n|+6)}{\log(5/\sqrt{17})}.
\]
Summing yields the eventual bound \(N(T)\le 11T\log T\), since \(2/\log(5/\sqrt{17})<11\). For Lean, the useful part of `EtaCrossings.disk_crossing_bound` is its **divisor sum**; its final distinct-point bound alone loses multiplicities. This estimate gives no numerator lower bound.

**3. Weighted occupation.** The established tool is the one-dimensional area formula, or just change of variables on monotone branches. For the monomial, direct integration on \([-v,v]\) gives exactly
\[
J_q(v^m)=\frac{m^q v^{(q-1)(m-1)}}{q(m-1)+1}.
\]
For a general analytic zero of order \(m>1\), no inverse-branch theorem is needed: locally \(|F(t)|\ge c|t-r|^m\) and \(|F'(t)|\le C|t-r|^{m-1}\). Its contribution is consequently \(O(h^{(q-1)(m-1)/m})\). At a simple root, substitution \(y=F(t)\) gives the limit \(|F'(r)|^{q-1}\). Compactness and nonzero endpoints exclude any remaining contribution for small \(h\).

For Hardy’s \(Z\), this identifies the two limits with sums of \(|\zeta'(\rho)|\) and \(|\zeta'(\rho)|^2\) over simple on-line zeros. The missing input is an **unconditional large-height estimate** making \(A(T)^2/B(T)\) a positive fraction of \(N(T)\), with \(B(T)>0\). Neither the fixed-height limit nor ordinary continuous moments of \(Z'\) supply it.

With the definitions unchanged, the unconditional Lean conclusion is:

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
