REPORT:

Neither `answer_P` nor `answer_notP` was proved. The contour transport reproduced the calibration \(N(1/2)-N(1)=4-3=1\). In the new box at heights \(29\) to \(34\), it found exactly two simple ζ zeros, both on the critical line. Their packet discriminant is **strictly positive**, not negative. The contour bounds are external interval certificates; the discriminant criterion itself compiled in Lean.

**Calibration.** Write \(H_a(s)=\zeta(s,a)\), and let \(N(a)\) count its zeros with multiplicity in the rectangle with real range \([-1/2,3/2]\). For heights \([12,27]\), the computation gave boundary \(|H_a|>1/64\) at each listed slice:

| \(a\) | \(1/2\) | \(11/16\) | \(51/64\) | \(1\) |
|---|---:|---:|---:|---:|
| \(N(a)\) | 4 | 3 | 4 | 3 |

The signed face degrees, in order (bottom, right, top, left), were \((0,0,1,0)\), \((-1,0,0,0)\), and \((0,0,1,0)\). Their sums give \(N(a_{\rm low})-N(a_{\rm high})\) in each slab. These are **net** crossings; zero degree alone does not exclude cancelling crossings.

There is an independent explanation for the difference of one. At the endpoints, \(H_1=\zeta\) and \(H_{1/2}=(2^s-1)\zeta(s)\). The extra factor vanishes at \(ikT\), where \(T=2\pi/\log 2\) and \(k\in\mathbb Z\). Since \(9<T<91/10\), exactly \(k=2\) falls in \([12,27]\), and none falls in \([29,34]\). The calibration therefore adds precisely the simple zero \(4\pi i/\log 2\); `hurwitz_half_integer_simple_seed` gives its nonzero Hurwitz derivative. The attempted Lean packaging of both height-band conclusions in turn 7 did **not** compile: `linarith` failed in the \(k=2\) reverse implication. The two needed inequalities follow separately from \(18<2T<91/5\).

**New packet.** For heights \([29,34]\), the counts at \(a=1/2,9/16,5/8,11/16,3/4,55/64,1\) were respectively \(2,1,2,1,2,1,2\), with boundary \(|H_a|>1/256\) at those slices. Here the interval calculation also excluded cancelling crossings. The six crossings below are in increasing parameter order; both interval columns have been multiplied by \(1024\).

| Face | \(1024a\) | \(1024\Re s\) | Change in \(N\) |
|---|---:|---:|---:|
| Top | \([550,554]\) | \([633,637]\) | \(-1\) |
| Bottom | \([601,605]\) | \([460,464]\) | \(+1\) |
| Top | \([674,678]\) | \([370,374]\) | \(-1\) |
| Bottom | \([745,749]\) | \([-164,-160]\) | \(+1\) |
| Top | \([829,833]\) | \([796,800]\) | \(-1\) |
| Bottom | \([934,938]\) | \([758,762]\) | \(+1\) |

The certificates used Euler–Maclaurin with truncation parameters \((N,M)=(12,6)\) and \((16,8)\) for the two rectangles. With \(X=N+a\), the periodic Bernoulli bound gives
\[
 |R_M|\le
 \frac{4|(s)_{2M}|}{(2\pi)^{2M}}\,
 \frac{X^{1-\Re s-2M}}{\Re s+2M-1},
\]
less than \(2^{-10}\) and \(2^{-17}\), respectively. Each accepted contour panel placed one signed component of \(H_a\) above the stated gap after subtracting the remainder bound. Its image thus lies in a specified open half-plane. Adjacent half-planes share the endpoint value, so lifting their central angles computes the winding; the argument principle gives the count since neither box contains the pole.

For the six individual crossings, every parameter-face panel either excluded zero or lay in a listed box with a strict oriented Jacobian sign. The derivative enclosures used \(\partial_aH_a(s)=-sH_a(s+1)\) and Cauchy's bound \(|\partial_s R_M|\le 2\cdot2^{-13}\) from radius-\(1/2\) disks. Thus all possible face zeros were regular. In each slab they had the same local degree on the indicated face, whose total degree had magnitude one, proving uniqueness.

The difference between count transport and moment transport is measurable here. For \(w=-i(s-1/2)-31.5\), summing entry weights minus exit weights over the six boxes gives
\[
 \Delta_{\partial}\sum w\in -15+i[733,757]/1024,\qquad
 \Delta_{\partial}\sum w^2\in
 [-407839,-395671]/1048576+i[-1095,-975]/1024.
\]
These are boundary jumps, **not** endpoint differences: the endpoint multisets agree because \(2^s-1\) has no zero in this box. In particular, although the net count change is zero, the continuous motion between crossings must offset a real first-moment jump of \(-15\).

**ζ endpoint.** Two disjoint rectangles with real half-width \(1/512\) about the critical line each had winding one. Their height intervals were
\[
 [31153/1024,31157/1024],\qquad [8431/256,527/16].
\]
The full count was two, so each rectangle contains one simple zero and there are no others in the box. Reflection \(s\mapsto1-\bar s\) preserves each small rectangle and sends its zero to a zero. Uniqueness therefore fixes each zero under reflection. For \(u=-i(s-1/2)\), both nodes are consequently real and lie in the stated height intervals. With \(p_j=u_1^j+u_2^j\), interval addition and squaring give
\[
 p_1\in[64877,64885]/1024,\qquad
 p_2\in[2107817585,2108336633]/1048576.
\]
More directly, \(2p_2-p_1^2=(u_2-u_1)^2\) lies in
\[
 [6589489,6630625]/1048576.
\]
This rules out this packet as a counterexample. The method remains a local refutation test, but no negative packet or uniform control over unexamined heights was obtained.

**Compiled Lean result.** The following turn-6 block compiled against the supplied library. It proves that a reflected pair of strip zeros with strictly negative discriminant is not merely sufficient for `¬ P`: such a pair exists **if and only if** `¬ P`. It does not assert existence of the pair.

```lean
open scoped ComplexConjugate

noncomputable def hurwitzPacketNode (s : ℂ) : ℂ := -Complex.I * (s - 1 / 2)

noncomputable def hurwitzPacketDisc (s t : ℂ) : ℂ :=
  2 * (hurwitzPacketNode s ^ 2 + hurwitzPacketNode t ^ 2) -
    (hurwitzPacketNode s + hurwitzPacketNode t) ^ 2

theorem hurwitzPacketDisc_re (s t : ℂ) :
    (hurwitzPacketDisc s t).re = (s.im - t.im)^2 - (s.re - t.re)^2 := by
  have h : hurwitzPacketDisc s t = -(s - t)^2 := calc
    _ = Complex.I ^ 2 * (s - t)^2 := by unfold hurwitzPacketDisc hurwitzPacketNode; ring
    _ = _ := by rw [Complex.I_sq]; ring
  rw [h]
  simp only [pow_two, Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.sub_im] <;> ring

theorem hurwitzPacketDisc_pos_iff {s t : ℂ}
    (hs : 1 - conj s = s ∨ 1 - conj s = t)
    (ht : 1 - conj t = t ∨ 1 - conj t = s) :
    0 < (hurwitzPacketDisc s t).re ↔ s.re = 1 / 2 ∧ t.re = 1 / 2 ∧ s ≠ t := by
  rw [hurwitzPacketDisc_re]
  have fixed (v : ℂ) (h : 1 - conj v = v) : v.re = 1 / 2 := by
    have e := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at e
    linarith
  have height (v w : ℂ) (h : 1 - conj v = w) : v.im = w.im := by
    simpa only [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
      using congrArg Complex.im h
  constructor
  · intro h
    have hi : s.im ≠ t.im := by
      intro e
      rw [e, sub_self] at h
      nlinarith only [h, sq_nonneg (s.re - t.re)]
    exact ⟨fixed s (hs.resolve_right (fun e => hi (height s t e))),
      fixed t (ht.resolve_right (fun e => hi (height t s e).symm)),
      fun e => hi (congrArg Complex.im e)⟩
  · rintro ⟨h₁, h₂, hne⟩
    have hi : s.im ≠ t.im := fun e => hne (Complex.ext (h₁.trans h₂.symm) e)
    have hdiff : s.im - t.im ≠ 0 := sub_ne_zero.mpr hi
    simpa [h₁, h₂] using (sq_pos_of_ne_zero hdiff)

theorem notP_iff_hurwitz_negative_packet :
    ¬ P ↔ ∃ s t : ℂ, 0 < s.re ∧ s.re < 1 ∧ 0 < t.re ∧ t.re < 1 ∧
      riemannZeta s = 0 ∧ riemannZeta t = 0 ∧ t = 1 - conj s ∧
      (hurwitzPacketDisc s t).re < 0 := by
  have nontriv {v : ℂ} (h : 0 < v.re) : ¬ ∃ n : ℕ, v = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re, Complex.add_re] at h <;>
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have not_one {v : ℂ} (h : v.re < 1) : v ≠ 1 := by
    rintro rfl
    simpa using h
  constructor
  · intro hn
    obtain ⟨s, hl, hu, hz⟩ := counterexample_in_right_strip.mp hn
    have hsl : 0 < s.re := by linarith
    let t := 1 - conj s
    have hr : t.re = 1 - s.re := by simp [t, Complex.sub_re]
    have hi : t.im = s.im := by simp [t, Complex.sub_im]
    have href := reflect_nontrivial_zero hz (nontriv hsl) (not_one hu)
    have hconj : riemannZeta (conj (1 - s)) = 0 := by
      rw [riemannZeta_conj, href, map_zero]
    have ht : riemannZeta t = 0 := by simpa only [t, map_sub, map_one] using hconj
    refine ⟨s, t, hsl, hu, by linarith only [hr, hu], by linarith only [hr, hsl],
      hz, ht, rfl, ?_⟩
    rw [hurwitzPacketDisc_re, hi, hr, sub_self]
    have hp : 0 < s.re - (1 - s.re) := by linarith
    nlinarith only [sq_pos_of_pos hp]
  · rintro ⟨s, t, hsl, hsu, htl, htu, hz, hw, _, hd⟩ hP
    rw [hurwitzPacketDisc_re, hP s hz (nontriv hsl) (not_one hsu),
      hP t hw (nontriv htl) (not_one htu)] at hd
    nlinarith only [hd, sq_nonneg (s.im - t.im)]
```
