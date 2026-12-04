```lean
namespace LittlewoodRectangle

open MeasureTheory

noncomputable section

-- Log modulus of a linear zero factor, and its argument on a horizontal
-- edge. The two horizontal branches agree with continuation from the right.
def logRadius (x y : ℝ) : ℝ := Real.log (x^2 + y^2) / 2

def edgeArg (x y : ℝ) : ℝ :=
  (if 0 < y then Real.pi / 2 else -(Real.pi / 2)) - Real.arctan (x / y)

private def vert (x y : ℝ) : ℝ :=
  x * Real.arctan (y / x) + y * (logRadius x y - 1)

private def horiz (x y : ℝ) : ℝ :=
  x * edgeArg x y + y * (logRadius x y - 1)

private theorem vert_deriv {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    HasDerivAt (vert x) (logRadius x y) y := by
  have hq : HasDerivAt (fun t : ℝ => x^2 + t^2) (2*y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x^2)
  have hn : 0 < x^2 + y^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have he : 1 + (y/x)^2 = (x^2 + y^2) / x^2 := by
    field_simp [hx] <;> ring
  have ha := (Real.hasDerivAt_arctan (y/x)).comp y ((hasDerivAt_id y).div_const x)
  have hd := (ha.const_mul x).add
    ((hasDerivAt_id y).mul ((((hq.log hn.ne').div_const 2).sub_const 1)))
  convert hd using 1 <;> first | rfl | (dsimp [vert, logRadius]; simp only [he]; field_simp [hx, hn.ne'] <;> ring)

private theorem horiz_deriv {y : ℝ} (hy : y ≠ 0) (x : ℝ) :
    HasDerivAt (fun t => horiz t y) (edgeArg x y) x := by
  have hq : HasDerivAt (fun t : ℝ => t^2 + y^2) (2*x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y^2)
  have hn : 0 < x^2 + y^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  have he : 1 + (x/y)^2 = (x^2 + y^2) / y^2 := by
    field_simp [hy] <;> ring
  have ha := (Real.hasDerivAt_arctan (x/y)).comp x ((hasDerivAt_id x).div_const y)
  have hp := (hasDerivAt_const x
    (if 0 < y then Real.pi / 2 else -(Real.pi / 2))).sub ha
  have hd := ((hasDerivAt_id x).mul hp).add
    (((((hq.log hn.ne').div_const 2).sub_const 1)).const_mul y)
  convert hd using 1 <;> first | rfl | (dsimp [horiz, edgeArg, logRadius]; simp only [he]; field_simp [hy, hn.ne'] <;> ring)

private theorem corner {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    horiz x y - vert x y =
      if x < 0 then x * (if 0 < y then Real.pi else -Real.pi) else 0 := by
  have hi : (y/x)⁻¹ = x/y := by simp
  have hp {t : ℝ} (ht : 0 < t) :
      Real.arctan t⁻¹ = Real.pi / 2 - Real.arctan t := by
    first | exact Real.arctan_inv_of_pos ht | exact?
  have hpos (h : 0 < y/x) :
      Real.arctan (x/y) = Real.pi/2 - Real.arctan (y/x) := by
    simpa only [hi] using hp h
  have hneg (h : y/x < 0) :
      Real.arctan (x/y) = -(Real.pi/2) - Real.arctan (y/x) := by
    have hh := hp (neg_pos.mpr h)
    rw [inv_neg, hi, Real.arctan_neg, Real.arctan_neg] at hh
    linarith only [hh]
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with k | k
  · simp [horiz, vert, edgeArg, h, not_lt.mpr k.le, hpos (div_pos_of_neg_of_neg k h)] <;> ring
  · simp [horiz, vert, edgeArg, h, k, hneg (div_neg_of_pos_of_neg k h)] <;> ring
  · simp [horiz, vert, edgeArg, not_lt.mpr h.le, not_lt.mpr k.le,
      hneg (div_neg_of_neg_of_pos k h)] <;> ring
  · simp [horiz, vert, edgeArg, not_lt.mpr h.le, k, hpos (div_pos k h)] <;> ring

private theorem sum_deriv {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (d : ι → ℝ) (x : ℝ) (hf : ∀ i, HasDerivAt (f i) (d i) x) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, d i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

/-- Littlewood's rectangle identity in factored boundary-data form.
`β, γ` list interior zeros with repetitions for multiplicity. `L` is the
boundary log modulus and `A` the horizontal-edge phase. For a holomorphic
factorization, `P` is the imaginary part of a primitive of the logarithm of
the zero-free factor: its vertical derivative is the remaining log modulus,
and its horizontal derivative is the remaining phase. -/
theorem weighted_zero_identity {ι : Type*} [Fintype ι] (β γ : ι → ℝ)
    {l r a b : ℝ} (hβ : ∀ i, l < β i ∧ β i < r) (hγ : ∀ i, a < γ i ∧ γ i < b)
    (L A P : ℝ → ℝ → ℝ)
    (hv : ∀ x, x = l ∨ x = r → ∀ y ∈ Set.uIcc a b,
      HasDerivAt (P x) (L x y - ∑ i, logRadius (x - β i) (y - γ i)) y)
    (hh : ∀ y, y = a ∨ y = b → ∀ x ∈ Set.uIcc l r,
      HasDerivAt (fun t => P t y) (A x y - ∑ i, edgeArg (x - β i) (y - γ i)) x)
    (hL : IntervalIntegrable (fun y => L l y - L r y) volume a b)
    (hA : IntervalIntegrable (fun x => A x b - A x a) volume l r) :
    (∫ y in a..b, L l y - L r y) + (∫ x in l..r, A x b - A x a) =
      2 * Real.pi * ∑ i, (β i - l) := by
  classical
  let V := fun x y => P x y + ∑ i, vert (x - β i) (y - γ i)
  let H := fun x y => P x y + ∑ i, horiz (x - β i) (y - γ i)
  have nx {x : ℝ} (hx : x = l ∨ x = r) (i : ι) : x - β i ≠ 0 := by
    rcases hx with h | h
    · exact sub_ne_zero.mpr (h ▸ (hβ i).1.ne)
    · exact sub_ne_zero.mpr (h ▸ (hβ i).2.ne')
  have ny {y : ℝ} (hy : y = a ∨ y = b) (i : ι) : y - γ i ≠ 0 := by
    rcases hy with h | h
    · exact sub_ne_zero.mpr (h ▸ (hγ i).1.ne)
    · exact sub_ne_zero.mpr (h ▸ (hγ i).2.ne')
  have dv (x : ℝ) (hx : x = l ∨ x = r) (y : ℝ) (hy : y ∈ Set.uIcc a b) :
      HasDerivAt (V x) (L x y) y := by
    have hd (i : ι) : HasDerivAt (fun t => vert (x - β i) (t - γ i))
        (logRadius (x - β i) (y - γ i)) y := by
      simpa [Function.comp_def] using
        (vert_deriv (nx hx i) (y - γ i)).comp y ((hasDerivAt_id y).sub_const (γ i))
    simpa only [sub_add_cancel] using
      (hv x hx y hy).add (sum_deriv Finset.univ _ _ y hd)
  have dh (y : ℝ) (hy : y = a ∨ y = b) (x : ℝ) (hx : x ∈ Set.uIcc l r) :
      HasDerivAt (fun t => H t y) (A x y) x := by
    have hd (i : ι) : HasDerivAt (fun t => horiz (t - β i) (y - γ i))
        (edgeArg (x - β i) (y - γ i)) x := by
      simpa [Function.comp_def] using
        (horiz_deriv (ny hy i) (x - β i)).comp x ((hasDerivAt_id x).sub_const (β i))
    simpa only [sub_add_cancel] using
      (hh y hy x hx).add (sum_deriv Finset.univ _ _ x hd)
  have iv : (∫ y in a..b, L l y - L r y) =
      (V l b - V r b) - (V l a - V r a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => (dv l (Or.inl rfl) y hy).sub (dv r (Or.inr rfl) y hy)) hL
  have ih : (∫ x in l..r, A x b - A x a) =
      (H r b - H r a) - (H l b - H l a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (dh b (Or.inr rfl) x hx).sub (dh a (Or.inl rfl) x hx)) hA
  have hc (x y : ℝ) (hx : x = l ∨ x = r) (hy : y = a ∨ y = b) :
      H x y - V x y = ∑ i, if x - β i < 0 then
        (x - β i) * (if 0 < y - γ i then Real.pi else -Real.pi) else 0 := by
    calc
      _ = (∑ i, horiz (x - β i) (y - γ i)) - ∑ i, vert (x - β i) (y - γ i) := by
        dsimp [H, V]; ring
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => corner (nx hx i) (ny hy i)
  have right (y : ℝ) (hy : y = a ∨ y = b) : H r y - V r y = 0 := by
    rw [hc r y (Or.inr rfl) hy]
    exact Finset.sum_eq_zero fun i _ => if_neg (not_lt.mpr (sub_nonneg.mpr (hβ i).2.le))
  have topLeft : H l b - V l b = -Real.pi * ∑ i, (β i - l) := by
    rw [hc l b (Or.inl rfl) (Or.inr rfl), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_pos (sub_neg.mpr (hβ i).1), if_pos (sub_pos.mpr (hγ i).2)]
    ring
  have botLeft : H l a - V l a = Real.pi * ∑ i, (β i - l) := by
    rw [hc l a (Or.inl rfl) (Or.inl rfl), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_pos (sub_neg.mpr (hβ i).1), if_neg (not_lt.mpr (sub_nonpos.mpr (hγ i).1.le))]
    ring
  rw [iv, ih]
  linarith only [right b (Or.inr rfl), right a (Or.inl rfl), topLeft, botLeft]

end

end LittlewoodRectangle
```
