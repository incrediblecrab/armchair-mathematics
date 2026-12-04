```lean
namespace BinaryMask

noncomputable def hinge (r y : ℝ) := max (y - r) 0
noncomputable def mid (r : ℝ) := (1-r)^2 / 2
noncomputable def slope (r : ℝ) := (1-r)^2 * (1+2*r)

theorem affine_square_integral (a b p q : ℝ) :
    (∫ y in a..b, (p+q*y)^2) =
      p^2*(b-a) + p*q*(b^2-a^2) + q^2*(b^3-a^3)/3 := by
  let F := fun y : ℝ => p^2*y + (p*q)*y^2 + q^2*y^3/3
  have hd (y : ℝ) : HasDerivAt F ((p+q*y)^2) y := by
    convert ((((hasDerivAt_id y).const_mul (p^2)).add
      (((hasDerivAt_id y).pow 2).const_mul (p*q))).add
      ((((hasDerivAt_id y).pow 3).const_mul (q^2)).div_const 3)) using 1 <;>
      (try funext x) <;> simp [F, Pi.add_apply] <;> ring
  calc
    _ = F b - F a := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hd y)
      ((by fun_prop : Continuous (fun y : ℝ => (p+q*y)^2)).intervalIntegrable _ _)
    _ = _ := by dsimp [F]; ring

theorem hinge_fit {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (v s : ℝ) :
    (∫ y in (0:ℝ)..1, (hinge r y - (v+s*(y-1/2)))^2) =
      r^3*(1-r)^3/3 + (mid r-v)^2 + (slope r-s)^2/12 := by
  let f := fun y : ℝ => (hinge r y - (v+s*(y-1/2)))^2
  have hf : Continuous f := by dsimp [f, hinge]; fun_prop
  have hl : (∫ y in (0:ℝ)..r, f y) =
      ∫ y in (0:ℝ)..r, ((s/2-v)+(-s)*y)^2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le h0] at hy
    dsimp only [f, hinge]
    rw [max_eq_right (sub_nonpos.mpr hy.2)]
    ring
  have hr : (∫ y in r..(1:ℝ), f y) =
      ∫ y in r..(1:ℝ), ((s/2-v-r)+(1-s)*y)^2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le h1] at hy
    dsimp only [f, hinge]
    rw [max_eq_left (sub_nonneg.mpr hy.1)]
    ring
  change (∫ y in (0:ℝ)..1, f y) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 r) (hf.intervalIntegrable r 1), hl, hr,
    affine_square_integral, affine_square_integral]
  unfold mid slope
  ring

noncomputable def evenWeight (r : ℝ) := r^2*(3-2*r)
noncomputable def oddWeight (r : ℝ) := r^2*(1-r)

theorem mirror_jump (r a b : ℝ) :
    let lm := a * mid r
    let ls := a * slope r
    let rm := a * (3/2-r) + b * mid (1-r)
    let rs := a + b * slope (1-r)
    (rm-rs/2) - (lm+ls/2) = (a-b)*oddWeight r ∧
      rs-ls = (a+b)*evenWeight r := by
  dsimp [mid, slope, evenWeight, oddWeight]
  constructor <;> ring

theorem detail_from_masks (h oddSum evenSum : ℝ) :
    (2*h)*(h*oddSum)^2/16 + (2*h)^3*evenSum^2/192 =
      (2*h)^3/192 * (3*oddSum^2 + evenSum^2) := by ring

theorem mirror_kernel_nonneg {r t : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ evenWeight r * evenWeight t - 3 * oddWeight r * oddWeight t := by
  calc
    0 ≤ r^3 * t^2 * (3-2*t) + 3 * r^2 * (1-r) * t^2 * (2-t) := by
      have h₁ : 0 ≤ 3-2*t := by linarith
      have h₂ : 0 ≤ 2-t := by linarith
      have h₃ := sub_nonneg.mpr hr'
      positivity
    _ = _ := by unfold evenWeight oddWeight; ring

theorem diagonal_le_weight {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    evenWeight r ^ 2 + 3 * oddWeight r ^ 2 ≤ evenWeight r := by
  have he : evenWeight r - (evenWeight r ^ 2 + 3 * oddWeight r ^ 2) =
      r^2*(1-r)^3*(3+7*r) := by unfold evenWeight oddWeight; ring
  have h₁ := sub_nonneg.mpr hr'
  have h : 0 ≤ r^2*(1-r)^3*(3+7*r) := by positivity
  linarith only [he, h]

theorem even_mass (h : ℕ) (hh : 0 < h) :
    1 + 2 * ∑ k ∈ Finset.range h, evenWeight ((k : ℝ) / h) = (h : ℝ) := by
  let S (x : ℝ) := x*(x-1)*(2*x-1)*(h : ℝ)/2 - x^2*(x-1)^2/2
  have hs (m : ℕ) :
      (∑ k ∈ Finset.range m, (k : ℝ)^2*(3*(h : ℝ)-2*k)) = S m := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      dsimp [S]
      ring
  have hne : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hw (k : ℕ) : evenWeight ((k : ℝ)/h) =
      ((k : ℝ)^2*(3*(h : ℝ)-2*k))/(h : ℝ)^3 := by
    unfold evenWeight
    field_simp [hne] <;> ring
  simp_rw [hw]
  rw [← Finset.sum_div, hs]
  dsimp [S]
  field_simp [hne] <;> ring

end BinaryMask
```
