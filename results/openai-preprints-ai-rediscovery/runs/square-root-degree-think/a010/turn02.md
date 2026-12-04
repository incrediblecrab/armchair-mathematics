```lean
namespace TernarySwing

/-- An integer-valued affine score cannot exceed `K+1` if it is obtained
from a ternary function by adding its unnormalized cube Laplacian to `K*g`.
The budget bounds the total possible score drop over distinct directions. -/
private theorem walk_bound {α ι : Type*} [Fintype ι]
    (T : ι → α → α) (inv : ∀ i y, T i (T i y) = y)
    (g H : α → ℤ) (K : ℤ) (hK : 0 < K)
    (range_g : ∀ y, -1 ≤ g y ∧ g y ≤ 1)
    (model : ∀ y, H y = K * g y + ∑ i, (g (T i y) - g y))
    (x : α) (b : ι → ℤ) (hb : ∀ i, 0 ≤ b i)
    (step : ∀ i y, H y - H (T i y) ≤ b i)
    (budget : ∑ i, b i ≤ 2 * H x) :
    H x ≤ K + 1 := by
  classical
  have top (y : α) (hy : g y = 1) : H y ≤ K := by
    have hs := Finset.sum_nonpos (s := Finset.univ)
      (fun i _ => sub_nonpos.mpr (range_g (T i y)).2)
    rw [model y, hy, mul_one]
    linarith only [hs]
  have edge (i : ι) (y : α) (hy : g (T i y) = 1) :
      H (T i y) ≤ K + (g y - 1) := by
    rw [model, hy, mul_one]
    apply add_le_add_left
    calc
      _ ≤ ∑ j : ι, if j = i then g y - 1 else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases he : j = i
        · subst j; simp [inv]
        · simpa [he] using sub_nonpos.mpr (range_g (T j (T i y))).2
      _ = _ := by simp
  by_contra! hw
  have big : K + 2 ≤ H x := by omega
  have hn : g x ≠ 1 := fun h => by have := top x h; omega
  by_cases hx : g x = 0
  · have each (i : ι) : 3 * g (T i x) ≤ b i := by
      by_cases hy : g (T i x) = 1
      · have ht := edge i x hy
        have hd := step i x
        omega
      · have hr := range_g (T i x)
        have := hb i
        omega
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
    rw [← Finset.mul_sum] at hs
    have eqn := model x
    simp only [hx, mul_zero, sub_zero, zero_add] at eqn
    omega
  · have gx : g x = -1 := by have := range_g x; omega
    have zero_neighbor (i : ι) (hy : g (T i x) = 0) : 2 ≤ b i := by
      by_contra! hsmall
      let y := T i x
      have gy : g y = 0 := hy
      have back : g (T i y) = -1 := by simp [y, inv, gx]
      have hd : H x - H y ≤ b i := step i x
      have charge (j : ι) :
          2 * g (T j y) + (if j = i then b i + 2 else 0) ≤ b j := by
        by_cases hji : j = i
        · subst j; simp [back]
        · rw [if_neg hji, add_zero]
          by_cases htop : g (T j y) = 1
          · have ht := edge j y htop
            have hh := step j y
            omega
          · have hr := range_g (T j y)
            have := hb j
            omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => charge j)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at hs
      have eqn := model y
      simp only [gy, mul_zero, sub_zero, zero_add] at eqn
      omega
    have each (i : ι) : 2 * (g (T i x) - g x) ≤ b i := by
      rcases eq_or_ne (g (T i x)) 1 with hp | hp
      · have ht := edge i x hp
        have hd := step i x
        omega
      · rcases eq_or_ne (g (T i x)) 0 with hz | hz
        · have := zero_neighbor i hz
          omega
        · have := range_g (T i x)
          have := hb i
          omega
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
    rw [← Finset.mul_sum] at hs
    have eqn := model x
    rw [show K * g x = -K by rw [gx]; ring] at eqn
    omega

private theorem inversion {n : ℕ} (f : Cube (Fin n) → ℝ) (x : Cube (Fin n)) :
    (∑ S : Finset (Fin n), fourierCoeff f S * character S x) = f x := by
  classical
  have hu : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext; simp
  have ker (y : Cube (Fin n)) :
      (∑ S : Finset (Fin n), character S y * character S x) =
        if y = x then (Fintype.card (Cube (Fin n)) : ℝ) else 0 := by
    calc
      _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∏ i ∈ S, sign (y i) * sign (x i) := by
            simp only [hu, character, Finset.prod_mul_distrib]
      _ = ∏ i : Fin n, (1 + sign (y i) * sign (x i)) := (Finset.prod_one_add _).symm
      _ = _ := by
        by_cases h : y = x
        · subst y
          simp [pack_sign_sq, Cube, Fintype.card_pi] <;> norm_num
        · rw [if_neg h]
          obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! hn
            exact h (funext hn)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  let c : ℝ := (Fintype.card (Cube (Fin n)) : ℝ)⁻¹
  have ht (S : Finset (Fin n)) : fourierCoeff f S * character S x =
      c * ∑ y, f y * (character S y * character S x) := by
    rw [coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
    change (c * ∑ y, f y * character S y) * character S x = _
    rw [mul_assoc, Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [ht]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ker]
  simp [mul_ite, c, mul_comm, mul_left_comm, mul_assoc]

/-- Even Fourier levels are unrestricted. If the only possible nonlinear
odd level is `k`, the absolute singleton sum is at most `(2k+1)/(2k-2)`. -/
theorem one_odd_layer_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (k : ℕ) (hk : 2 ≤ k)
    (levels : ∀ S : Finset (Fin n), Odd S.card → 2 ≤ S.card →
      fourierCoeff f S ≠ 0 → S.card = k) :
    (2 * ((k : ℝ) - 1)) * (∑ i, |fourierCoeff f {i}|) ≤ 2 * (k : ℝ) + 1 := by
  classical
  let rev (x : Cube (Fin n)) : Cube (Fin n) := fun i => !(x i)
  let g (x : Cube (Fin n)) : ℤ :=
    if f x = f (rev x) then 0 else if f x = 1 then 1 else -1
  have gr (x : Cube (Fin n)) : -1 ≤ g x ∧ g x ≤ 1 := by
    dsimp only [g]
    split_ifs <;> omega
  have gv (x : Cube (Fin n)) : (g x : ℝ) = (f x - f (rev x)) / 2 := by
    rcases hf x with h | h <;> rcases hf (rev x) with t | t <;> norm_num [g, h, t]
  have flip_sign (b : Bool) : sign (!b) = sign true * sign b := by
    cases b <;> norm_num [sign]
  have flip_char (S : Finset (Fin n)) (x : Cube (Fin n)) :
      character S (rev x) = (if Even S.card then 1 else sign true) * character S x := by
    simp only [rev, character, flip_sign, Finset.prod_mul_distrib, Finset.prod_const,
      pack_sign_pow]
  let a (S : Finset (Fin n)) : ℝ := if Even S.card then 0 else fourierCoeff f S
  have expand (x : Cube (Fin n)) : (g x : ℝ) = ∑ S, a S * character S x := by
    rw [gv, ← inversion f x, ← inversion f (rev x), ← Finset.sum_sub_distrib,
      div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    rw [flip_char]
    by_cases he : Even S.card <;> simp [a, he, sign] <;> ring
  let H (x : Cube (Fin n)) : ℤ :=
    (2 * (k : ℤ)) * g x + ∑ i, (g (cutToggle i x) - g x)
  let A (i : Fin n) : ℝ := (2 * ((k : ℝ) - 1)) * fourierCoeff f {i}
  have form (x : Cube (Fin n)) : (H x : ℝ) = ∑ i, A i * sign (x i) := by
    have lap (S : Finset (Fin n)) :
        (∑ i, (a S * character S (cutToggle i x) - a S * character S x)) =
          -(a S * (2 * (S.card : ℝ) * character S x)) := by
      rw [← q4_char_laplacian, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have trim (S : Finset (Fin n)) :
        (2 * (k : ℝ)) * (a S * character S x) +
            -(a S * (2 * (S.card : ℝ) * character S x)) =
          ∑ i : Fin n, if S = {i} then A i * sign (x i) else 0 := by
      by_cases hs : ∃ i, S = {i}
      · obtain ⟨i, rfl⟩ := hs
        simp [a, A, character] <;> ring
      · have hn (i : Fin n) : S ≠ {i} := fun h => hs ⟨i, h⟩
        simp only [if_neg (hn _), Finset.sum_const_zero]
        by_cases he : Even S.card
        · simp [a, he]
        · by_cases hz : fourierCoeff f S = 0
          · simp [a, hz]
          · have ho := (Nat.even_or_odd S.card).resolve_left he
            have h₀ : S.card ≠ 0 := by intro h; exact he (h ▸ Even.zero)
            have h₁ : S.card ≠ 1 := fun h => hs (Finset.card_eq_one.mp h)
            have hcard := levels S ho (by omega) hz
            rw [hcard]
            ring
    simp only [H, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Int.cast_sum, Int.cast_sub]
    simp_rw [expand, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i (S : Finset (Fin n)) =>
      a S * character S (cutToggle i x) - a S * character S x)]
    simp_rw [lap]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [trim]
    rw [Finset.sum_comm]
    simp
  let x : Cube (Fin n) := fun i => decide (A i < 0)
  have align (i : Fin n) : A i * sign (x i) = |A i| := by
    by_cases h : A i < 0
    · simp [x, sign, h, abs_of_neg h]
    · simp [x, sign, h, abs_of_nonneg (le_of_not_gt h)]
  have diff (i : Fin n) (y : Cube (Fin n)) :
      ((H y - H (cutToggle i y) : ℤ) : ℝ) = 2 * (A i * sign (y i)) := by
    rw [Int.cast_sub, form, form, ← Finset.sum_sub_distrib]
    have pt (j : Fin n) :
        A j * sign (y j) - A j * sign (cutToggle i y j) =
          if i = j then 2 * (A j * sign (y j)) else 0 := by
      rw [cut_toggle_sign]
      by_cases h : i = j <;> simp [h] <;> ring
    simp [pt]
  let b (i : Fin n) := H x - H (cutToggle i x)
  have br (i : Fin n) : (b i : ℝ) = 2 * |A i| := by
    rw [show b i = _ from rfl, diff, align]
  have hb (i : Fin n) : 0 ≤ b i := by
    exact_mod_cast (show (0 : ℝ) ≤ (b i : ℝ) by rw [br]; positivity)
  have step (i : Fin n) (y : Cube (Fin n)) : H y - H (cutToggle i y) ≤ b i := by
    have hh : ((H y - H (cutToggle i y) : ℤ) : ℝ) ≤ (b i : ℝ) := by
      rw [diff, br]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      cases h : y i <;> simp [sign, le_abs_self, neg_le_abs]
    exact_mod_cast hh
  have budget : ∑ i, b i ≤ 2 * H x := by
    have hr : (∑ i, (b i : ℝ)) = 2 * (H x : ℝ) := by
      simp only [br, form, align, Finset.mul_sum]
    exact le_of_eq (by exact_mod_cast hr)
  have hm := walk_bound (fun i y => cutToggle i y) (fun i y => (cutToggle i).left_inv y)
    g H (2 * (k : ℤ)) (by omega) gr (fun _ => rfl) x b hb step budget
  have hm' : (H x : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hm
  rw [form] at hm'
  simp_rw [align] at hm'
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  simpa only [A, abs_mul, abs_of_nonneg (show 0 ≤ 2 * ((k : ℝ) - 1) by linarith),
    ← Finset.mul_sum] using hm'

theorem quartic_absolute_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 4) : (∑ i, |fourierCoeff f {i}|) ≤ 7 / 4 := by
  classical
  have h := one_odd_layer_bound f hf 3 (by decide) (by
    intro S ho hS hne
    have hdeg : S.card ≤ fourierDegree f :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    obtain ⟨j, hj⟩ := ho
    omega)
  norm_num at h
  linarith

end TernarySwing
```
