```lean
namespace OddKernel

private theorem inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    f x = ∑ s : Finset ι, fourierCoeff f s * character s x := by
  classical
  have kernel (y : Cube ι) :
      (∑ s : Finset ι, character s y * character s x) =
        if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    calc
      _ = ∑ s ∈ (Finset.univ : Finset ι).powerset,
          ∏ i ∈ s, (sign (y i) * sign (x i)) := by
            simp [character, Finset.prod_mul_distrib]
      _ = ∏ i : ι, (1 + sign (y i) * sign (x i)) := (Finset.prod_one_add _).symm
      _ = _ := by
        by_cases h : y = x
        · subst y
          norm_num [pack_sign_sq, Cube]
        · rw [if_neg h]
          obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! he
            exact h (funext he)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  let c : ℝ := (Fintype.card (Cube ι) : ℝ)⁻¹
  symm
  calc
    _ = ∑ s : Finset ι, ∑ y : Cube ι,
        (c * f y) * (character s y * character s x) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [coeffAvg (inferInstance : Fintype (Cube ι)), average]
          simp only [c, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ∑ y : Cube ι, (c * f y) * ∑ s : Finset ι, character s y * character s x := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
    _ = (c * f x) * (Fintype.card (Cube ι) : ℝ) := by
          simp_rw [kernel]
          simp [mul_ite]
    _ = f x := by
          have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
          dsimp [c]
          field_simp [hc]

/-- These flips fix every supported nonlinear odd character. -/
def Invisible {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (m : Cube ι) : Prop :=
  ∀ s : Finset ι, fourierCoeff f s ≠ 0 → Odd s.card → 3 ≤ s.card → character s m = 1

private theorem char_mul {ι : Type*} (s : Finset ι) (m x : Cube ι) :
    character s (delayReflect m x) = character s m * character s x := by
  calc
    _ = 1 * character s (delayReflect m x) := (one_mul _).symm
    _ = (character s m * character s m) * character s (delayReflect m x) := by
      rw [cut_char_self]
    _ = _ := by rw [mul_assoc, ← delay_reflect_char m x s]

private def opp {ι : Type*} (x : Cube ι) := delayReflect (fun _ => true) x

private theorem char_opp {ι : Type*} (s : Finset ι) (x : Cube ι) :
    character s (opp x) = (if Even s.card then (1:ℝ) else -1) * character s x := by
  rw [opp, char_mul]
  have h : character s (fun _ => true) = if Even s.card then (1:ℝ) else -1 := by
    rw [character, Finset.prod_const, pack_sign_pow]
    rfl
  rw [h]

private noncomputable def delta {ι : Type*} (f : Cube ι → ℝ) (m x : Cube ι) : ℝ :=
  (f x - f (opp x) - (f (delayReflect m x) - f (opp (delayReflect m x)))) / 2

private theorem delta_eq {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (m x : Cube ι)
    (hm : Invisible f m) :
    delta f m x = 2 * ∑ i, if m i then fourierCoeff f {i} * sign (x i) else 0 := by
  classical
  let q (s : Finset ι) :=
    fourierCoeff f s * character s x * (1 - (if Even s.card then (1:ℝ) else -1)) *
      (1 - character s m) / 2
  have hδ : delta f m x = ∑ s, q s := by
    unfold delta
    rw [inversion f x, inversion f (opp x), inversion f (delayReflect m x),
      inversion f (opp (delayReflect m x))]
    simp only [char_opp, char_mul, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [q]
    ring
  let e : ι ↪ Finset ι := ⟨fun i => {i}, by intro i j h; simpa using h⟩
  calc
    _ = ∑ s, q s := hδ
    _ = ∑ s ∈ Finset.univ.map e, q s := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      have h1 : s.card ≠ 1 := by
        intro h
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
        exact hs (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi.symm⟩)
      by_cases hz : fourierCoeff f s = 0
      · simp [q, hz]
      rcases Nat.even_or_odd s.card with he | ho
      · simp [q, he]
      · have h3 : 3 ≤ s.card := by obtain ⟨k, hk⟩ := ho; omega
        simp [q, hm s hz ho h3]
    _ = _ := by
      rw [Finset.sum_map, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change q {i} = _
      cases hi : m i <;> norm_num [q, character, hi, sign] <;> ring

private theorem half_pair (a b : ℝ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
    ∃ z : ℤ, (a-b)/2 = (z:ℝ) ∧ (-1:ℝ) ≤ z ∧ (z:ℝ) ≤ 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨0, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

private theorem delta_range {ι : Type*} (f : Cube ι → ℝ) (hf : IsBoolean f)
    (m x : Cube ι) : (∃ z : ℤ, delta f m x = (z:ℝ)) ∧ delta f m x ≤ 2 := by
  obtain ⟨a, ha, la, ua⟩ := half_pair _ _ (hf x) (hf (opp x))
  obtain ⟨b, hb, lb, ub⟩ := half_pair _ _ (hf (delayReflect m x)) (hf (opp (delayReflect m x)))
  unfold delta
  refine ⟨⟨a-b, ?_⟩, ?_⟩
  · push_cast
    linarith only [ha,hb]
  · linarith only [ha,hb,ua,lb]

theorem cut_mass {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (hf : IsBoolean f)
    (m : Cube ι) (hm : Invisible f m) :
    (∑ i, if m i then |fourierCoeff f {i}| else 0) ≤ 1 := by
  classical
  let x (i : ι) := decide (fourierCoeff f {i} < 0)
  have orient (i : ι) : fourierCoeff f {i} * sign (x i) = |fourierCoeff f {i}| := by
    by_cases h : fourierCoeff f {i} < 0
    · simp [x, sign, h, abs_of_neg h]
    · simp [x, sign, h, abs_of_nonneg (le_of_not_gt h)]
  have h := (delta_range f hf m x).2
  rw [delta_eq f m x hm] at h
  simp_rw [orient] at h
  linarith only [h]

theorem cut_quarter {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (hf : IsBoolean f)
    (m : Cube ι) (hm : Invisible f m) (i : ι) (hi : m i = true) :
    ∃ z : ℤ, 4 * fourierCoeff f {i} = (z : ℝ) := by
  classical
  let x : Cube ι := fun _ => false
  let y : Cube ι := Function.update x i true
  obtain ⟨z, hz⟩ := (delta_range f hf m x).1
  obtain ⟨w, hw⟩ := (delta_range f hf m y).1
  have pt (j : ι) :
      (if m j then fourierCoeff f {j} * sign (x j) else 0) -
        (if m j then fourierCoeff f {j} * sign (y j) else 0) =
      if j = i then 2 * fourierCoeff f {i} else 0 := by
    by_cases h : j = i
    · subst j
      simp [x, y, hi, sign] <;> ring
    · simp [y, Function.update_of_ne h, h]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => pt j)
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  rw [delta_eq f m x hm] at hz
  rw [delta_eq f m y hm] at hw
  refine ⟨z-w, ?_⟩
  push_cast
  linarith only [hz,hw,hsum]

/-- In every degree, the singleton mass outside the binary span of the
supported nonlinear odd masks is at most 7/4. The hypothesis gives the
separating binary linear functionals, one for each such singleton. -/
theorem mobile_mass {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (hf : IsBoolean f)
    (U : Finset ι) (hu : ∀ i ∈ U, ∃ m : Cube ι, Invisible f m ∧ m i = true) :
    (∑ i ∈ U, |fourierCoeff f {i}|) ≤ 7/4 := by
  classical
  let a (i : ι) := |fourierCoeff f {i}|
  let w (m : Cube ι) : ℝ := if Invisible f m then 1 else 0
  let l (m : Cube ι) (i : ι) : ℝ := if m i then a i else 0
  have wan (m : Cube ι) : 0 ≤ w m := by by_cases h : Invisible f m <;> simp [w,h]
  have lan (m : Cube ι) (i : ι) : 0 ≤ l m i := by
    cases h : m i <;> simp [l,h,a]
  have invariant (k m : Cube ι) (hk : Invisible f k) : w (delayReflect k m) = w m := by
    have H : Invisible f (delayReflect k m) ↔ Invisible f m := by
      constructor <;> intro H s hs ho h3
      · simpa [char_mul, hk s hs ho h3] using H s hs ho h3
      · simp [char_mul, hk s hs ho h3, H s hs ho h3]
    simp only [w, H]
  have half (i : ι) (hi : i ∈ U) :
      2 * (∑ m : Cube ι, w m * l m i) = (∑ m : Cube ι, w m) * a i := by
    obtain ⟨k, hk, hki⟩ := hu i hi
    let g (m : Cube ι) := w m * l m i
    have pt (m : Cube ι) : g m + g (delayReflect k m) = w m * a i := by
      dsimp only [g]
      rw [invariant k m hk]
      have hbit : delayReflect k m i = !(m i) := by simp [delayReflect, hki]
      cases h : m i <;> simp [l,hbit,h]
    have H := Finset.sum_congr (s₁ := Finset.univ) rfl fun m _ => pt m
    rw [Finset.sum_add_distrib, (delayReflect k).sum_comp g, ← Finset.sum_mul] at H
    change 2 * (∑ m, g m) = _
    linarith only [H]
  have each (m : Cube ι) : w m * (∑ i ∈ U, l m i) ≤ w m := by
    by_cases h : Invisible f m
    · simp only [w, if_pos h, one_mul]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
        (fun i _ _ => lan m i)).trans (cut_mass f hf m h)
    · simp [w,h]
  let z₀ : Cube ι := fun _ => false
  have zinv : Invisible f z₀ := by
    intro s _ _ _
    simp [character,z₀,sign]
  have strict : (∑ m : Cube ι, w m * (∑ i ∈ U, l m i)) < ∑ m : Cube ι, w m := by
    apply Finset.sum_lt_sum (fun m _ => each m)
    exact ⟨z₀, Finset.mem_univ _, by simp [w,zinv,l,z₀]⟩
  have pool : 2 * (∑ m : Cube ι, w m * (∑ i ∈ U, l m i)) =
      (∑ m : Cube ι, w m) * (∑ i ∈ U, a i) := by
    calc
      _ = ∑ i ∈ U, 2 * ∑ m : Cube ι, w m * l m i := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ i ∈ U, (∑ m : Cube ι, w m) * a i :=
        Finset.sum_congr rfl fun i hi => half i hi
      _ = _ := (Finset.mul_sum ..).symm
  have small : (∑ i ∈ U, a i) < 2 := by
    by_contra! h
    have H := mul_le_mul_of_nonneg_left h (Finset.sum_nonneg fun m _ => wan m)
    linarith only [strict,pool,H]
  have qi (i : ι) (hi : i ∈ U) : ∃ z : ℤ, 4 * a i = (z:ℝ) := by
    obtain ⟨m, hm, hmi⟩ := hu i hi
    obtain ⟨z, hz⟩ := cut_quarter f hf m hm i hmi
    refine ⟨|z|, ?_⟩
    rw [Int.cast_abs, ← hz, abs_mul]
    norm_num [a]
  let z (i : ι) : ℤ := if h : i ∈ U then (qi i h).choose else 0
  have quant : 4 * (∑ i ∈ U, a i) = ((∑ i ∈ U, z i : ℤ) : ℝ) := by
    rw [Finset.mul_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simpa [z,hi] using (qi i hi).choose_spec
  have hz : (∑ i ∈ U, z i) < 8 := by
    exact_mod_cast (show ((∑ i ∈ U, z i : ℤ) : ℝ) < 8 by linarith only [quant,small])
  have hz' : ((∑ i ∈ U, z i : ℤ) : ℝ) ≤ 7 := by
    exact_mod_cast (show (∑ i ∈ U, z i) ≤ 7 by omega)
  change (∑ i ∈ U, a i) ≤ 7/4
  linarith only [quant,hz']

end OddKernel
```
