```lean
namespace TwoShell

private theorem inversion {n : ℕ} (f : Cube (Fin n) → ℝ) (x : Cube (Fin n)) :
    (∑ s : Finset (Fin n), fourierCoeff f s * character s x) = f x := by
  classical
  have K (y : Cube (Fin n)) :
      (∑ s : Finset (Fin n), character s y * character s x) =
        if y = x then (Fintype.card (Cube (Fin n)) : ℝ) else 0 := by
    have E : (∏ i : Fin n, (1 + sign (y i) * sign (x i))) =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∏ i ∈ s, sign (y i) * sign (x i) := Finset.prod_one_add _
    have hu : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
      ext s
      simp
    rw [hu] at E
    simp only [character, ← Finset.prod_mul_distrib]
    rw [← E]
    by_cases h : y = x
    · subst y
      norm_num [pack_sign_sq, Cube]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
        by_contra! hh
        exact h (funext hh)
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) ≠ 0 := by positivity
  calc
    _ = (Fintype.card (Cube (Fin n)) : ℝ)⁻¹ *
        ∑ s : Finset (Fin n), ∑ y : Cube (Fin n),
          f y * (character s y * character s x) := by
      simp only [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = (Fintype.card (Cube (Fin n)) : ℝ)⁻¹ *
        ∑ y : Cube (Fin n), f y *
          (if y = x then (Fintype.card (Cube (Fin n)) : ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply congrArg ((Fintype.card (Cube (Fin n)) : ℝ)⁻¹ * ·)
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.mul_sum, K]
    _ = f x := by
      simp [mul_ite, mul_left_comm, hc]

private theorem corner {n : ℕ} (k c : ℝ) (hk : 1 ≤ k) (hc : 0 ≤ c)
    (a : Fin n → ℝ) (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (he : ∀ y, c + ∑ j, a j * sign (y j) =
      k * f y - (∑ j, (f y - f (cutToggle j y))) / 2) :
    c + ∑ j, |a j| ≤ k := by
  classical
  let x : Cube (Fin n) := fun j => decide (a j < 0)
  let G (y : Cube (Fin n)) := c + ∑ j, a j * sign (y j)
  have eqG (y) : G y = k * f y - (∑ j, (f y - f (cutToggle j y))) / 2 := he y
  have align (j) : a j * sign (x j) = |a j| := by
    by_cases h : a j < 0
    · simp [x, sign, h, abs_of_neg h]
    · simp [x, sign, h, abs_of_nonneg (le_of_not_gt h)]
  have peak : G x = c + ∑ j, |a j| := by simp only [G, align]
  have nn (y : Cube (Fin n)) (j : Fin n) : 0 ≤ 1 - f (cutToggle j y) := by
    rcases hf (cutToggle j y) with h | h <;> rw [h] <;> norm_num
  by_contra! bad
  have large : k < G x := by rwa [peak]
  have fx : f x = -1 := (hf x).resolve_right (by
    intro hx
    have H := eqG x
    rw [hx, mul_one] at H
    have hh := Finset.sum_nonneg (s := Finset.univ) (fun j _ => nn x j)
    linarith only [large, H, hh])
  let w (i : Fin n) := (1 + f (cutToggle i x)) / 2
  have count : (∑ i, w i) = k + G x := by
    have pt (i) : f x - f (cutToggle i x) = -2 * w i := by
      rw [fx]
      dsimp only [w]
      ring
    have H := eqG x
    simp_rw [pt] at H
    rw [← Finset.mul_sum, fx] at H
    linarith only [H]
  have flipG (i : Fin n) : G (cutToggle i x) = G x - 2 * |a i| := by
    have pt (j) : a j * sign (cutToggle i x j) =
        a j * sign (x j) - (if i = j then 2 * |a i| else 0) := by
      rw [cut_toggle_sign]
      by_cases h : i = j
      · subst j
        simp only [if_pos rfl, neg_one_mul, mul_neg, align]
        ring
      · simp [h]
    simp only [G, pt, Finset.sum_sub_distrib]
    simp <;> ring
  have charge (i : Fin n) : w i * (G x - k + 1) ≤ 2 * |a i| := by
    rcases hf (cutToggle i x) with hy | hy
    · have hw : w i = 0 := by simp [w, hy]
      rw [hw, zero_mul]
      positivity
    · have hw : w i = 1 := by norm_num [w, hy]
      have inv : cutToggle i (cutToggle i x) = x := (cutToggle i).left_inv x
      have hh : 1 - f (cutToggle i (cutToggle i x)) ≤
          ∑ j, (1 - f (cutToggle j (cutToggle i x))) :=
        Finset.single_le_sum (fun j _ => nn (cutToggle i x) j) (Finset.mem_univ i)
      rw [inv, fx] at hh
      have H := eqG (cutToggle i x)
      rw [hy, mul_one, flipG] at H
      rw [hw, one_mul]
      linarith only [hh, H]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => charge i)
  rw [← Finset.sum_mul, ← Finset.mul_sum, count] at total
  have pos := mul_pos (sub_pos.mpr large) (show 0 < G x + k - 1 by linarith)
  nlinarith only [total, pos, peak, hc]

/-- If the only possible nonlinear Fourier level is `k`, the entire absolute
singleton mass, including a penalty for bias, is bounded independently of arity. -/
theorem singleton_mass {n k : ℕ} (hk : 2 ≤ k) (f : Cube (Fin n) → ℝ)
    (hf : IsBoolean f)
    (hs : ∀ s : Finset (Fin n), s.card ≠ 0 → s.card ≠ 1 → s.card ≠ k →
      fourierCoeff f s = 0) :
    (k : ℝ) * |fourierCoeff f ∅| + ((k : ℝ) - 1) *
      (∑ i : Fin n, |fourierCoeff f {i}|) ≤ k := by
  classical
  let c : ℝ := (k : ℝ) * fourierCoeff f ∅
  let a (i : Fin n) : ℝ := ((k : ℝ) - 1) * fourierCoeff f {i}
  have eqG (x : Cube (Fin n)) : c + ∑ i, a i * sign (x i) =
      (k : ℝ) * f x - (∑ i, (f x - f (cutToggle i x))) / 2 := by
    have lap : (∑ i, (f x - f (cutToggle i x))) / 2 =
        ∑ s : Finset (Fin n), (s.card : ℝ) * (fourierCoeff f s * character s x) := by
      have pt (i : Fin n) : f x - f (cutToggle i x) =
          ∑ s : Finset (Fin n), fourierCoeff f s *
            (character s x - character s (cutToggle i x)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, inversion]
      simp_rw [pt]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, q4_char_laplacian]
      apply (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).2
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    have term (s : Finset (Fin n)) :
        ((k : ℝ) - s.card) * (fourierCoeff f s * character s x) =
          (if s = ∅ then c else 0) +
          ∑ i : Fin n, if s = {i} then a i * sign (x i) else 0 := by
      by_cases h0 : s = ∅
      · subst s
        simp [c, character]
      by_cases h1 : s.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        simp [a, character, mul_assoc]
      have hn (i : Fin n) : s ≠ {i} := by rintro rfl; simp at h1
      by_cases hsk : s.card = k
      · simp [h0, hn, hsk]
      · simp [h0, hn, hs s (by simpa using h0) h1 hsk]
    symm
    calc
      _ = ∑ s : Finset (Fin n), ((k : ℝ) - s.card) *
            (fourierCoeff f s * character s x) := by
        rw [lap, ← inversion f x, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by
        simp_rw [term]
        rw [Finset.sum_add_distrib]
        congr 1
        · simp
        · rw [Finset.sum_comm]
          simp
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have res : |c| + ∑ i, |a i| ≤ (k : ℝ) := by
    by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc]
      exact corner _ _ hk' hc a f hf eqG
    · have hneg (x : Cube (Fin n)) :
          -c + (∑ i, (-a i) * sign (x i)) =
            (k : ℝ) * (-f x) - (∑ i, (-f x - (-f (cutToggle i x)))) / 2 := by
        have pt (i : Fin n) : -f x - (-f (cutToggle i x)) =
            -(f x - f (cutToggle i x)) := by ring
        simp only [pt, neg_mul, mul_neg, Finset.sum_neg_distrib]
        linarith only [eqG x]
      have hb : IsBoolean (fun x => -f x) := by
        intro x
        rcases hf x with h | h <;> simp [h]
      have H := corner (k : ℝ) (-c) hk' (by linarith) (fun i => -a i)
        (fun x => -f x) hb hneg
      simpa only [abs_neg, abs_of_neg (lt_of_not_ge hc)] using H
  simpa only [c, a, abs_mul, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
    abs_of_nonneg (sub_nonneg.mpr hk'), ← Finset.mul_sum] using res

end TwoShell
```
