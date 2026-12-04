```lean
namespace WeightedShell

private theorem invF {n : ℕ} (f : Cube (Fin n) → ℝ) (x : Cube (Fin n)) :
    (∑ s : Finset (Fin n), fourierCoeff f s * character s x) = f x := by
  classical
  have K (y : Cube (Fin n)) :
      (∑ s : Finset (Fin n), character s y * character s x) =
        if y = x then (Fintype.card (Cube (Fin n)) : ℝ) else 0 := by
    have E : (∏ i : Fin n, (1 + sign (y i) * sign (x i))) =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∏ i ∈ s, sign (y i) * sign (x i) := Finset.prod_one_add _
    have hu : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext; simp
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
      exact Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, K]
    _ = f x := by simp [mul_ite, mul_left_comm]

private theorem posCorner {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Cube (Fin n) → Fin n → ℝ) (hw : ∀ x i, 0 ≤ w x i ∧ w x i ≤ 1)
    (rev : ∀ x i, w (cutToggle i x) i = w x i)
    (c : ℝ) (hc : 0 ≤ c) (a : Fin n → ℝ)
    (he : ∀ y, c + ∑ j, a j * sign (y j) =
      f y - (∑ j, w y j * (f y - f (cutToggle j y))) / 2) :
    c + ∑ j, |a j| ≤ 1 := by
  classical
  let x : Cube (Fin n) := fun j => decide (a j < 0)
  let G (y : Cube (Fin n)) := c + ∑ j, a j * sign (y j)
  have eqG (y) : G y = f y - (∑ j, w y j * (f y - f (cutToggle j y))) / 2 := he y
  have align (j) : a j * sign (x j) = |a j| := by
    by_cases h : a j < 0
    · simp [x, sign, h, abs_of_neg h]
    · simp [x, sign, h, abs_of_nonneg (le_of_not_gt h)]
  have peak : G x = c + ∑ j, |a j| := by simp only [G, align]
  have nn (y : Cube (Fin n)) (j : Fin n) :
      0 ≤ w y j * (1 - f (cutToggle j y)) := by
    apply mul_nonneg (hw y j).1
    rcases hf (cutToggle j y) with h | h <;> rw [h] <;> norm_num
  by_contra! bad
  have large : 1 < G x := by rwa [peak]
  have fx : f x = -1 := (hf x).resolve_right (by
    intro hx
    have H := eqG x
    rw [hx] at H
    have hh := Finset.sum_nonneg (s := Finset.univ) (fun j _ => nn x j)
    linarith only [large, H, hh])
  let v (i : Fin n) := (1 + f (cutToggle i x)) / 2
  have v0 (i) : 0 ≤ v i := by
    rcases hf (cutToggle i x) with h | h <;> norm_num [v, h]
  have count : (∑ i, w x i * v i) = 1 + G x := by
    have pt (i) : w x i * (f x - f (cutToggle i x)) = -2 * (w x i * v i) := by
      rw [fx]
      dsimp only [v]
      ring
    have H := eqG x
    simp_rw [pt] at H
    rw [← Finset.mul_sum, fx] at H
    linarith only [H]
  have many : 1 < ∑ i, v i := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_right (hw x i).2 (v0 i))
    simp only [one_mul, count] at hh
    linarith only [hh, large]
  have flipG (i : Fin n) : G (cutToggle i x) = G x - 2 * |a i| := by
    have pt (j) : a j * sign (cutToggle i x j) =
        a j * sign (x j) - (if i = j then 2 * |a i| else 0) := by
      rw [cut_toggle_sign]
      by_cases h : i = j
      · subst j
        simp [align] <;> nlinarith only [align i]
      · simp [h]
    simp only [G, pt, Finset.sum_sub_distrib]
    simp <;> ring
  have charge (i : Fin n) :
      v i * (G x - 1) + w x i * v i ≤ 2 * |a i| := by
    rcases hf (cutToggle i x) with hy | hy
    · have hv : v i = 0 := by simp [v, hy]
      rw [hv, zero_mul, mul_zero, add_zero]
      positivity
    · have hv : v i = 1 := by norm_num [v, hy]
      have back : cutToggle i (cutToggle i x) = x := (cutToggle i).left_inv x
      have hh : w (cutToggle i x) i * (1 - f (cutToggle i (cutToggle i x))) ≤
          ∑ j, w (cutToggle i x) j * (1 - f (cutToggle j (cutToggle i x))) :=
        Finset.single_le_sum (fun j _ => nn (cutToggle i x) j) (Finset.mem_univ i)
      rw [back, fx, rev] at hh
      have H := eqG (cutToggle i x)
      rw [hy, flipG] at H
      rw [hv, one_mul, mul_one]
      linarith only [hh, H]
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun i _ => charge i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, count] at tot
  nlinarith only [tot, peak, hc, mul_pos (sub_pos.mpr many) (sub_pos.mpr large)]

/-- A symmetric edge weighting suffices; its weights need not be constant
on parallel edges. -/
theorem edge_certificate {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Cube (Fin n) → Fin n → ℝ) (hw : ∀ x i, 0 ≤ w x i ∧ w x i ≤ 1)
    (rev : ∀ x i, w (cutToggle i x) i = w x i)
    (c : ℝ) (a : Fin n → ℝ)
    (he : ∀ y, c + ∑ j, a j * sign (y j) =
      f y - (∑ j, w y j * (f y - f (cutToggle j y))) / 2) :
    |c| + ∑ j, |a j| ≤ 1 := by
  by_cases hc : 0 ≤ c
  · rw [abs_of_nonneg hc]
    exact posCorner f hf w hw rev c hc a he
  · have hb : IsBoolean (fun x => -f x) := by
      intro x
      rcases hf x with h | h <;> simp [h]
    have hn (y : Cube (Fin n)) :
        -c + (∑ j, (-a j) * sign (y j)) =
        -f y - (∑ j, w y j * (-f y - (-f (cutToggle j y)))) / 2 := by
      have pt (j : Fin n) : w y j * (-f y - (-f (cutToggle j y))) =
          -(w y j * (f y - f (cutToggle j y))) := by ring
      simp only [pt, neg_mul, Finset.sum_neg_distrib]
      linarith only [he y]
    have H := posCorner (fun x => -f x) hb w hw rev (-c) (by linarith)
      (fun i => -a i) hn
    simpa only [abs_neg, abs_of_neg (lt_of_not_ge hc)] using H

/-- All nonlinear masks may have different cardinalities: it suffices
that they have the same total coordinate weight. -/
theorem weighted_mass {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hs : ∀ s : Finset (Fin n), 2 ≤ s.card → fourierCoeff f s ≠ 0 →
      ∑ i ∈ s, w i = 1) :
    |fourierCoeff f ∅| + ∑ i, (1 - w i) * |fourierCoeff f {i}| ≤ 1 := by
  classical
  let a (i : Fin n) := (1 - w i) * fourierCoeff f {i}
  have eqG (x : Cube (Fin n)) : fourierCoeff f ∅ + ∑ i, a i * sign (x i) =
      f x - (∑ i, w i * (f x - f (cutToggle i x))) / 2 := by
    have ch (s : Finset (Fin n)) :
        (∑ i, w i * (character s x - character s (cutToggle i x))) =
          2 * ((∑ i ∈ s, w i) * character s x) := by
      have pt (i : Fin n) : w i * (character s x - character s (cutToggle i x)) =
          if i ∈ s then (2 * character s x) * w i else 0 := by
        rw [cut_toggle_char]
        by_cases hi : i ∈ s <;> simp [hi] <;> ring
      simp_rw [pt]
      have filt : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
      rw [← Finset.sum_filter, filt, ← Finset.mul_sum]
      ring
    have lap : (∑ i, w i * (f x - f (cutToggle i x))) / 2 =
        ∑ s : Finset (Fin n), (∑ i ∈ s, w i) * (fourierCoeff f s * character s x) := by
      have pt (i : Fin n) : w i * (f x - f (cutToggle i x)) =
          ∑ s : Finset (Fin n), fourierCoeff f s *
            (w i * (character s x - character s (cutToggle i x))) := by
        have h : f x - f (cutToggle i x) =
            ∑ s : Finset (Fin n), fourierCoeff f s *
              (character s x - character s (cutToggle i x)) := by
          simp only [mul_sub, Finset.sum_sub_distrib, invF]
        rw [h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      simp_rw [pt]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ch]
      apply (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).2
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    have term (s : Finset (Fin n)) :
        (1 - ∑ i ∈ s, w i) * (fourierCoeff f s * character s x) =
          (if s = ∅ then fourierCoeff f ∅ else 0) +
          ∑ i : Fin n, if s = {i} then a i * sign (x i) else 0 := by
      by_cases h0 : s = ∅
      · subst s; simp [character]
      by_cases h1 : s.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        simp [a, character, mul_assoc]
      have hn (i : Fin n) : s ≠ {i} := by rintro rfl; simp at h1
      by_cases hz : fourierCoeff f s = 0
      · simp [h0, hn, hz]
      · have hp : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        simp [h0, hn, hs s (by omega) hz]
    symm
    calc
      _ = ∑ s : Finset (Fin n), (1 - ∑ i ∈ s, w i) *
            (fourierCoeff f s * character s x) := by
        rw [lap, ← invF f x, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by
        simp_rw [term]
        rw [Finset.sum_add_distrib]
        congr 1
        · simp
        · rw [Finset.sum_comm]; simp
  have H := edge_certificate f hf (fun _ i => w i) (fun _ i => hw i)
    (fun _ _ => rfl) (fourierCoeff f ∅) a eqG
  simpa only [a, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw _).2)] using H

private theorem conditioned_box {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (H : Finset (Fin n)) (z : Cube (Fin n)) :
    -1 ≤ ∑ s ∈ H.powerset, fourierCoeff f s * character s z ∧
    (∑ s ∈ H.powerset, fourierCoeff f s * character s z) ≤ 1 := by
  classical
  let K (x : Cube (Fin n)) := ∏ i ∈ H, (1 + sign (z i) * sign (x i))
  have pos (x) : 0 ≤ K x := by
    apply Finset.prod_nonneg
    intro i _
    cases hz : z i <;> cases hx : x i <;> norm_num [sign]
  have expK (x) : K x = ∑ s ∈ H.powerset, character s z * character s x := by
    simp only [K, character, ← Finset.prod_mul_distrib]
    exact Finset.prod_one_add H
  have transF : average (fun x => K x * f x) =
      ∑ s ∈ H.powerset, fourierCoeff f s * character s z := by
    have pt (x) : K x * f x =
        ∑ s ∈ H.powerset, character s z * (f x * character s x) := by
      rw [expK, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp_rw [pt]
    rw [cut_avg_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
      ring
  have meanCh (s : Finset (Fin n)) :
      average (character s) = if s = ∅ then 1 else 0 := by
    simpa only [character, Finset.prod_empty, mul_one] using
      cut_orth s (∅ : Finset (Fin n))
  have mass : average K = 1 := by
    rw [show K = _ from funext expK, cut_avg_sum]
    simp only [cut_avg_scale, meanCh, mul_ite, mul_one, mul_zero]
    simp [character]
  have mono {u v : Cube (Fin n) → ℝ} (h : ∀ x, u x ≤ v x) :
      average u ≤ average v := by
    unfold average
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)
  have hh (x) : -K x ≤ K x * f x ∧ K x * f x ≤ K x := by
    rcases hf x with h | h <;> rw [h] <;> constructor <;> nlinarith only [pos x]
  have low := mono fun x => (hh x).1
  have hi := mono fun x => (hh x).2
  have negK : average (fun x => -K x) = -average K := by simp [average]
  rw [negK, mass, transF] at low
  rw [mass, transF] at hi
  exact ⟨low, hi⟩

private theorem subtotal {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (H : Finset (Fin n))
    (cap : ∀ s ⊆ H, 3 ≤ s.card → fourierCoeff f s = 0) :
    ∑ i ∈ H, |fourierCoeff f {i}| ≤ 1 := by
  classical
  let z : Cube (Fin n) := fun i => decide (fourierCoeff f {i} < 0)
  let y : Cube (Fin n) := fun i => !(z i)
  have align (i) : fourierCoeff f {i} * sign (z i) = |fourierCoeff f {i}| := by
    by_cases h : fourierCoeff f {i} < 0
    · simp [z, sign, h, abs_of_neg h]
    · simp [z, sign, h, abs_of_nonneg (le_of_not_gt h)]
  have anti (s : Finset (Fin n)) :
      character s y = (-1 : ℝ)^s.card * character s z := by
    have pt (i) : sign (y i) = (-1 : ℝ) * sign (z i) := by
      cases h : z i <;> norm_num [y, sign, h]
    simp only [character, pt, Finset.prod_mul_distrib, Finset.prod_const]
  have diff (s : Finset (Fin n)) (hm : s ∈ H.powerset) :
      fourierCoeff f s * character s z - fourierCoeff f s * character s y =
        ∑ i ∈ H, if s = {i} then 2 * |fourierCoeff f {i}| else 0 := by
    rw [anti]
    by_cases h : s.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      have hi : i ∈ H := Finset.mem_powerset.mp hm (Finset.mem_singleton_self i)
      simp [hi, character, align] <;> nlinarith only [align i]
    · have hn (i : Fin n) : s ≠ {i} := by rintro rfl; simp at h
      by_cases h3 : 3 ≤ s.card
      · simp [hn, cap s (Finset.mem_powerset.mp hm) h3]
      · have hc : s.card = 0 ∨ s.card = 2 := by omega
        rcases hc with hc | hc <;> norm_num [hn, hc]
  have eqn : (∑ s ∈ H.powerset, fourierCoeff f s * character s z) -
      (∑ s ∈ H.powerset, fourierCoeff f s * character s y) =
      2 * ∑ i ∈ H, |fourierCoeff f {i}| := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl diff, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  linarith only [(conditioned_box f hf H z).2, (conditioned_box f hf H y).1, eqn]

/-- A dimension- and degree-independent absolute singleton bound, even if
the nonlinear spectrum occupies arbitrarily many different ordinary levels. -/
theorem fractional_shell_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hs : ∀ s : Finset (Fin n), 2 ≤ s.card → fourierCoeff f s ≠ 0 →
      ∑ i ∈ s, w i = 1) :
    |fourierCoeff f ∅| * (3/2) + (∑ i, |fourierCoeff f {i}|) ≤ 5/2 := by
  classical
  let H := Finset.univ.filter (fun i : Fin n => (1/3 : ℝ) < w i)
  let b (i : Fin n) := |fourierCoeff f {i}|
  have cap (s : Finset (Fin n)) (hsub : s ⊆ H) (h3 : 3 ≤ s.card) :
      fourierCoeff f s = 0 := by
    by_contra hne
    have he := hs s (by omega) hne
    have ne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hlt : (∑ _i ∈ s, (1/3 : ℝ)) < ∑ i ∈ s, w i :=
      Finset.sum_lt_sum_of_nonempty ne fun i hi => (Finset.mem_filter.mp (hsub hi)).2
    have hc : (3 : ℝ) ≤ s.card := by exact_mod_cast h3
    rw [he, Finset.sum_const, nsmul_eq_mul] at hlt
    linarith only [hlt, hc]
  have heavy : ∑ i ∈ H, b i ≤ 1 := subtotal f hf H cap
  have light (i : Fin n) (hi : i ∈ Hᶜ) :
      (2/3 : ℝ) * b i ≤ (1-w i) * b i := by
    have hn : i ∉ H := Finset.mem_compl.mp hi
    have hle : w i ≤ 1/3 := by simpa [H] using hn
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hl := Finset.sum_le_sum (s := Hᶜ) fun i hi => light i hi
  rw [← Finset.mul_sum] at hl
  have hp : 0 ≤ ∑ i ∈ H, (1-w i) * b i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (hw i).2) (abs_nonneg _)
  have hb := weighted_mass f hf w hw hs
  change |fourierCoeff f ∅| + ∑ i, (1-w i)*b i ≤ 1 at hb
  change |fourierCoeff f ∅| * (3/2) + (∑ i, b i) ≤ 5/2
  linarith only [hl, hp, hb, heavy, Finset.sum_add_sum_compl H b,
    Finset.sum_add_sum_compl H (fun i => (1-w i)*b i)]

end WeightedShell
```
