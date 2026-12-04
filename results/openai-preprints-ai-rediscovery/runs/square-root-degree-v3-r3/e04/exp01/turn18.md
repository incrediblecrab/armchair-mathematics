```lean
noncomputable section
open Classical

def qfPoint {ι : Type*} (u : Finset ι) : Cube ι := fun i => decide (i ∈ u)

def qfUp {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (w : Finset ι → R) (s : Finset ι) : R :=
  ∑ t ∈ Finset.univ.filter (fun t : Finset ι => s ⊆ t), w t

def qfZValue {ι : Type*} [Fintype ι] (w : Finset ι → ℤ) (p : Finset ι) : ℤ :=
  ∑ s, w s * (-1)^(p ∩ s).card

theorem qf_inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    f x = ∑ s : Finset ι, fourierCoeff f s * character s x := by
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  have expand (y : Cube ι) :
      ∏ i, (sign (y i) * sign (x i) + 1) =
        ∑ s : Finset ι, character s y * character s x := by
    simp [Finset.prod_add, Finset.prod_mul_distrib, character, hp]
  have delta (y : Cube ι) :
      ∏ i, (sign (y i) * sign (x i) + 1) =
        if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    split_ifs with h
    · subst y
      have he (i : ι) : sign (x i) * sign (x i) + 1 = 2 := by
        cases hh : x i <;> norm_num [sign, hh]
      simp [he, Cube]
    · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  calc
    f x = average (fun y => f y * ∏ i, (sign (y i) * sign (x i) + 1)) := by
      unfold average
      simp_rw [delta]
      simp [mul_ite, mul_left_comm]
    _ = _ := by
      simp only [expand, fourierCoeff, average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]

theorem qf_character_point {ι : Type*} (t u : Finset ι) :
    character t (qfPoint u) = (-1 : ℝ) ^ (t ∩ u).card := by
  unfold character
  calc
    _ = ∏ i ∈ t ∩ u, sign (qfPoint u i) := by
      symm
      apply Finset.prod_subset Finset.inter_subset_left
      intro i hit hi
      have hn : i ∉ u := fun h => hi (Finset.mem_inter.mpr ⟨hit, h⟩)
      simp [qfPoint, sign, hn]
    _ = ∏ _i ∈ t ∩ u, (-1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [qfPoint, sign, (Finset.mem_inter.mp hi).2]
    _ = _ := by simp

theorem qf_local_kernel {ι : Type*} (s t : Finset ι) :
    (∑ u ∈ s.powerset, (-1 : ℝ) ^ u.card * character t (qfPoint u)) =
      if s ⊆ t then (2 : ℝ)^s.card else 0 := by
  have ht (u : Finset ι) :
      (-1 : ℝ)^u.card * character t (qfPoint u) =
        ∏ i ∈ u, (if i ∈ t then (1 : ℝ) else -1) := by
    have hc : character t (qfPoint u) = character u (qfPoint t) := by
      rw [qf_character_point, qf_character_point, Finset.inter_comm]
    rw [hc, character, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ t <;> simp [qfPoint, sign, h]
  calc
    _ = ∑ u ∈ s.powerset, ∏ i ∈ u, (if i ∈ t then (1 : ℝ) else -1) := by
      simp_rw [ht]
    _ = ∏ i ∈ s, ((if i ∈ t then (1 : ℝ) else -1) + 1) := by
      simp [Finset.prod_add]
    _ = _ := by
      by_cases h : s ⊆ t
      · rw [if_pos h]
        calc
          _ = ∏ _i ∈ s, (2 : ℝ) := by
            apply Finset.prod_congr rfl
            intro i hi
            norm_num [h hi]
          _ = _ := by simp
      · rw [if_neg h]
        obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp h
        apply Finset.prod_eq_zero hi
        norm_num [hit]

theorem qf_mixed_difference {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) :
    (∑ u ∈ s.powerset, (-1 : ℝ)^u.card * f (qfPoint u)) =
      (2 : ℝ)^s.card * qfUp (fourierCoeff f) s := by
  unfold qfUp
  calc
    _ = ∑ u ∈ s.powerset, ∑ t : Finset ι,
          fourierCoeff f t * ((-1 : ℝ)^u.card * character t (qfPoint u)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [qf_inversion f (qfPoint u), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = ∑ t : Finset ι, fourierCoeff f t *
          ∑ u ∈ s.powerset, (-1 : ℝ)^u.card * character t (qfPoint u) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [qf_local_kernel]
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : s ⊆ t <;> simp [h, mul_comm]

theorem qf_lattice {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (hb : IsBoolean f)
    (s : Finset ι) (hs : s.Nonempty) :
    ∃ z : ℤ, (2 : ℝ)^s.card * qfUp (fourierCoeff f) s = 2*z := by
  let g (u : Finset ι) : ℤ := if f (qfPoint u) = -1 then -1 else 0
  have hg (u : Finset ι) : f (qfPoint u) = 1 + 2 * (g u : ℝ) := by
    rcases hb (qfPoint u) with h | h <;> norm_num [g, h]
  refine ⟨∑ u ∈ s.powerset, (-1 : ℤ)^u.card * g u, ?_⟩
  have hz := qf_local_kernel s (∅ : Finset ι)
  simp [character, hs.ne_empty] at hz
  rw [← qf_mixed_difference]
  simp_rw [hg, mul_add, mul_one, Finset.sum_add_distrib, hz, zero_add]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem qf_integer_of_up {ι : Type*} [Fintype ι] (g : Finset ι → ℝ)
    (hu : ∀ s, ∃ z : ℤ, qfUp g s = z) (s : Finset ι) :
    ∃ z : ℤ, g s = z := by
  apply Finset.strongDownwardInduction (n := Fintype.card ι) (s := s) _ (Finset.card_le_univ s)
  intro s ih _
  let U := Finset.univ.filter (fun t : Finset ι => s ⊆ t)
  have hs : s ∈ U := by simp [U]
  have hi (t : Finset ι) (ht : t ∈ U.erase s) : ∃ z : ℤ, g t = z := by
    obtain ⟨hn, hu⟩ := Finset.mem_erase.mp ht
    exact ih (Finset.card_le_univ t) (lt_of_le_of_ne (Finset.mem_filter.mp hu).2 hn.symm)
  obtain ⟨z, hz⟩ := hu s
  change ∑ t ∈ U, g t = z at hz
  have he := Finset.sum_erase_add U g hs
  rw [hz] at he
  refine ⟨z - ∑ t ∈ U.erase s, ⌊g t⌋, ?_⟩
  have hh : ∑ t ∈ U.erase s, g t = ∑ t ∈ U.erase s, (⌊g t⌋ : ℝ) := by
    apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨v,hv⟩ := hi t ht
    simp [hv]
  push_cast
  linarith

theorem qf_scaled_integer {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hd : fourierDegree f ≤ 5) (hb : IsBoolean f) :
    ∃ w : Finset ι → ℤ, (∀ s, 16 * fourierCoeff f s = w s) ∧
      ∀ s, s.Nonempty → s.card ≤ 5 → (2 : ℤ)^(5-s.card) ∣ qfUp w s := by
  have hscale (s : Finset ι) : qfUp (fun t => 16 * fourierCoeff f t) s =
      16 * qfUp (fourierCoeff f) s := by simp [qfUp, Finset.mul_sum]
  have hstrong (s : Finset ι) (hne : s.Nonempty) (h : s.card ≤ 5) :
      ∃ z : ℤ, qfUp (fun t => 16 * fourierCoeff f t) s = (2 : ℝ)^(5 - s.card) * z := by
    obtain ⟨z, hz⟩ := qf_lattice f hb s hne
    have hpow : (2 : ℝ)^(5 - s.card) * 2^s.card = 32 := by
      rw [← pow_add, Nat.sub_add_cancel h]
      norm_num
    refine ⟨z, ?_⟩
    rw [hscale]
    linear_combination ((2 : ℝ)^(5 - s.card) * hz - qfUp (fourierCoeff f) s * hpow) / 2
  have hu (s : Finset ι) : ∃ z : ℤ, qfUp (fun t => 16 * fourierCoeff f t) s = z := by
    by_cases he : s = ∅
    · subst s
      have h := qf_inversion f (qfPoint (∅ : Finset ι))
      simp only [qf_character_point, Finset.inter_empty, Finset.card_empty, pow_zero, mul_one] at h
      rw [hscale]
      simp only [qfUp, Finset.sum_filter, Finset.empty_subset, ite_true]
      rcases hb (qfPoint (∅ : Finset ι)) with he | he
      · exact ⟨-16, by rw [← h, he]; norm_num⟩
      · exact ⟨16, by rw [← h, he]; norm_num⟩
    by_cases h : s.card ≤ 5
    · obtain ⟨z,hz⟩ := hstrong s (Finset.nonempty_iff_ne_empty.mpr he) h
      exact ⟨(2 : ℤ)^(5-s.card) * z, by exact_mod_cast hz⟩
    · refine ⟨0, ?_⟩
      have hz : qfUp (fourierCoeff f) s = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        exact feedback_coeff_zero f t (lt_of_lt_of_le (by omega)
          (Finset.card_le_card (Finset.mem_filter.mp ht).2))
      simp [hscale, hz]
  choose w hw using qf_integer_of_up (fun t => 16 * fourierCoeff f t) hu
  refine ⟨w, hw, ?_⟩
  intro s hs hc
  obtain ⟨z,hz⟩ := hstrong s hs hc
  refine ⟨z, ?_⟩
  unfold qfUp at hz ⊢
  simp_rw [hw] at hz
  exact_mod_cast hz

theorem qf_odd_levels {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hd : fourierDegree f ≤ 5) (ho : ∀ x, f (fun i => !(x i)) = -f x)
    (s : Finset ι) (hs : fourierCoeff f s ≠ 0) :
    s.card = 1 ∨ s.card = 3 ∨ s.card = 5 := by
  let e : Cube ι ≃ Cube ι :=
    ⟨fun x i => !(x i), fun x i => !(x i), fun x => by funext i; simp,
      fun x => by funext i; simp⟩
  have hc (x : Cube ι) : character s (e x) = (-1 : ℝ)^s.card * character s x := by
    have hi (i : ι) : sign (e x i) = (-1 : ℝ) * sign (x i) := by
      change sign (!(x i)) = (-1 : ℝ) * sign (x i)
      cases h : x i <;> norm_num [sign]
    simp only [character, hi, Finset.prod_mul_distrib, Finset.prod_const]
  have hnon : (-1 : ℝ)^s.card ≠ 1 := by
    intro h
    have ht (x : Cube ι) : f (e x) * character s (e x) = -(f x * character s x) := by
      rw [show f (e x) = -f x from ho x, hc, h, one_mul, neg_mul]
    have hv := e.sum_comp (fun x => f x * character s x)
    change ∑ x, f (e x) * character s (e x) = ∑ x, f x * character s x at hv
    simp_rw [ht, Finset.sum_neg_distrib] at hv
    have hz : (∑ x, f x * character s x) = 0 := by linarith
    exact hs (by simp [fourierCoeff, average, hz])
  have hle : s.card ≤ 5 := by
    by_contra! h
    exact hs (feedback_coeff_zero f s (by omega))
  interval_cases h : s.card <;> norm_num [h] at *

theorem qf_odd_quintic_model {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hd : fourierDegree f ≤ 5) (hb : IsBoolean f)
    (ho : ∀ x, f (fun i => !(x i)) = -f x) :
    ∃ w : Finset ι → ℤ,
      (∀ s, 16 * fourierCoeff f s = w s) ∧
      (∀ s, w s ≠ 0 → s.card = 1 ∨ s.card = 3 ∨ s.card = 5) ∧
      (∀ p, qfZValue w p = -16 ∨ qfZValue w p = 16) ∧
      (∀ s, s.Nonempty → s.card ≤ 5 → (2 : ℤ)^(5-s.card) ∣ qfUp w s) ∧
      16 * singletonSum f = (∑ i, w {i} : ℤ) := by
  obtain ⟨w, hw, hl⟩ := qf_scaled_integer f hd hb
  refine ⟨w, hw, ?_, ?_, hl, ?_⟩
  · intro s hs
    apply qf_odd_levels f hd ho s
    intro hz
    have h := hw s
    rw [hz, mul_zero] at h
    exact hs (by exact_mod_cast h.symm)
  · intro p
    have h : (qfZValue w p : ℝ) = 16 * f (qfPoint p) := by
      rw [qf_inversion f (qfPoint p), Finset.mul_sum]
      unfold qfZValue
      push_cast
      apply Finset.sum_congr rfl
      intro s _
      rw [qf_character_point, Finset.inter_comm p s, ← mul_assoc, hw]
    rcases hb (qfPoint p) with he|he <;> rw [he] at h <;> norm_num at h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  · unfold singletonSum
    rw [Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => hw {i}

end
```
