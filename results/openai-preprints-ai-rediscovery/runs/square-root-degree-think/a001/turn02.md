```lean
namespace BiasTransfer

open scoped Classical

variable {ι : Type*} [Fintype ι]

noncomputable def diagonal (f : Cube ι → ℝ) (z : ℝ) : ℝ :=
  ∑ s : Finset ι, fourierCoeff f s * z ^ s.card

private theorem masked (s : Finset ι) (v : ι → ℝ) :
    (∏ i, if i ∈ s then v i else 1) = ∏ i ∈ s, v i := by
  classical
  calc
    _ = ∏ i ∈ s, (if i ∈ s then v i else 1) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ s)
      intro i _ hi
      exact if_neg hi
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

private theorem dot (s t : Finset ι) :
    (∑ x : Cube ι, character s x * character t x) =
      if s = t then (Fintype.card (Cube ι) : ℝ) else 0 := by
  classical
  have bit (i : ι) :
      (∑ a : Bool, (if i ∈ s then sign a else 1) * (if i ∈ t then sign a else 1)) =
        if (i ∈ s ↔ i ∈ t) then 2 else 0 := by
    by_cases h : i ∈ s <;> by_cases k : i ∈ t <;>
      norm_num [h, k, Fintype.sum_bool, sign]
  calc
    _ = ∑ x : Cube ι, ∏ i,
        ((if i ∈ s then sign (x i) else 1) * (if i ∈ t then sign (x i) else 1)) := by
      simp only [Finset.prod_mul_distrib, masked, character]
    _ = ∏ i, ∑ a : Bool,
        ((if i ∈ s then sign a else 1) * (if i ∈ t then sign a else 1)) := by
      rw [Fintype.prod_sum]
    _ = _ := by
      simp only [bit]
      split_ifs with h
      · subst t
        simp [Cube, Fintype.card_pi]
      · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
          by_contra! hh
          exact h (Finset.ext hh)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem expansion (f : Cube ι → ℝ) (x : Cube ι) :
    f x = ∑ s : Finset ι, fourierCoeff f s * character s x := by
  classical
  have kernel (y : Cube ι) :
      (∑ s : Finset ι, character s y * character s x) =
        if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    calc
      _ = ∏ i, (1 + sign (y i) * sign (x i)) := by
        rw [Finset.prod_one_add]
        simp [character, Finset.prod_mul_distrib]
      _ = _ := by
        split_ifs with h
        · subst y
          have bit (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
            cases x i <;> norm_num [sign]
          simp [bit, Cube, Fintype.card_pi]
        · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! hh
            exact h (funext hh)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  symm
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y : Cube ι, f y * (character s y * character s x) := by
      simp only [fourierCoeff, average, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = f x := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, kernel]
      simp [mul_ite, hc, mul_comm, mul_left_comm, mul_assoc]

private theorem linear_coeff {α : Type*} [Fintype α] (c : α → ℝ)
    (σ : α → Finset ι) (t : Finset ι) :
    fourierCoeff (fun x => ∑ j, c j * character (σ j) x) t =
      ∑ j, if σ j = t then c j else 0 := by
  classical
  have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  unfold fourierCoeff average
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, dot]
  by_cases h : σ j = t
  · simp only [if_pos h]
    field_simp [hc] <;> ring
  · simp [h]

private def face (f : Cube ι → ℝ) (b : Bool) (m : Cube ι) (x : Cube ι) : ℝ :=
  f (fun i => if m i then b else x i)

private def live (m : Cube ι) (s : Finset ι) : Finset ι :=
  s.filter (fun i => m i = false)

private noncomputable def pinFactor (b : Bool) (m : Cube ι) (s : Finset ι) : ℝ :=
  ∏ i ∈ s, if m i then sign b else 1

private theorem split_prod (b : Bool) (m : Cube ι) (s : Finset ι) (v : ι → ℝ) :
    (∏ i ∈ s, if m i then sign b else v i) =
      pinFactor b m s * ∏ i ∈ live m s, v i := by
  unfold pinFactor live
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h : m i <;> simp [h]

private theorem face_coeff (f : Cube ι → ℝ) (b : Bool) (m : Cube ι) (t : Finset ι) :
    fourierCoeff (face f b m) t = ∑ s : Finset ι,
      if live m s = t then fourierCoeff f s * pinFactor b m s else 0 := by
  classical
  have repr : face f b m = fun x =>
      ∑ s : Finset ι, (fourierCoeff f s * pinFactor b m s) * character (live m s) x := by
    funext x
    change f (fun i => if m i then b else x i) = _
    rw [expansion f (fun i => if m i then b else x i)]
    apply Finset.sum_congr rfl
    intro s _
    have hc : character s (fun i => if m i then b else x i) =
        pinFactor b m s * character (live m s) x := by
      unfold character
      rw [← split_prod b m s (fun i => sign (x i))]
      apply Finset.prod_congr rfl
      intro i _
      cases h : m i <;> simp [h]
    simp only [hc, mul_assoc]
  rw [repr, linear_coeff]

private theorem face_degree (f : Cube ι → ℝ) (b : Bool) (m : Cube ι) :
    fourierDegree (face f b m) ≤ fourierDegree f := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro t ht
  change t.card ≤ fourierDegree f
  have H := (Finset.mem_filter.mp ht).2
  by_contra! bad
  apply H
  rw [face_coeff]
  apply Finset.sum_eq_zero
  intro s _
  by_cases he : live m s = t
  · by_cases hz : fourierCoeff f s = 0
    · simp [he, hz]
    · exfalso
      have hd : s.card ≤ fourierDegree f := by
        unfold fourierDegree
        apply Finset.le_sup
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
      apply (not_le_of_gt bad)
      rw [← he]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hd
  · simp [he]

private theorem face_diag (f : Cube ι → ℝ) (b : Bool) (m : Cube ι) (z : ℝ) :
    diagonal (face f b m) z = ∑ s : Finset ι,
      fourierCoeff f s * ∏ i ∈ s, (if m i then sign b else z) := by
  classical
  simp only [diagonal, face_coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single (live m s)]
  · simp [split_prod b m s (fun _ => z), mul_assoc]
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

private noncomputable def coin (p : ℝ) (a : Bool) : ℝ := if a then p else 1 - p

private noncomputable def weight (p : ℝ) (m : Cube ι) : ℝ := ∏ i, coin p (m i)

private theorem mix_term (p : ℝ) (b : Bool) (s : Finset ι) (z : ℝ) :
    (∑ m : Cube ι, weight p m * ∏ i ∈ s, (if m i then sign b else z)) =
      (p * sign b + (1-p)*z)^s.card := by
  classical
  let v (i : ι) (a : Bool) : ℝ := if i ∈ s then (if a then sign b else z) else 1
  have bit (i : ι) : (∑ a : Bool, coin p a * v i a) =
      if i ∈ s then p * sign b + (1-p)*z else 1 := by
    by_cases hi : i ∈ s <;> simp [Fintype.sum_bool, v, coin, hi] <;> ring
  calc
    _ = ∑ m : Cube ι, ∏ i, (coin p (m i) * v i (m i)) := by
      simp only [weight, v, Finset.prod_mul_distrib, masked]
    _ = ∏ i, ∑ a : Bool, coin p a * v i a := by rw [Fintype.prod_sum]
    _ = _ := by simp only [bit, masked, Finset.prod_const]

private theorem mix_diag (f : Cube ι → ℝ) (p : ℝ) (b : Bool) :
    (fun z => ∑ m : Cube ι, weight p m * diagonal (face f b m) z) =
      fun z => diagonal f (p * sign b + (1-p)*z) := by
  classical
  funext z
  simp only [face_diag, Finset.mul_sum]
  unfold diagonal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = fourierCoeff f s * ∑ m : Cube ι,
        weight p m * ∏ i ∈ s, (if m i then sign b else z) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ = _ := by rw [mix_term]

private theorem at_zero (f : Cube ι → ℝ) :
    HasDerivAt (diagonal f) (singletonSum f) 0 := by
  classical
  have collect : (∑ s : Finset ι, if s.card = 1 then fourierCoeff f s else 0) =
      singletonSum f := by
    calc
      _ = ∑ s : Finset ι, ∑ i : ι, if s = {i} then fourierCoeff f {i} else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases h : s.card = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
          simp
        · have hn (i : ι) : s ≠ {i} := by
            intro he
            simp [he] at h
          simp [h, hn]
      _ = _ := by rw [Finset.sum_comm]; simp [singletonSum]
  rw [← collect]
  unfold diagonal
  apply HasDerivAt.fun_sum
  intro s _
  have aux := (hasDerivAt_pow s.card (0 : ℝ)).const_mul (fourierCoeff f s)
  by_cases h0 : s.card = 0
  · simpa [h0] using aux
  · by_cases h1 : s.card = 1
    · simpa [h1] using aux
    · have hk : s.card - 1 ≠ 0 := by omega
      simpa [h1, hk] using aux

private theorem diag_diff (f : Cube ι → ℝ) (z : ℝ) :
    DifferentiableAt ℝ (diagonal f) z := by
  unfold diagonal
  fun_prop

set_option maxHeartbeats 1600000 in
private theorem pick_face (f : Cube ι → ℝ) (p : ℝ) (b : Bool) (hp : 0 ≤ p ∧ p ≤ 1) :
    ∃ m : Cube ι, (1-p) * |deriv (diagonal f) (p * sign b)| ≤
      |singletonSum (face f b m)| := by
  classical
  have hl : HasDerivAt (fun z => ∑ m : Cube ι, weight p m * diagonal (face f b m) z)
      (∑ m : Cube ι, weight p m * singletonSum (face f b m)) 0 := by
    apply HasDerivAt.fun_sum
    intro m _
    exact (at_zero (face f b m)).const_mul _
  rw [mix_diag] at hl
  let u : ℝ → ℝ := fun z => p * sign b + (1-p)*z
  have hi : HasDerivAt u (1-p) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (p * sign b)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (1-p))
    change HasDerivAt u (0 + (1-p)*1) 0 at h
    simpa only [mul_one, zero_add] using h
  have hcomp : HasDerivAt (fun z => diagonal f (u z))
      (deriv (diagonal f) (u 0) * (1-p)) 0 :=
    (diag_diff f (u 0)).hasDerivAt.comp 0 hi
  have he : (∑ m : Cube ι, weight p m * singletonSum (face f b m)) =
      deriv (diagonal f) (p * sign b) * (1-p) := by
    simpa only [u, mul_zero, add_zero] using hl.unique hcomp
  have mass : (∑ m : Cube ι, weight p m) = 1 := by
    simpa using mix_term p false (∅ : Finset ι) 0
  have hw (m : Cube ι) : 0 ≤ weight p m := by
    apply Finset.prod_nonneg
    intro i _
    cases h : m i
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Cube ι))
    (fun v => |singletonSum (face f b v)|) Finset.univ_nonempty
  refine ⟨m, ?_⟩
  calc
    (1-p) * |deriv (diagonal f) (p * sign b)| =
        |deriv (diagonal f) (p * sign b) * (1-p)| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2), mul_comm]
    _ = |∑ v : Cube ι, weight p v * singletonSum (face f b v)| := congrArg abs he.symm
    _ ≤ ∑ v : Cube ι, |weight p v * singletonSum (face f b v)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : Cube ι, weight p v * |singletonSum (face f b m)| := by
      apply Finset.sum_le_sum
      intro v hv
      rw [abs_mul, abs_of_nonneg (hw v)]
      exact mul_le_mul_of_nonneg_left (hm v hv) (hw v)
    _ = _ := by rw [← Finset.sum_mul, mass, one_mul]

theorem uniform_witness (f : Cube ι → ℝ) (hf : IsBoolean f) (t : ℝ) (ht : |t| ≤ 1) :
    ∃ g : Cube ι → ℝ, IsBoolean g ∧ fourierDegree g ≤ fourierDegree f ∧
      (1 - |t|) * |deriv (diagonal f) t| ≤ singletonSum g := by
  classical
  let b : Bool := decide (t < 0)
  have e : |t| * sign b = t := by
    by_cases h : t < 0
    · simp [b, sign, h, abs_of_neg h]
    · simp [b, sign, h, abs_of_nonneg (le_of_not_gt h)]
  obtain ⟨m, hm⟩ := pick_face f |t| b ⟨abs_nonneg _, ht⟩
  rw [e] at hm
  let g := face f b m
  have hb : IsBoolean g := fun x => hf (fun i => if m i then b else x i)
  have hd : fourierDegree g ≤ fourierDegree f := face_degree f b m
  change (1 - |t|) * |deriv (diagonal f) t| ≤ |singletonSum g| at hm
  by_cases h : 0 ≤ singletonSum g
  · exact ⟨g, hb, hd, by simpa only [abs_of_nonneg h] using hm⟩
  · have coeff (s : Finset ι) :
        fourierCoeff (fun x => -g x) s = -fourierCoeff g s := by
      simp [fourierCoeff, average, Finset.sum_neg_distrib]
    refine ⟨fun x => -g x, ?_, ?_, ?_⟩
    · intro x
      rcases hb x with hx | hx
      · right; simp [hx]
      · left; simp [hx]
    · simpa only [fourierDegree, coeff, neg_ne_zero] using hd
    · have hs : singletonSum (fun x => -g x) = -singletonSum g := by
        simp [singletonSum, coeff, Finset.sum_neg_distrib]
      rw [hs]
      simpa only [abs_of_neg (lt_of_not_ge h)] using hm

theorem iff_biased_derivative :
    P ↔ ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
      ∀ t : ℝ, |t| ≤ 1 →
        (1 - |t|) * |deriv (diagonal f) t| ≤ C * Real.sqrt (fourierDegree f) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max 0 C, ?_⟩
    intro n f hf t ht
    obtain ⟨g, hg, hd, hw⟩ := uniform_witness f hf t ht
    calc
      _ ≤ singletonSum g := hw
      _ ≤ C * Real.sqrt (fourierDegree g) := hC n g hg
      _ ≤ max 0 C * Real.sqrt (fourierDegree g) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
      _ ≤ max 0 C * Real.sqrt (fourierDegree f) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hd)) (le_max_left _ _)
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro n f hf
    apply (le_abs_self (singletonSum f)).trans
    simpa only [abs_zero, sub_zero, one_mul, (at_zero f).deriv] using
      hC n f hf 0 (by norm_num)

end BiasTransfer
```
