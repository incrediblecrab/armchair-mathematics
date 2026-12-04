```lean
namespace LocalShell

set_option maxHeartbeats 3200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def mask (t : Cube ι) : Finset ι :=
  Finset.univ.filter (fun i => t i = true)

private theorem card_value (K : Fintype (Cube ι)) :
    (@Fintype.card (Cube ι) K : ℝ) = 2 ^ Fintype.card ι := by
  let J : Fintype (ι → Bool) := Pi.instFintype
  rw [Subsingleton.elim K J]
  simp [J, Cube, Fintype.card_pi]

private theorem average_aux {α : Type*} [I : Fintype α] [Nonempty α]
    (J : Fintype α) (v : α → ℝ) :
    (@Fintype.card α I : ℝ) * @average α J v =
      ∑ x ∈ (@Finset.univ α I), v x := by
  have he : J = I := Subsingleton.elim _ _
  subst J
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α).ne'
  rw [average, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private theorem raw_identity (f : Cube ι → ℝ) (s : Finset ι) :
    ∀ [K : Fintype (Cube ι)],
      (2 : ℝ) ^ Fintype.card ι * fourierCoeff f s =
        ∑ x : Cube ι, f x * character s x := by
  intro K
  rw [← card_value K]
  unfold fourierCoeff
  exact average_aux (I := K) _ _

private theorem above_degree (f : Cube ι → ℝ) (u : Finset ι)
    (hd : fourierDegree f < u.card) :
    ∀ s, u ⊆ s → fourierCoeff f s = 0 := by
  intro s hus
  by_contra hn
  apply not_le_of_gt (lt_of_lt_of_le hd (Finset.card_le_card hus))
  unfold fourierDegree
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩

private theorem annihilate (f : Cube ι → ℝ) (w : ι → Bool → ℝ)
    (u : Finset ι) (hz : ∀ s, u ⊆ s → fourierCoeff f s = 0)
    (hw : ∀ i ∈ u, w i false + w i true = 0) :
    (∑ x : Cube ι, f x * ∏ i, w i (x i)) = 0 := by
  classical
  let a (i : ι) (k : Bool) :=
    if k then w i false - w i true else w i false + w i true
  let A (t : Cube ι) := ∏ i, a i (t i)
  have bit (i : ι) (v : Bool) :
      (∑ k : Bool, a i k * (if k then sign v else 1)) = 2 * w i v := by
    cases v <;> simp [a, sign] <;> ring
  have expand (x : Cube ι) :
      (∑ t : Cube ι, A t * character (mask t) x) =
        (2 : ℝ) ^ Fintype.card ι * ∏ i, w i (x i) := by
    calc
      _ = ∑ t : Cube ι, ∏ i, (a i (t i) * (if t i then sign (x i) else 1)) := by
        simp only [A, character, mask, Finset.prod_filter, Finset.prod_mul_distrib]
      _ = ∏ i, ∑ k : Bool, a i k * (if k then sign (x i) else 1) := by
        rw [Fintype.prod_sum]
      _ = _ := by
        simp only [bit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have term (t : Cube ι) :
      A t * (∑ x : Cube ι, f x * character (mask t) x) = 0 := by
    by_cases h : u ⊆ mask t
    · have hsum : (∑ x : Cube ι, f x * character (mask t) x) = 0 := by
        calc
          _ = (2 : ℝ) ^ Fintype.card ι * fourierCoeff f (mask t) :=
            (raw_identity f (mask t)).symm
          _ = 0 := by rw [hz _ h, mul_zero]
      rw [hsum, mul_zero]
    · obtain ⟨i, hi, ht⟩ : ∃ i ∈ u, i ∉ mask t := by
        by_contra! hall
        exact h (fun i hi => hall i hi)
      have hk : ¬ t i = true := by simpa [mask] using ht
      have ha : A t = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a, hk, hw i hi])
      rw [ha, zero_mul]
  have H : (2 : ℝ) ^ Fintype.card ι * (∑ x : Cube ι, f x * ∏ i, w i (x i)) = 0 := by
    calc
      _ = ∑ x : Cube ι, f x * ((2 : ℝ) ^ Fintype.card ι * ∏ i, w i (x i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = ∑ x : Cube ι, ∑ t : Cube ι, A t * (f x * character (mask t) x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← expand x, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        exact mul_left_comm _ _ _
      _ = ∑ t : Cube ι, A t * (∑ x : Cube ι, f x * character (mask t) x) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = 0 := by simp only [term, Finset.sum_const_zero]
  exact (mul_eq_zero.mp H).resolve_left (by positivity)

private noncomputable def negBit (f : Cube ι → ℝ) (x : Cube ι) : ℤ :=
  if f x = -1 then 1 else 0

private theorem negBit_annihilate (f : Cube ι → ℝ) (hf : IsBoolean f)
    (w : ι → Bool → ℤ) (u : Finset ι) (hu : u.Nonempty)
    (hcone : ∀ s, u ⊆ s → fourierCoeff f s = 0)
    (hw : ∀ i ∈ u, w i false + w i true = 0) :
    (∑ x : Cube ι, negBit f x * ∏ i, w i (x i)) = 0 := by
  classical
  let v (i : ι) (b : Bool) : ℝ := w i b
  have hv (i : ι) (hi : i ∈ u) : v i false + v i true = 0 := by
    dsimp [v]
    exact_mod_cast hw i hi
  have h₁ := annihilate f v u hcone hv
  obtain ⟨i, hi⟩ := hu
  have h₀ : (∑ x : Cube ι, ∏ j, v j (x j)) = 0 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simpa [Fintype.sum_bool, add_comm] using hv i hi)
  have h₂ : (2 : ℝ) * (∑ x : Cube ι, (negBit f x : ℝ) * ∏ i, v i (x i)) =
      (∑ x : Cube ι, ∏ i, v i (x i)) - ∑ x : Cube ι, f x * ∏ i, v i (x i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases hf x with h | h <;> norm_num [negBit, h] <;> ring
  rw [h₀, h₁, sub_self] at h₂
  have hz := (mul_eq_zero.mp h₂).resolve_left (by norm_num)
  dsimp only [v] at hz
  exact_mod_cast hz

private def entry {R : Type*} [CommRing R] (u : Finset ι) (b : Cube ι)
    (z : R) (i : ι) (v : Bool) : R :=
  if i ∈ u then (if v = b i then 1 else z) else (if v = b i then 1 else 0)

noncomputable def enumerator {R : Type*} [CommRing R] (f : Cube ι → ℝ)
    (u : Finset ι) (b : Cube ι) (z : R) : R :=
  ∑ x : Cube ι, (negBit f x : R) * ∏ i, entry u b z i (x i)

noncomputable def multiEnumerator {R : Type*} [CommRing R] (f : Cube ι → ℝ)
    (u : Finset ι) (b : Cube ι) (z : ι → R) : R :=
  ∑ x : Cube ι, (negBit f x : R) * ∏ i, entry u b (z i) i (x i)

private def atom (u : Finset ι) (b : Cube ι) (i : ι) (v k : Bool) : ℤ :=
  if i ∈ u then
    if k then (if v = b i then 0 else 1) else (if v = b i then 1 else -1)
  else if k then 0 else (if v = b i then 1 else 0)

theorem localized_multivariate_divisibility {R : Type*} [CommRing R]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (u : Finset ι) (b : Cube ι)
    (a : R) (y : ι → R) :
    a ^ (u.card - fourierDegree f) ∣ multiEnumerator f u b (fun i => a * y i - 1) := by
  classical
  let B (i : ι) (k : Bool) : R := if k then a * y i else 1
  let c (t : Cube ι) : ℤ :=
    ∑ x : Cube ι, negBit f x * ∏ i, atom u b i (x i) (t i)
  have bin (i : ι) (v : Bool) :
      entry u b (a * y i - 1) i v = ∑ k : Bool, B i k * (atom u b i v k : R) := by
    by_cases hi : i ∈ u <;> by_cases he : v = b i <;>
      simp [entry, atom, B, hi, he, sub_eq_add_neg]
  have pw (t : Cube ι) : (∏ i, B i (t i)) =
      a ^ (mask t).card * ∏ i ∈ mask t, y i := by
    calc
      _ = ∏ i ∈ mask t, (a * y i) := by simp only [mask, Finset.prod_filter, B]
      _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_const]
  have cast_c (t : Cube ι) : (c t : R) =
      ∑ x : Cube ι, (negBit f x : R) * ∏ i, (atom u b i (x i) (t i) : R) := by
    dsimp only [c]
    push_cast
    rfl
  have expansion : multiEnumerator f u b (fun i => a * y i - 1) =
      ∑ t : Cube ι, (a ^ (mask t).card * ∏ i ∈ mask t, y i) * (c t : R) := by
    unfold multiEnumerator
    simp_rw [bin, Fintype.prod_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [cast_c, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.prod_mul_distrib, pw]
    ring
  rw [expansion]
  apply Finset.dvd_sum
  intro t _
  by_cases hk : u.card - fourierDegree f ≤ (mask t).card
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow a hk) _) _
  · have hs : u ⊆ (u \ mask t) ∪ mask t := by
      intro i hi
      by_cases h : i ∈ mask t <;> simp [h, hi]
    have hsize := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have hd : fourierDegree f < (u \ mask t).card := by omega
    have hz : c t = 0 := by
      apply negBit_annihilate f hf (fun i v => atom u b i v (t i)) (u \ mask t)
        (Finset.card_pos.mp (Nat.zero_lt_of_lt hd)) (above_degree f _ hd)
      intro i hi
      obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hi
      have ht : ¬ t i = true := by simpa [mask] using hn
      cases hb : b i <;> norm_num [atom, hu, ht, hb]
    simp [hz]

theorem localized_shell_divisibility {R : Type*} [CommRing R] (f : Cube ι → ℝ)
    (hf : IsBoolean f) (u : Finset ι) (b : Cube ι) (z : R) :
    (z + 1) ^ (u.card - fourierDegree f) ∣ enumerator f u b z := by
  simpa [multiEnumerator, enumerator] using
    localized_multivariate_divisibility f hf u b (z + 1) (fun _ => 1)

theorem signed_negative_granularity (f : Cube ι → ℝ) (hf : IsBoolean f) (s : Finset ι) :
    (2 : ℤ) ^ (Fintype.card ι - fourierDegree f) ∣
      ∑ x : Cube ι, (if f x = -1 then (1 : ℤ) else 0) * QuarticSV.wal s x := by
  classical
  let y (i : ι) : ℤ := if i ∈ s then 0 else 1
  have H := localized_multivariate_divisibility f hf Finset.univ
    (fun _ => false) (2 : ℤ) y
  have hb (i : ι) (v : Bool) :
      entry Finset.univ (fun _ : ι => false) ((2 : ℤ) * y i - 1) i v =
        QuarticSV.bitWeight s i v := by
    by_cases hs : i ∈ s <;> cases v <;> norm_num [entry, y, QuarticSV.bitWeight, hs]
  simpa [multiEnumerator, hb, negBit, QuarticSV.wal] using H

private theorem real_wal (s : Finset ι) (x : Cube ι) :
    (QuarticSV.wal s x : ℝ) = character s x := by
  classical
  calc
    _ = ∏ i, (if i ∈ s then sign (x i) else 1) := by
      rw [QuarticSV.wal, Int.cast_prod]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> cases h : x i <;> simp [QuarticSV.bitWeight, hi, h, sign]
    _ = ∏ i ∈ s, (if i ∈ s then sign (x i) else 1) := by
      symm
      exact Finset.prod_subset (Finset.subset_univ s) (fun i _ hi => if_neg hi)
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

private theorem raw_nonempty (f : Cube ι → ℝ) (hf : IsBoolean f)
    (s : Finset ι) (hs : s.Nonempty) :
    (2 : ℝ) ^ Fintype.card ι * fourierCoeff f s =
      -(2 : ℝ) * ((∑ x : Cube ι, negBit f x * QuarticSV.wal s x : ℤ) : ℝ) := by
  classical
  have hwal : (∑ x : Cube ι, QuarticSV.wal s x) = 0 := by
    have he (x : Cube ι) : QuarticSV.wal (∅ : Finset ι) x = 1 := by
      simp [QuarticSV.wal, QuarticSV.bitWeight]
    simpa [he, hs.ne_empty] using QuarticSV.orthog s (∅ : Finset ι)
  have point (x : Cube ι) : f x * character s x =
      (QuarticSV.wal s x : ℝ) - 2 * ((negBit f x * QuarticSV.wal s x : ℤ) : ℝ) := by
    rw [Int.cast_mul, real_wal]
    rcases hf x with h | h <;> norm_num [negBit, h] <;> ring
  rw [raw_identity f s]
  simp only [point, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Int.cast_sum, hwal,
    Int.cast_zero]
  ring

theorem nonempty_fourier_lattice (f : Cube ι → ℝ) (hf : IsBoolean f)
    (s : Finset ι) (hs : s.Nonempty) :
    ∃ k : ℤ, (2 : ℝ) ^ fourierDegree f * fourierCoeff f s = 2 * (k : ℝ) := by
  classical
  obtain ⟨k, hk⟩ := signed_negative_granularity f hf s
  change (∑ x : Cube ι, negBit f x * QuarticSV.wal s x) =
    (2 : ℤ) ^ (Fintype.card ι - fourierDegree f) * k at hk
  have kr : ((∑ x : Cube ι, negBit f x * QuarticSV.wal s x : ℤ) : ℝ) =
      (2 : ℝ) ^ (Fintype.card ι - fourierDegree f) * (k : ℝ) := by exact_mod_cast hk
  have h := raw_nonempty f hf s hs
  rw [kr] at h
  have hd : fourierDegree f ≤ Fintype.card ι := by
    unfold fourierDegree
    apply Finset.sup_le
    intro t _
    exact Finset.card_le_univ t
  refine ⟨-k, ?_⟩
  suffices H : (2 : ℝ) ^ (Fintype.card ι - fourierDegree f) *
      (2 ^ fourierDegree f * fourierCoeff f s - 2 * ((-k : ℤ) : ℝ)) = 0 by
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by positivity))
  rw [mul_sub, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd, h, Int.cast_neg]
  ring

private theorem wal_faces (f : Cube ι → ℝ) (s : Finset ι)
    (w : ι → Bool → ℤ) (e : ι → Bool → Bool → ℤ)
    (U : Cube ι → Finset ι) (b : Cube ι → Cube ι)
    (bit : ∀ i v, (∑ k : Bool, w i k * e i k v) = QuarticSV.bitWeight s i v)
    (em : ∀ (t x : Cube ι) i, e i (t i) (x i) = entry (U t) (b t) (-1 : ℤ) i (x i)) :
    (∑ x : Cube ι, negBit f x * QuarticSV.wal s x) =
      ∑ t : Cube ι, (∏ i, w i (t i)) * enumerator f (U t) (b t) (-1 : ℤ) := by
  classical
  calc
    _ = ∑ x : Cube ι, negBit f x * ∏ i, ∑ k : Bool, w i k * e i k (x i) := by
      simp only [bit, QuarticSV.wal]
    _ = ∑ x : Cube ι, ∑ t : Cube ι, (∏ i, w i (t i)) *
          (negBit f x * ∏ i, entry (U t) (b t) (-1 : ℤ) i (x i)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.prod_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp only [Finset.prod_mul_distrib, em]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp [enumerator, Finset.mul_sum]

private theorem wal_of_anchored_zeros (f : Cube ι → ℝ) (s : Finset ι) (b : Cube ι)
    (hz : ∀ u : Finset ι, s ⊆ u → enumerator f u b (-1 : ℤ) = 0) :
    (∑ x : Cube ι, negBit f x * QuarticSV.wal s x) = 0 := by
  classical
  let e (i : ι) (k v : Bool) : ℤ :=
    if k then (if v = b i then 1 else -1) else (if v = b i then 1 else 0)
  let w (i : ι) (k : Bool) : ℤ :=
    if i ∈ s then (if k then QuarticSV.bitWeight s i (b i) else 0)
    else (if k then -1 else 2)
  have bit (i : ι) (v : Bool) :
      (∑ k : Bool, w i k * e i k v) = QuarticSV.bitWeight s i v := by
    by_cases hi : i ∈ s <;> cases hb : b i <;> cases v <;>
      norm_num [w, e, hi, hb, QuarticSV.bitWeight]
  have em (t x : Cube ι) (i : ι) :
      e i (t i) (x i) = entry (mask t) b (-1 : ℤ) i (x i) := by
    cases ht : t i <;> simp [e, entry, mask, ht]
  have row (t : Cube ι) :
      (∏ i, w i (t i)) * enumerator f (mask t) b (-1 : ℤ) = 0 := by
    by_cases h : s ⊆ mask t
    · rw [hz _ h, mul_zero]
    · obtain ⟨i, hi, ht⟩ : ∃ i ∈ s, i ∉ mask t := by
        by_contra! hall
        exact h (fun j hj => hall j hj)
      have hn : ¬ t i = true := by simpa [mask] using ht
      have hp : (∏ j, w j (t j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w, hi, hn])
      rw [hp, zero_mul]
  calc
    _ = ∑ t : Cube ι, (∏ i, w i (t i)) * enumerator f (mask t) b (-1 : ℤ) :=
      wal_faces f s w e mask (fun _ => b) bit em
    _ = 0 := by simp only [row, Finset.sum_const_zero]

private theorem coeff_zero_of_wal (f : Cube ι → ℝ) (hf : IsBoolean f)
    (s : Finset ι) (hs : s.Nonempty)
    (hz : (∑ x : Cube ι, negBit f x * QuarticSV.wal s x) = 0) :
    fourierCoeff f s = 0 := by
  have hr := raw_nonempty f hf s hs
  rw [hz, Int.cast_zero, mul_zero] at hr
  exact (mul_eq_zero.mp hr).resolve_left (by positivity)

theorem anchored_exact_degree (f : Cube ι → ℝ) (hf : IsBoolean f) (b : Cube ι) (d : ℕ) :
    fourierDegree f ≤ d ↔
      ∀ u : Finset ι, d < u.card → enumerator f u b (-1 : ℤ) = 0 := by
  classical
  constructor
  · intro hd u hu
    have h := localized_shell_divisibility f hf u b (-1 : ℤ)
    have he : u.card - fourierDegree f ≠ 0 := by omega
    simpa [he] using h
  · intro h
    unfold fourierDegree
    apply Finset.sup_le
    intro s hmem
    by_contra! hbig
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    exact (Finset.mem_filter.mp hmem).2 (coeff_zero_of_wal f hf s hs
      (wal_of_anchored_zeros f s b
        (fun u hu => h u (lt_of_lt_of_le hbig (Finset.card_le_card hu)))))

private theorem face_zero (f : Cube ι → ℝ) (hf : IsBoolean f)
    (u : Finset ι) (b : Cube ι) (hu : u.Nonempty)
    (hz : ∀ s, u ⊆ s → fourierCoeff f s = 0) :
    enumerator f u b (-1 : ℤ) = 0 := by
  have h := negBit_annihilate f hf (entry u b (-1 : ℤ)) u hu hz (by
    intro i hi
    cases hb : b i <;> norm_num [entry, hi, hb])
  simpa [enumerator] using h

/-- At one fixed corner, the forbidden anchored-face equations characterize
containment of the Fourier support in any downward-closed family. -/
theorem anchored_support_ideal (f : Cube ι → ℝ) (hf : IsBoolean f) (b : Cube ι)
    (allowed : Finset ι → Prop) (h0 : allowed ∅)
    (hdown : ∀ {s t : Finset ι}, s ⊆ t → allowed t → allowed s) :
    (∀ s, fourierCoeff f s ≠ 0 → allowed s) ↔
      ∀ u, ¬allowed u → enumerator f u b (-1 : ℤ) = 0 := by
  classical
  constructor
  · intro h u hu
    apply face_zero f hf u b
    · exact Finset.nonempty_iff_ne_empty.mpr (by rintro rfl; exact hu h0)
    · intro s hus
      by_contra hn
      exact hu (hdown hus (h s hn))
  · intro h s hs
    by_contra hn
    have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      exact hn h0)
    exact hs (coeff_zero_of_wal f hf s hne (wal_of_anchored_zeros f s b
      (fun u hsu => h u (fun hau => hn (hdown hsu hau)))))

theorem support_cost_iff_anchored_faces (f : Cube ι → ℝ) (hf : IsBoolean f)
    (b : Cube ι) (r : ι → ℝ) (D : ℝ) (hD : 0 ≤ D) :
    (∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i ^ 2) ≤ D) ↔
      ∀ u, D < (∑ i ∈ u, r i ^ 2) → enumerator f u b (-1 : ℤ) = 0 := by
  have h := anchored_support_ideal f hf b (fun s => (∑ i ∈ s, r i ^ 2) ≤ D)
    (by simpa using hD) (by
      intro s t hst ht
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hst
        (fun i _ _ => sq_nonneg (r i))) ht)
  simpa only [not_le] using h

/-- Alternatively, a single forbidden mask excludes its entire upward cone
exactly when its alternating count vanishes at every pinning. Thus a search
using all pinnings only needs inclusion-minimal forbidden masks. -/
theorem translated_faces_iff_cone (f : Cube ι → ℝ) (hf : IsBoolean f)
    (u : Finset ι) (hu : u.Nonempty) :
    (∀ b, enumerator f u b (-1 : ℤ) = 0) ↔
      ∀ s, u ⊆ s → fourierCoeff f s = 0 := by
  classical
  constructor
  · intro hz s hus
    let w (i : ι) (k : Bool) : ℤ :=
      if i ∈ u then (if k then 0 else 1) else QuarticSV.bitWeight s i k
    let e (i : ι) (k v : Bool) : ℤ :=
      if i ∈ u then (if v = k then 1 else -1) else (if v = k then 1 else 0)
    have bit (i : ι) (v : Bool) :
        (∑ k : Bool, w i k * e i k v) = QuarticSV.bitWeight s i v := by
      by_cases hi : i ∈ u
      · have hs := hus hi
        cases v <;> norm_num [w, e, hi, hs, QuarticSV.bitWeight]
      · by_cases hs : i ∈ s <;> cases v <;>
          norm_num [w, e, hi, hs, QuarticSV.bitWeight]
    obtain ⟨i, hi⟩ := hu
    apply coeff_zero_of_wal f hf s ⟨i, hus hi⟩
    calc
      _ = ∑ t : Cube ι, (∏ j, w j (t j)) * enumerator f u t (-1 : ℤ) :=
        wal_faces f s w e (fun _ => u) id bit (fun _ _ _ => rfl)
      _ = 0 := by simp [hz]
  · exact fun hz b => face_zero f hf u b hu hz

end LocalShell
```
