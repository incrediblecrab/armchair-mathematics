```lean
namespace LocalShell

set_option maxHeartbeats 3200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def mask (t : Cube ι) : Finset ι :=
  Finset.univ.filter (fun i => t i = true)

private theorem raw_identity (f : Cube ι → ℝ) (s : Finset ι) :
    ∀ [K : Fintype (Cube ι)],
      (2 : ℝ) ^ Fintype.card ι * fourierCoeff f s =
        ∑ x : Cube ι, f x * character s x := by
  classical
  let I : Fintype (Cube ι) := inferInstance
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_pi]
  have h : (2 : ℝ) ^ Fintype.card ι * fourierCoeff f s =
      ∑ x : Cube ι, f x * character s x := by
    rw [fourierCoeff, average, hc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  intro K
  rw [show K = I from Subsingleton.elim _ _]
  exact h

private theorem annihilate (f : Cube ι → ℝ) (w : ι → Bool → ℝ)
    (u : Finset ι) (hd : fourierDegree f < u.card)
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
    · have hlt := lt_of_lt_of_le hd (Finset.card_le_card h)
      have hz : fourierCoeff f (mask t) = 0 := by
        by_contra hn
        apply not_le_of_gt hlt
        unfold fourierDegree
        apply Finset.le_sup
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
      have hsum : (∑ x : Cube ι, f x * character (mask t) x) = 0 := by
        calc
          _ = (2 : ℝ) ^ Fintype.card ι * fourierCoeff f (mask t) :=
            (raw_identity f (mask t)).symm
          _ = 0 := by rw [hz, mul_zero]
      rw [hsum, mul_zero]
    · obtain ⟨i, hi, ht⟩ : ∃ i ∈ u, i ∉ mask t := by
        by_contra! hall
        exact h (fun i hi => hall i hi)
      have hk : ¬ t i = true := by simpa [mask] using ht
      have hz : A t = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a, hk, hw i hi])
      rw [hz, zero_mul]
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
    (w : ι → Bool → ℤ) (u : Finset ι) (hd : fourierDegree f < u.card)
    (hw : ∀ i ∈ u, w i false + w i true = 0) :
    (∑ x : Cube ι, negBit f x * ∏ i, w i (x i)) = 0 := by
  classical
  let v (i : ι) (b : Bool) : ℝ := w i b
  have hv (i : ι) (hi : i ∈ u) : v i false + v i true = 0 := by
    dsimp [v]
    exact_mod_cast hw i hi
  have h₁ := annihilate f v u hd hv
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hd)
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
      simp [entry, atom, B, hi, he]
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
      apply negBit_annihilate f hf (fun i v => atom u b i v (t i)) (u \ mask t) hd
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

theorem nonempty_fourier_lattice (f : Cube ι → ℝ) (hf : IsBoolean f)
    (s : Finset ι) (hs : s.Nonempty) :
    ∃ k : ℤ, (2 : ℝ) ^ fourierDegree f * fourierCoeff f s = 2 * (k : ℝ) := by
  classical
  obtain ⟨k, hk⟩ := signed_negative_granularity f hf s
  change (∑ x : Cube ι, negBit f x * QuarticSV.wal s x) =
    (2 : ℤ) ^ (Fintype.card ι - fourierDegree f) * k at hk
  have kr : ((∑ x : Cube ι, negBit f x * QuarticSV.wal s x : ℤ) : ℝ) =
      (2 : ℝ) ^ (Fintype.card ι - fourierDegree f) * (k : ℝ) := by exact_mod_cast hk
  have hwal : (∑ x : Cube ι, QuarticSV.wal s x) = 0 := by
    have he (x : Cube ι) : QuarticSV.wal (∅ : Finset ι) x = 1 := by
      simp [QuarticSV.wal, QuarticSV.bitWeight]
    simpa [he, hs.ne_empty] using QuarticSV.orthog s (∅ : Finset ι)
  have point (x : Cube ι) : f x * character s x =
      (QuarticSV.wal s x : ℝ) - 2 * ((negBit f x * QuarticSV.wal s x : ℤ) : ℝ) := by
    rw [Int.cast_mul, real_wal]
    rcases hf x with h | h <;> norm_num [negBit, h] <;> ring
  have h : (2 : ℝ) ^ Fintype.card ι * fourierCoeff f s =
      -(2 : ℝ) * (2 ^ (Fintype.card ι - fourierDegree f) * (k : ℝ)) := by
    rw [raw_identity f s]
    simp only [point, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Int.cast_sum, hwal,
      Int.cast_zero, kr]
    ring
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

end LocalShell
```
