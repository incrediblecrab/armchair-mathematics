```lean
namespace LocalShell

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def mask (t : Cube ι) : Finset ι :=
  Finset.univ.filter (fun i => t i = true)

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
    cases v <;> simp [Fintype.sum_bool, a, sign] <;> ring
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
        apply (not_le_of_gt hlt)
        unfold fourierDegree
        exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
      change (Fintype.card (Cube ι) : ℝ)⁻¹ *
        (∑ x : Cube ι, f x * character (mask t) x) = 0 at hz
      rw [(mul_eq_zero.mp hz).resolve_left (inv_ne_zero hc), mul_zero]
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
        simp only [← expand, Finset.mul_sum, mul_left_comm]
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

/-- Negative-output distance enumerator on the face free on `u` and pinned
to `b` elsewhere. Taking `z = Polynomial.X` gives the ordinary shell polynomial. -/
noncomputable def enumerator {R : Type*} [CommRing R] (f : Cube ι → ℝ)
    (u : Finset ι) (b : Cube ι) (z : R) : R :=
  ∑ x : Cube ι, (negBit f x : R) * ∏ i, entry u b z i (x i)

private def atom (u : Finset ι) (b : Cube ι) (i : ι) (v k : Bool) : ℤ :=
  if i ∈ u then
    if k then (if v = b i then 0 else 1) else (if v = b i then 1 else -1)
  else if k then 0 else (if v = b i then 1 else 0)

/-- Every pinned shell polynomial has the integral factor
`(X + 1) ^ (number of free coordinates - degree)`. The same certificate
specializes to any commutative ring, including modular layer tests. -/
theorem localized_shell_divisibility {R : Type*} [CommRing R] (f : Cube ι → ℝ)
    (hf : IsBoolean f) (u : Finset ι) (b : Cube ι) (z : R) :
    (z + 1) ^ (u.card - fourierDegree f) ∣ enumerator f u b z := by
  classical
  let B (k : Bool) : R := if k then z + 1 else 1
  let c (t : Cube ι) : ℤ :=
    ∑ x : Cube ι, negBit f x * ∏ i, atom u b i (x i) (t i)
  have bin (i : ι) (v : Bool) :
      entry u b z i v = ∑ k : Bool, B k * (atom u b i v k : R) := by
    by_cases hi : i ∈ u <;> by_cases he : v = b i <;>
      simp [entry, atom, B, Fintype.sum_bool, hi, he] <;> ring
  have pw (t : Cube ι) : (∏ i, B (t i)) = (z + 1) ^ (mask t).card := by
    calc
      _ = ∏ _i ∈ mask t, (z + 1) := by simp only [mask, Finset.prod_filter, B]
      _ = _ := by simp
  have cast_c (t : Cube ι) : (c t : R) =
      ∑ x : Cube ι, (negBit f x : R) * ∏ i, (atom u b i (x i) (t i) : R) := by
    dsimp only [c]
    push_cast
    rfl
  have expansion : enumerator f u b z =
      ∑ t : Cube ι, (z + 1) ^ (mask t).card * (c t : R) := by
    unfold enumerator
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
  · exact dvd_mul_of_dvd_left (pow_dvd_pow (z + 1) hk) _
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

end LocalShell
```
