```lean
namespace ParitySplice

private def mask {ι : Type*} [DecidableEq ι] (r s : Finset ι) : Finset ι :=
  (r \ s) ∪ (s \ r)

private theorem char_mul {ι : Type*} [DecidableEq ι] (r s : Finset ι) (x : Cube ι) :
    character r x * character s x = character (mask r s) x := by
  induction r using Finset.induction_on generalizing s with
  | empty => simp [mask, character]
  | @insert a r ha ih =>
    rw [ch_ins ha]
    by_cases hs : a ∈ s
    · have he : mask (insert a r) s = mask r (s.erase a) := by
        ext b
        by_cases h : b = a <;> simp [mask, h, ha, hs]
      rw [he, ← ih (s.erase a), ch_split hs x]
      cases h : x a <;> simp [sign]
    · have he : mask (insert a r) s = insert a (mask r s) := by
        ext b
        by_cases h : b = a <;> simp [mask, h, ha, hs]
      have hn : a ∉ mask r s := by simp [mask, ha, hs]
      rw [he, ch_ins hn, ← ih s]
      ring

noncomputable def gate {ι : Type*} [DecidableEq ι] (j : ι) (r : Finset ι)
    (p q : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  (p x + q x + character (insert j r) x * (p x - q x)) / 2

theorem gate_boolean {ι : Type*} [DecidableEq ι] (j : ι) (r : Finset ι)
    {p q : Cube ι → ℝ} (hp : IsBoolean p) (hq : IsBoolean q) :
    IsBoolean (gate j r p q) := by
  intro x
  have hh := cut_char_self (insert j r) x
  have hz : (character (insert j r) x - 1) * (character (insert j r) x + 1) = 0 := by
    nlinarith only [hh]
  rcases mul_eq_zero.mp hz with h | h
  · have hc : character (insert j r) x = 1 := by linarith
    have he : gate j r p q x = p x := by unfold gate; rw [hc]; ring
    rwa [he]
  · have hc : character (insert j r) x = -1 := by linarith
    have he : gate j r p q x = q x := by unfold gate; rw [hc]; ring
    rwa [he]

private theorem raw_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (r s : Finset ι) (p q : Cube ι → ℝ) :
    2 * fourierCoeff (gate j r p q) s =
      fourierCoeff p s + fourierCoeff q s +
      (fourierCoeff p (mask (insert j r) s) - fourierCoeff q (mask (insert j r) s)) := by
  let v := mask (insert j r) s
  have pt (x : Cube ι) :
      2 * (gate j r p q x * character s x) =
        p x * character s x + q x * character s x +
        (p x * character v x - q x * character v x) := by
    dsimp only [v]
    rw [← char_mul]
    unfold gate
    ring
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pt x)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hh
  simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average]
  dsimp only [v] at hh
  linear_combination (Fintype.card (Cube ι) : ℝ)⁻¹ * hh

private theorem flip_back {ι : Type*} [DecidableEq ι] (j : ι) {r s : Finset ι}
    (hr : j ∉ r) (hs : j ∉ s) :
    mask (insert j r) (insert j (mask r s)) = s := by
  ext a
  by_cases h : a = j <;> by_cases ar : a ∈ r <;> by_cases as' : a ∈ s <;>
    simp_all [mask]

private theorem cancel_mask {ι : Type*} [DecidableEq ι] (r s : Finset ι) :
    mask r (mask r s) = s := by
  ext a
  by_cases ar : a ∈ r <;> by_cases as' : a ∈ s <;> simp [mask, ar, as']

/-- The extra singleton can harvest the difference at *any* chosen Fourier mask,
not just at a singleton. Common and differing coefficients pay different degrees. -/
theorem splice_search_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (r : Finset ι) (hr : j ∉ r) (p q : Cube ι → ℝ)
    (hp : IsBoolean p) (hq : IsBoolean q)
    (fresh : ∀ s : Finset ι, j ∈ s → fourierCoeff p s = 0 ∧ fourierCoeff q s = 0)
    (d : ℕ) :
    let F := gate j r p q
    IsBoolean F ∧
    2 * singletonSum F =
      singletonSum p + singletonSum q + (fourierCoeff p r - fourierCoeff q r) ∧
    (fourierDegree F ≤ d ↔
      ∀ s : Finset ι, j ∉ s →
        (d < s.card → fourierCoeff p s + fourierCoeff q s = 0) ∧
        (d < ((r \ s) ∪ (s \ r)).card + 1 → fourierCoeff p s = fourierCoeff q s)) := by
  let F := gate j r p q
  change IsBoolean F ∧ _ ∧ (fourierDegree F ≤ d ↔ _)
  have laws (s : Finset ι) (hs : j ∉ s) :
      2 * fourierCoeff F s = fourierCoeff p s + fourierCoeff q s ∧
      2 * fourierCoeff F (insert j (mask r s)) = fourierCoeff p s - fourierCoeff q s := by
    have hj : j ∈ mask (insert j r) s := by simp [mask, hs]
    obtain ⟨h₁,h₂⟩ := fresh _ hj
    obtain ⟨h₃,h₄⟩ := fresh _ (Finset.mem_insert_self j (mask r s))
    constructor
    · simpa only [F, h₁, h₂, sub_zero, add_zero] using raw_coeff j r s p q
    · simpa only [F, h₃, h₄, zero_add, flip_back j hr hs] using
        raw_coeff j r (insert j (mask r s)) p q
  have degtest : fourierDegree F ≤ d ↔
      ∀ s : Finset ι, d < s.card → fourierCoeff F s = 0 := by
    classical
    constructor
    · intro hd s hs
      by_contra hn
      have hh : s.card ≤ fourierDegree F :=
        Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      omega
    · intro h
      apply Finset.sup_le
      intro s hs
      by_contra! hb
      exact (Finset.mem_filter.mp hs).2 (h s hb)
  refine ⟨gate_boolean j r hp hq, ?_, ?_⟩
  · have one (a : ι) : 2 * fourierCoeff F {a} =
        fourierCoeff p {a} + fourierCoeff q {a} +
        (if a = j then fourierCoeff p r - fourierCoeff q r else 0) := by
      by_cases ha : a = j
      · subst a
        obtain ⟨hz,hw⟩ := fresh {j} (Finset.mem_singleton_self j)
        simpa [hz, hw, mask] using (laws r hr).2
      · simpa [ha] using (laws {a} (by simp [Ne.symm ha])).1
    change 2 * singletonSum F = _
    simp only [singletonSum, Finset.mul_sum, one, Finset.sum_add_distrib]
    simp
  · rw [degtest]
    constructor
    · intro h s hs
      obtain ⟨ha,hb⟩ := laws s hs
      have hn : j ∉ mask r s := by simp [mask, hr, hs]
      constructor
      · intro hd
        rw [h s hd, mul_zero] at ha
        exact ha.symm
      · intro hd
        have hbig : d < (insert j (mask r s)).card := by
          rwa [Finset.card_insert_of_notMem hn]
        rw [h _ hbig, mul_zero] at hb
        linarith
    · intro h t ht
      by_cases hj : j ∈ t
      · let u := t.erase j
        let s := mask r u
        have hu : j ∉ u := Finset.notMem_erase _ _
        have hs : j ∉ s := by simp [s, mask, hr, hu]
        have he : mask r s = u := cancel_mask r u
        have hh : insert j (mask r s) = t := by rw [he]; exact Finset.insert_erase hj
        have hd : d < (mask r s).card + 1 := by
          rw [he]
          exact lt_of_lt_of_eq ht (Finset.card_erase_add_one hj).symm
        have hh' := (laws s hs).2
        rw [hh, (h s hs).2 hd, sub_self] at hh'
        linarith
      · have hh := (laws t hj).1
        rw [(h t hj).1 ht] at hh
        linarith

end ParitySplice
```
