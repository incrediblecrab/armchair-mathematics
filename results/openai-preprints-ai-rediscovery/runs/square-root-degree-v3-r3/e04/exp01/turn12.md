```lean
noncomputable section
open Classical

def qfFoldSet {ι : Type*} (i j : ι) (s : Finset ι) : Finset ι :=
  if i ∈ s then
    if j ∈ s then (s.erase i).erase j else insert j (s.erase i)
  else s

def qfFoldWeight {ι : Type*} [Fintype ι] (w : Finset ι → ℤ)
    (i j : ι) (ε : ℤ) (t : Finset ι) : ℤ :=
  ∑ s, if qfFoldSet i j s = t then (if i ∈ s then ε else 1) * w s else 0

theorem qf_fold_push {ι : Type*} [Fintype ι] (w : Finset ι → ℤ)
    (i j : ι) (ε : ℤ) (v : Finset ι → ℤ) :
    (∑ t, qfFoldWeight w i j ε t * v t) =
      ∑ s, ((if i ∈ s then ε else 1) * w s) * v (qfFoldSet i j s) := by
  simp only [qfFoldWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [ite_mul]

theorem qf_fold_eval {ι : Type*} [Fintype ι] (w : Finset ι → ℤ)
    (i j : ι) (hij : i ≠ j) (ε : ℤ) (x : ι → ℤ) (hx : x j * x j = 1) :
    (∑ t, qfFoldWeight w i j ε t * ∏ k ∈ t, x k) =
      ∑ s, w s * ∏ k ∈ s, Function.update x i (ε * x j) k := by
  rw [qf_fold_push]
  apply Finset.sum_congr rfl
  intro s _
  let y := Function.update x i (ε * x j)
  have he (r : Finset ι) (hr : i ∉ r) : (∏ k ∈ r, y k) = ∏ k ∈ r, x k := by
    apply Finset.prod_congr rfl
    intro k hk
    have hki : k ≠ i := fun h => hr (h ▸ hk)
    exact Function.update_of_ne hki _ _
  by_cases hi : i ∈ s
  · have hprod : (∏ k ∈ s, y k) = (ε * x j) * ∏ k ∈ s.erase i, x k := by
      rw [← Finset.mul_prod_erase s y hi, he _ (Finset.notMem_erase i s)]
      simp [y]
    change _ = w s * ∏ k ∈ s, y k
    rw [hprod]
    by_cases hj : j ∈ s
    · have hji : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      simp only [qfFoldSet, hi, hj, ite_true]
      rw [← Finset.mul_prod_erase (s.erase i) x hji]
      linear_combination -(ε * w s * ∏ k ∈ (s.erase i).erase j, x k) * hx
    · have hji : j ∉ s.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      simp [qfFoldSet, hi, hj, Finset.prod_insert hji]
      <;> ring
  · change _ = w s * ∏ k ∈ s, y k
    simp [qfFoldSet, hi, he s hi]

theorem qf_fold_card {ι : Type*} (i j : ι) (hij : i ≠ j) (s : Finset ι) :
    (qfFoldSet i j s).card =
      if i ∈ s ∧ j ∈ s then s.card - 2 else s.card := by
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · have hji := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      simp only [qfFoldSet, hi, hj, ite_true, and_self,
        Finset.card_erase_of_mem hji, Finset.card_erase_of_mem hi]
      omega
    · have hji : j ∉ s.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have hp := Finset.card_pos.mpr ⟨i,hi⟩
      simp [qfFoldSet, hi, hj, hji, Finset.card_erase_of_mem hi]
      omega
  · simp [qfFoldSet, hi]

theorem qf_fold_singles {ι : Type*} [Fintype ι] (w : Finset ι → ℤ)
    (i j : ι) (hij : i ≠ j) (ε : ℤ) :
    (∑ t ∈ Finset.univ.filter (fun t : Finset ι => t.card = 1), qfFoldWeight w i j ε t) =
      (∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.card = 1), w s) +
      (ε - 1) * w {i} +
      ε * ∑ s ∈ Finset.univ.filter (fun s : Finset ι => i ∈ s ∧ j ∈ s ∧ s.card = 3), w s := by
  let v (s : Finset ι) : ℤ := if s.card = 1 then 1 else 0
  have hsum (g : Finset ι → ℤ) :
      (∑ t ∈ Finset.univ.filter (fun t : Finset ι => t.card = 1), g t) =
        ∑ t, g t * v t := by simp only [v, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  rw [hsum, qf_fold_push, hsum]
  have hw : w {i} = ∑ s : Finset ι, if s = {i} then w s else 0 := by simp
  rw [hw]
  simp only [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · have h₂ : 2 ≤ s.card := by
        have hsub : ({i,j} : Finset ι) ⊆ s :=
          Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
        simpa [hij] using Finset.card_le_card hsub
      have hn : s ≠ {i} := by intro h; simp [h] at h₂
      by_cases hk : s.card = 3
      · simp [v, qf_fold_card i j hij, hi, hj, hk, hn]
      · have hk' : s.card - 2 ≠ 1 := by omega
        have hk'' : s.card ≠ 1 := by omega
        simp [v, qf_fold_card i j hij, hi, hj, hk, hn, hk', hk'']
    · by_cases h : s.card = 1
      · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
        have hik : i = k := by simpa [hk] using hi
        have hs : s = {i} := hik ▸ hk
        simp [v, qf_fold_card i j hij, hi, hj, h, ite_eq_left_iff, if_pos hs]
        <;> ring
      · have hn : s ≠ {i} := fun hh => h (by simp [hh])
        simp [v, qf_fold_card i j hij, hi, hj, h, hn]
  · have hn : s ≠ {i} := fun h => hi (by simp [h])
    simp [v, qf_fold_card i j hij, hi, hn]

theorem qf_fold_active {ι : Type*} [Fintype ι] (w : Finset ι → ℤ) (D : Finset ι)
    (hw : ∀ s, w s ≠ 0 → s ⊆ D ∧ (s.card = 1 ∨ s.card = 3 ∨ s.card = 5))
    (i j : ι) (hij : i ≠ j) (hjD : j ∈ D) (ε : ℤ) :
    ∀ t, qfFoldWeight w i j ε t ≠ 0 →
      t ⊆ D.erase i ∧ (t.card = 1 ∨ t.card = 3 ∨ t.card = 5) := by
  intro t ht
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  by_cases hst : qfFoldSet i j s = t
  · have hw' : w s ≠ 0 := by intro hz; simp [hst, hz] at hs
    obtain ⟨hsub, hcard⟩ := hw s hw'
    subst t
    constructor
    · intro k hk
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
        simp only [qfFoldSet, hi, hj, ite_true, ite_false, Finset.mem_erase,
          Finset.mem_insert] at hk ⊢
      · exact ⟨hk.2.1, hsub hk.2.2⟩
      · rcases hk with rfl | ⟨hki, hks⟩
        · exact ⟨hij.symm, hjD⟩
        · exact ⟨hki, hsub hks⟩
      all_goals exact ⟨fun h => hi (h ▸ hk), hsub hk⟩
    · rw [qf_fold_card i j hij]
      split_ifs with h
      · have hsub' : ({i,j} : Finset ι) ⊆ s :=
          Finset.insert_subset_iff.mpr ⟨h.1, Finset.singleton_subset_iff.mpr h.2⟩
        have h₂ : 2 ≤ s.card := by simpa [hij] using Finset.card_le_card hsub'
        omega
      · exact hcard
  · simp [hst] at hs

end
```
