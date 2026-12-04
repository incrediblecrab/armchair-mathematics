```lean
noncomputable section
open Classical

def qfLayer {ι : Type*} [Fintype ι] (w : Finset ι → ℤ) (r : Finset ι) (m : ℕ) : ℤ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset ι => r ⊆ s ∧ s.card = m), w s

theorem qf_pack_row {ι : Type*} [Fintype ι] (w : Finset ι → ℤ) (r : Finset ι)
    (h : ∀ s, w s ≠ 0 → s.card = 1 ∨ s.card = 3 ∨ s.card = 5)
    (n k shift : ℕ) :
    (∑ s, if r ⊆ s then w s * q13K n k (s.card-shift) else 0) =
      q13Row n k shift (qfLayer w r 1) (qfLayer w r 3) (qfLayer w r 5) := by
  unfold q13Row qfLayer
  simp only [Finset.sum_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hw : w s = 0
  · simp [hw]
  rcases h s hw with he | he | he <;> by_cases hr : r ⊆ s <;> simp [he, hr]

theorem qf13_global_vertex_rows {ι : Type*} [Fintype ι] (w : Finset ι → ℤ)
    (D : Finset ι)
    (hw : ∀ s, w s ≠ 0 → s ⊆ D ∧ (s.card = 1 ∨ s.card = 3 ∨ s.card = 5))
    (hband : ∀ (p d : Finset ι), Disjoint p d → ∀ k,
      q13Band d.card k
        (∑ s, w s * (-1)^(p ∩ s).card * q13K d.card k (d ∩ s).card) = true)
    (k : ℕ) :
    let A := qfLayer w ∅ 1
    let B := qfLayer w ∅ 3
    let C := qfLayer w ∅ 5
    q13Band D.card k (q13Row D.card k 0 A B C) = true ∧
    ∀ i ∈ D,
      let a := qfLayer w {i} 1
      let b := qfLayer w {i} 3
      let c := qfLayer w {i} 5
      let m := D.card-1
      let base := q13Row m k 0 (A-a) (B-b) (C-c)
      let delta := q13Row m k 1 a b c
      q13Band m k (base+delta) = true ∧ q13Band m k (base-delta) = true := by
  dsimp only
  have H (s : Finset ι) (hs : w s ≠ 0) := (hw s hs).2
  have hp := qf_pack_row w ∅ H D.card k 0
  simp only [Finset.empty_subset, ite_true, Nat.sub_zero] at hp
  constructor
  · rw [← hp, ← hband ∅ D (by simp) k]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    by_cases hz : w s = 0
    · simp [hz]
    simp [Finset.inter_eq_right.mpr (hw s hz).1]
  intro i hi
  let m := D.card-1
  have hm : (D.erase i).card = m := Finset.card_erase_of_mem hi
  have eqrow (p : Finset ι) (ep : ℤ) (hdis : Disjoint p (D.erase i))
      (hsign : ∀ s : Finset ι, (-1 : ℤ)^(p ∩ s).card = if i ∈ s then ep else 1) :
      q13Band m k
        (q13Row m k 0 (qfLayer w ∅ 1 - qfLayer w {i} 1)
          (qfLayer w ∅ 3 - qfLayer w {i} 3) (qfLayer w ∅ 5 - qfLayer w {i} 5) +
         ep * q13Row m k 1 (qfLayer w {i} 1) (qfLayer w {i} 3) (qfLayer w {i} 5)) = true := by
    have hu := qf_pack_row w ∅ H m k 0
    have h₀ := qf_pack_row w {i} H m k 0
    have h₁ := qf_pack_row w {i} H m k 1
    simp only [Finset.empty_subset, ite_true, Finset.singleton_subset_iff, Nat.sub_zero] at hu h₀ h₁
    have hh := hband p (D.erase i) hdis k
    rw [hm] at hh
    rw [← hh]
    congr 1
    have hr : q13Row m k 0 (qfLayer w ∅ 1 - qfLayer w {i} 1)
        (qfLayer w ∅ 3 - qfLayer w {i} 3) (qfLayer w ∅ 5 - qfLayer w {i} 5) =
        q13Row m k 0 (qfLayer w ∅ 1) (qfLayer w ∅ 3) (qfLayer w ∅ 5) -
          q13Row m k 0 (qfLayer w {i} 1) (qfLayer w {i} 3) (qfLayer w {i} 5) := by
      unfold q13Row
      ring
    rw [hr, ← hu, ← h₀, ← h₁, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hz : w s = 0
    · simp [hz]
    have hsub := (hw s hz).1
    have hcut : (D.erase i) ∩ s = s.erase i := by
      ext j
      have hh : j ∈ s → j ∈ D := fun hj => hsub hj
      simp only [Finset.mem_inter, Finset.mem_erase]
      tauto
    rw [hcut, hsign]
    by_cases his : i ∈ s
    · simp [his, Finset.card_erase_of_mem his]
      <;> ring
    · simp [his]
  constructor
  · simpa [m] using eqrow ∅ 1 (by simp) (fun s => by simp)
  · have hnot : Disjoint ({i} : Finset ι) (D.erase i) := by simp
    have hsg (s : Finset ι) :
        (-1 : ℤ)^(({i} : Finset ι) ∩ s).card = if i ∈ s then -1 else 1 := by
      by_cases h : i ∈ s
      · rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr h)]
        simp [h]
      · have he : ({i} : Finset ι) ∩ s = ∅ := by ext j; simp_all
        simp [he, h]
    simpa [m, sub_eq_add_neg] using eqrow {i} (-1) hnot hsg

end
```
