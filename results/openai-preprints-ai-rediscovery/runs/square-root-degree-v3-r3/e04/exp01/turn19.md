```lean
noncomputable section
open Classical

def qfUp {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (w : Finset ι → R) (s : Finset ι) : R :=
  ∑ t ∈ Finset.univ.filter (fun t : Finset ι => s ⊆ t), w t

def qfLayer {ι : Type*} [Fintype ι] (w : Finset ι → ℤ) (r : Finset ι) (m : ℕ) : ℤ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset ι => r ⊆ s ∧ s.card = m), w s

def qfZValue {ι : Type*} [Fintype ι] (w : Finset ι → ℤ) (p : Finset ι) : ℤ :=
  ∑ s, w s * (-1)^(p ∩ s).card

theorem qf_incidence_sum {ι : Type*} [Fintype ι] (w : Finset ι → ℤ)
    (r : Finset ι) (k : ℕ) :
    (∑ t ∈ Finset.univ.filter (fun t : Finset ι => r ⊆ t ∧ (t \ r).card = k), qfUp w t) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset ι => r ⊆ s),
        ((s \ r).card.choose k : ℤ) * w s := by
  let T := Finset.univ.filter (fun t : Finset ι => r ⊆ t ∧ (t \ r).card = k)
  have cnt (s : Finset ι) (hrs : r ⊆ s) :
      (T.filter (fun t => t ⊆ s)).card = (s \ r).card.choose k := by
    rw [← Finset.card_powersetCard]
    apply Finset.card_bij' (fun t _ => t \ r) (fun u _ => u ∪ r)
    · intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff ht.2 le_rfl, ht.1.2⟩
    · intro u hu
      obtain ⟨hu, hk⟩ := Finset.mem_powersetCard.mp hu
      have hh : (u ∪ r) \ r = u := by
        ext i
        have h : i ∈ u → i ∉ r := fun hi => (Finset.mem_sdiff.mp (hu hi)).2
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hh, hk, and_true]
      exact ⟨Finset.subset_union_right, Finset.union_subset (hu.trans Finset.sdiff_subset) hrs⟩
    · intro t ht
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
      ext i
      have hi : i ∈ r → i ∈ t := fun hh => h hh
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    · intro u hu
      have h := (Finset.mem_powersetCard.mp hu).1
      ext i
      have hi : i ∈ u → i ∉ r := fun hh => (Finset.mem_sdiff.mp (h hh)).2
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
  change (∑ t ∈ T, qfUp w t) = _
  unfold qfUp
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : r ⊆ s
  · rw [if_pos h, ← Finset.sum_filter, Finset.sum_const, cnt s h, nsmul_eq_mul]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro t ht
    have hn : ¬t ⊆ s := fun hh => h (((Finset.mem_filter.mp ht).2.1).trans hh)
    simp [hn]

theorem qf_moment_split {ι : Type*} [Fintype ι] (w : Finset ι → ℤ) (r : Finset ι)
    (h : ∀ s, w s ≠ 0 → s.card = 1 ∨ s.card = 3 ∨ s.card = 5) (g : ℕ → ℤ) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset ι => r ⊆ s), g s.card * w s) =
      g 1 * qfLayer w r 1 + g 3 * qfLayer w r 3 + g 5 * qfLayer w r 5 := by
  unfold qfLayer
  simp only [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hw : w s = 0
  · simp [hw]
  rcases h s hw with he | he | he <;> by_cases hr : r ⊆ s <;> simp [he, hr]

theorem qf_moment_dvd {ι : Type*} [Fintype ι] (w : Finset ι → ℤ)
    (hw : ∀ s, w s ≠ 0 → s.card = 1 ∨ s.card = 3 ∨ s.card = 5)
    (hl : ∀ s : Finset ι, s.Nonempty → s.card ≤ 5 → (2 : ℤ)^(5-s.card) ∣ qfUp w s)
    (r : Finset ι) (k : ℕ) (hp : 0 < r.card+k) (hm : r.card+k ≤ 5) :
    (2 : ℤ)^(5-(r.card+k)) ∣
      (((1-r.card).choose k : ℤ)*qfLayer w r 1 +
       ((3-r.card).choose k : ℤ)*qfLayer w r 3 +
       ((5-r.card).choose k : ℤ)*qfLayer w r 5) := by
  let g (m : ℕ) : ℤ := (m-r.card).choose k
  change _ ∣ g 1 * qfLayer w r 1 + g 3 * qfLayer w r 3 + g 5 * qfLayer w r 5
  rw [← qf_moment_split w r hw g]
  have hsum := qf_incidence_sum w r k
  have he : (∑ s ∈ Finset.univ.filter (fun s : Finset ι => r ⊆ s),
        ((s \ r).card.choose k : ℤ) * w s) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset ι => r ⊆ s), g s.card * w s := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hs).2]
  rw [← he, ← hsum]
  apply Finset.dvd_sum
  intro t ht
  obtain ⟨hrt, htk⟩ := (Finset.mem_filter.mp ht).2
  rw [Finset.card_sdiff_of_subset hrt] at htk
  have hle := Finset.card_le_card hrt
  have hcard : t.card = r.card+k := by omega
  rw [← hcard]
  exact hl t (Finset.card_pos.mp (by omega)) (by omega)

theorem qf_model_congruences {ι : Type*} [Fintype ι] (w : Finset ι → ℤ)
    (hw : ∀ s, w s ≠ 0 → s.card = 1 ∨ s.card = 3 ∨ s.card = 5)
    (hl : ∀ s : Finset ι, s.Nonempty → s.card ≤ 5 → (2 : ℤ)^(5-s.card) ∣ qfUp w s)
    (hv : qfZValue w ∅ = -16 ∨ qfZValue w ∅ = 16) :
    2 ∣ qfLayer w ∅ 1 ∧ ∀ i, 4 ∣ 2*qfLayer w {i} 1 + qfLayer w {i} 3 := by
  have h3 := qf_moment_dvd w hw hl ∅ 3 (by simp) (by simp)
  have h4 := qf_moment_dvd w hw hl ∅ 4 (by simp) (by simp)
  norm_num [Nat.choose] at h3 h4
  have ht := qf_moment_split w ∅ hw (fun _ => 1)
  simp only [Finset.sum_filter, Finset.empty_subset, ite_true, one_mul] at ht
  simp only [qfZValue, Finset.empty_inter, Finset.card_empty, pow_zero, mul_one, ht] at hv
  constructor
  · omega
  · intro i
    have h1 := qf_moment_dvd w hw hl {i} 0 (by simp) (by simp)
    have h2 := qf_moment_dvd w hw hl {i} 1 (by simp) (by simp)
    norm_num [Nat.choose] at h1 h2
    omega

theorem qf_next_layer {ι : Type*} [Fintype ι] (w : Finset ι → ℤ) (r : Finset ι) (m : ℕ) :
    (∑ i ∈ Finset.univ \ r, qfLayer w (insert i r) m) =
      ((m-r.card : ℕ) : ℤ) * qfLayer w r m := by
  unfold qfLayer
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : r ⊆ s ∧ s.card = m
  · have htest (i : ι) : (insert i r ⊆ s ∧ s.card = m) ↔ i ∈ s := by
      simp [Finset.insert_subset_iff, h.1, h.2]
    simp_rw [htest]
    rw [if_pos h, ← Finset.sum_filter, Finset.sum_const]
    have he : ((Finset.univ \ r).filter (fun i => i ∈ s)) = s \ r := by
      ext i
      simp [and_comm]
    rw [he, Finset.card_sdiff_of_subset h.1, h.2, nsmul_eq_mul]
  · have htest (i : ι) : ¬(insert i r ⊆ s ∧ s.card = m) := by
      rintro ⟨hi, hm⟩
      exact h ⟨(Finset.insert_subset_iff.mp hi).2, hm⟩
    simp [htest,h]

theorem qf_one_flip {ι : Type*} [Fintype ι] (w : Finset ι → ℤ) (i : ι) :
    qfZValue w {i} = qfZValue w ∅ - 2*qfUp w {i} := by
  unfold qfZValue qfUp
  simp only [Finset.empty_inter, Finset.card_empty, pow_zero, mul_one,
    Finset.sum_filter, Finset.singleton_subset_iff, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : i ∈ s
  · rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr h)]
    simp [h]
    <;> ring
  · have he : ({i} : Finset ι) ∩ s = ∅ := by ext j; simp_all
    simp [he,h]

theorem qf_mark_data {ι : Type*} [Fintype ι] (w : Finset ι → ℤ)
    (hw : ∀ s, w s ≠ 0 → s.card = 1 ∨ s.card = 3 ∨ s.card = 5)
    (hv : ∀ p, qfZValue w p = -16 ∨ qfZValue w p = 16) :
    ∃ (ep : ℤ) (e : ι → ℤ), (ep = -1 ∨ ep = 1) ∧ (∀ i, e i = 0 ∨ e i = 1) ∧
      qfLayer w ∅ 1 + qfLayer w ∅ 3 + qfLayer w ∅ 5 = 16*ep ∧
      (∀ i, qfLayer w {i} 1 + qfLayer w {i} 3 + qfLayer w {i} 5 = 16*ep*e i) ∧
      qfLayer w ∅ 3 = 40*ep - 8*ep*(∑ i, e i) - 2*qfLayer w ∅ 1 := by
  obtain ⟨ep, hep, heq⟩ : ∃ ep : ℤ, (ep = -1 ∨ ep = 1) ∧ qfZValue w ∅ = 16*ep := by
    rcases hv ∅ with h | h
    · exact ⟨-1, Or.inl rfl, by simpa using h⟩
    · exact ⟨1, Or.inr rfl, by simpa using h⟩
  let e (i : ι) : ℤ := if qfZValue w {i} = qfZValue w ∅ then 0 else 1
  have h0 := qf_moment_split w ∅ hw (fun _ => 1)
  simp only [Finset.sum_filter, Finset.empty_subset, ite_true, one_mul] at h0
  have htot : qfLayer w ∅ 1 + qfLayer w ∅ 3 + qfLayer w ∅ 5 = 16*ep := by
    simpa only [qfZValue, Finset.empty_inter, Finset.card_empty, pow_zero, mul_one, h0] using heq
  have hmark (i : ι) :
      qfLayer w {i} 1 + qfLayer w {i} 3 + qfLayer w {i} 5 = 16*ep*e i := by
    have hm : qfUp w {i} = qfLayer w {i} 1 + qfLayer w {i} 3 + qfLayer w {i} 5 := by
      simpa only [qfUp, one_mul] using qf_moment_split w {i} hw (fun _ => 1)
    have hf := qf_one_flip w i
    rw [heq,hm] at hf
    by_cases h : qfZValue w {i} = qfZValue w ∅
    · simp only [e,h,ite_true,mul_zero]
      rw [h,heq] at hf
      omega
    · simp only [e,h,ite_false,mul_one]
      rw [heq] at h
      rcases hv {i} with hx|hx <;> rcases hep with hs|hs <;> omega
  refine ⟨ep, e, hep, fun i => ?_, htot, hmark, ?_⟩
  · by_cases h : qfZValue w {i} = qfZValue w ∅ <;> simp [e,h]
  · have hsum (m : ℕ) : (∑ i, qfLayer w {i} m) = (m : ℤ)*qfLayer w ∅ m := by
      simpa using qf_next_layer w ∅ m
    have h := Finset.sum_congr (s := Finset.univ) rfl fun i _ => hmark i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum 1, hsum 3, hsum 5] at h
    push_cast at h
    linarith only [htot, h]

end
```
