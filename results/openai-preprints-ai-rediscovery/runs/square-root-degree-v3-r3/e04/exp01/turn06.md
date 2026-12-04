```lean
noncomputable section
open Classical

theorem qf_shell_fiber {ι : Type*} (u v : Finset ι) (hd : Disjoint u v)
    (k j : ℕ) (hj : j ≤ k) :
    (((u ∪ v).powersetCard k).filter (fun t => (t ∩ u).card = j)).card =
      u.card.choose j * v.card.choose (k - j) := by
  have separate (x y : Finset ι) (hx : x ⊆ u) (hy : y ⊆ v) :
      (x ∪ y) ∩ u = x ∧ (x ∪ y) ∩ v = y := by
    constructor <;> ext i <;> simp only [Finset.mem_inter, Finset.mem_union]
    all_goals
      have h₁ : i ∈ x → i ∈ u := fun h => hx h
      have h₂ : i ∈ y → i ∈ v := fun h => hy h
      have h₃ : i ∈ u → i ∈ v → False := fun h => Finset.disjoint_left.mp hd h
      tauto
  have part (t : Finset ι) (ht : t ⊆ u ∪ v) : t ∩ u ∪ t ∩ v = t := by
    ext i
    have h : i ∈ t → i ∈ u ∨ i ∈ v := fun h => Finset.mem_union.mp (ht h)
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  rw [← Finset.card_powersetCard j u, ← Finset.card_powersetCard (k - j) v,
    ← Finset.card_product]
  apply Finset.card_bij' (fun t _ => (t ∩ u, t ∩ v)) (fun p _ => p.1 ∪ p.2)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at ht
    have hdis : Disjoint (t ∩ u) (t ∩ v) :=
      hd.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard := Finset.card_union_of_disjoint hdis
    rw [part t ht.1.1] at hcard
    simp only [Finset.mem_product, Finset.mem_powersetCard]
    exact ⟨⟨Finset.inter_subset_right, ht.2⟩,
      ⟨Finset.inter_subset_right, by omega⟩⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
    have hdis := hd.mono hp.1.1 hp.2.1
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.union_subset_union hp.1.1 hp.2.1, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis, hp.1.2, hp.2.2]
      omega
    · rw [(separate _ _ hp.1.1 hp.2.1).1, hp.1.2]
  · intro t ht
    exact part t (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
    exact Prod.ext (separate _ _ hp.1.1 hp.2.1).1 (separate _ _ hp.1.1 hp.2.1).2

theorem qf_shell_kernel {ι : Type*} (u v : Finset ι) (hd : Disjoint u v) (k : ℕ) :
    (∑ t ∈ (u ∪ v).powersetCard k, (-1 : ℤ) ^ (t ∩ u).card) =
      q13K (u.card + v.card) k u.card := by
  calc
    _ = ∑ t ∈ (u ∪ v).powersetCard k, ∑ j ∈ Finset.range (k + 1),
          if (t ∩ u).card = j then (-1 : ℤ)^j else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      have h₁ : (t ∩ u).card ≤ t.card := Finset.card_le_card Finset.inter_subset_left
      have h₂ := (Finset.mem_powersetCard.mp ht).2
      have h₃ : (t ∩ u).card ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      simp [h₃]
    _ = ∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ)^j * (u.card.choose j : ℤ) * (v.card.choose (k - j) : ℤ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [← Finset.sum_filter, Finset.sum_const, qf_shell_fiber u v hd k j (by omega)]
      push_cast
      simp <;> ring
    _ = _ := by
      have hr (m : ℕ) : (List.range m).toFinset = Finset.range m := by ext; simp
      unfold q13K
      rw [← List.sum_toFinset _ List.nodup_range, hr]
      simp

def qfZValue {ι : Type*} [Fintype ι] (w : Finset ι → ℤ) (p : Finset ι) : ℤ :=
  ∑ s, w s * (-1)^(p ∩ s).card

theorem qf_restricted_shell {ι : Type*} [Fintype ι] (w : Finset ι → ℤ)
    (p d : Finset ι) (hd : Disjoint p d) (k : ℕ) :
    (∑ x ∈ d.powersetCard k, qfZValue w (p ∪ x)) =
      ∑ s, w s * (-1)^(p ∩ s).card * q13K d.card k (d ∩ s).card := by
  have he (s : Finset ι) :
      (∑ x ∈ d.powersetCard k, (-1 : ℤ)^((p ∪ x) ∩ s).card) =
        (-1 : ℤ)^(p ∩ s).card * q13K d.card k (d ∩ s).card := by
    have hu : Disjoint (d ∩ s) (d \ s) := by
      intro z hz hv i hi
      exact False.elim ((Finset.mem_sdiff.mp (hv hi)).2 (Finset.mem_inter.mp (hz hi)).2)
    have hpart : (d ∩ s) ∪ (d \ s) = d := by
      ext i
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hc := Finset.card_union_of_disjoint hu
    rw [hpart] at hc
    have H := qf_shell_kernel (d ∩ s) (d \ s) hu k
    rw [hpart, ← hc] at H
    calc
      _ = ∑ x ∈ d.powersetCard k,
            (-1 : ℤ)^(p ∩ s).card * (-1)^(x ∩ (d ∩ s)).card := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxd := (Finset.mem_powersetCard.mp hx).1
        have hxs : x ∩ (d ∩ s) = x ∩ s := by
          ext i
          have h : i ∈ x → i ∈ d := fun hi => hxd hi
          simp only [Finset.mem_inter]
          tauto
        have hdist : (p ∪ x) ∩ s = (p ∩ s) ∪ (x ∩ s) := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_union]
          tauto
        have hdis : Disjoint (p ∩ s) (x ∩ s) :=
          hd.mono Finset.inter_subset_left (Finset.inter_subset_left.trans hxd)
        rw [hdist, Finset.card_union_of_disjoint hdis, hxs, pow_add]
      _ = _ := by rw [← Finset.mul_sum, H]
  unfold qfZValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.mul_sum, he, mul_assoc]

theorem qf_sign_band {α : Type*} (t : Finset α) (F : α → ℤ)
    (h : ∀ x ∈ t, F x = -16 ∨ F x = 16) :
    ∃ r : ℤ, 0 ≤ r ∧ r ≤ t.card ∧ ∑ x ∈ t, F x = 16 * (t.card : ℤ) - 32*r := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x t hx ih =>
    obtain ⟨r, hr, ht, he⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    have hh := h x (Finset.mem_insert_self x t)
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, he]
    push_cast
    rcases hh with hh | hh
    · exact ⟨r+1, by omega, by omega, by omega⟩
    · exact ⟨r, hr, by omega, by omega⟩

theorem qf_restricted_band {ι : Type*} [Fintype ι] (w : Finset ι → ℤ)
    (hw : ∀ y, qfZValue w y = -16 ∨ qfZValue w y = 16)
    (p d : Finset ι) (hd : Disjoint p d) (k : ℕ) :
    q13Band d.card k
      (∑ s, w s * (-1)^(p ∩ s).card * q13K d.card k (d ∩ s).card) = true := by
  obtain ⟨r, hr, ht, he⟩ := qf_sign_band (d.powersetCard k)
    (fun x => qfZValue w (p ∪ x)) (fun x _ => hw (p ∪ x))
  rw [Finset.card_powersetCard] at ht he
  rw [qf_restricted_shell w p d hd k] at he
  unfold q13Band
  simp only [decide_eq_true_eq]
  exact ⟨by omega, by omega, by omega⟩

end
```
