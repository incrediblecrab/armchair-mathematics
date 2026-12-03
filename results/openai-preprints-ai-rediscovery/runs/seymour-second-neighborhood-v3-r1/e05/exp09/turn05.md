```lean
namespace CollisionCover

variable {I G : Type} [AddCommGroup G]

def gap (A T : I → I → Finset G) (i j : I) : ℤ :=
  2 * ((A i j).card : ℤ) - (T i j).card

theorem path_card {A T : I → I → Finset G}
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j)
    {i k j : I} (h : (A k j).Nonempty) : (A i k).card ≤ (T i j).card := by
  classical
  obtain ⟨b, hb⟩ := h
  let e : G ↪ G := ⟨fun a => a + b, fun _ _ he => add_right_cancel he⟩
  have hs : (A i k).map e ⊆ T i j := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    exact step ha hb
  simpa using Finset.card_le_card hs

theorem unique_positive {A T : I → I → Finset G}
    (direct : ∀ {i j}, A i j ⊆ T i j)
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j)
    (full : ∀ {i j}, i ≠ j → (A i j).Nonempty)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    {i j k : I}
    (wide : ∀ {s t}, 1 < (A i s).card → 1 < (A i t).card → s = t)
    (hj : 0 < gap A T i j) (hk : 0 < gap A T i k) : j = k := by
  classical
  by_contra hne
  have h₁ := path_card (i := i) step (full hne)
  have h₂ := path_card (i := i) step (full (Ne.symm hne))
  unfold gap at hj hk
  have hn : (A i j).card ≤ 1 ∨ (A i k).card ≤ 1 := by
    by_contra! h
    exact hne (wide h.1 h.2)
  have htj : (T i j).card ≤ 1 := by rcases hn with h | h <;> omega
  have htk : (T i k).card ≤ 1 := by rcases hn with h | h <;> omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (A i j).card by omega)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (A i k).card by omega)
  obtain ⟨c, hc⟩ := full hne
  obtain ⟨d, hd⟩ := full (Ne.symm hne)
  have same {s : Finset G} (hs : s.card ≤ 1) {u v : G}
      (hu : u ∈ s) (hv : v ∈ s) : u = v := by
    first | exact Finset.card_le_one.mp hs u hu v hv | exact Finset.card_le_one.mp hs hu hv
  have e₁ : a + c = b := same htk (step ha hc) (direct hb)
  have e₂ : b + d = a := same htj (step hb hd) (direct ha)
  apply ori hc hd
  calc
    c + d = -a + ((a + c) + d) := by abel
    _ = 0 := by rw [e₁, e₂]; simp

theorem max_layer [Fintype I] {A T : I → I → Finset G}
    (diag : ∀ i, A i i = ∅)
    (direct : ∀ {i j}, A i j ⊆ T i j)
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j)
    (full : ∀ {i j}, i ≠ j → (A i j).Nonempty)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    {i : I} (wide : ∀ {s t}, 1 < (A i s).card → 1 < (A i t).card → s = t)
    (x : I → ℤ) (hx : ∀ j, 0 ≤ x j) (hm : ∀ j, x j ≤ x i) :
    (∑ k, gap A T i k * x k) ≤ 0 := by
  classical
  have hii : gap A T i i = -((T i i).card : ℤ) := by simp [gap, diag]
  by_cases he : ∃ j, 0 < gap A T i j
  · obtain ⟨j, hj⟩ := he
    have hji : j ≠ i := by rintro rfl; rw [hii] at hj; omega
    have hc := path_card (i := i) step (full hji)
    have hd := Finset.card_le_card (direct (i := i) (j := j))
    have hg : gap A T i i + gap A T i j ≤ 0 := by
      rw [hii]; unfold gap; omega
    calc
      _ ≤ ∑ k : I, ((if k = i then gap A T i i * x i else 0) +
            (if k = j then gap A T i j * x j else 0)) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hi : k = i
        · subst k; simp [Ne.symm hji]
        by_cases h : k = j
        · subst k; simp [hji]
        have hn : gap A T i k ≤ 0 := by
          by_contra! hp
          exact h (unique_positive direct step full ori wide hp hj)
        simpa [hi, h] using mul_nonpos_of_nonpos_of_nonneg hn (hx k)
      _ = gap A T i i * x i + gap A T i j * x j := by simp [Finset.sum_add_distrib]
      _ ≤ gap A T i i * x i + gap A T i j * x i :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hm j) hj.le) _
      _ ≤ 0 := by rw [← add_mul]; exact mul_nonpos_of_nonpos_of_nonneg hg (hx i)
  · push_neg at he
    exact Finset.sum_nonpos (fun k _ => mul_nonpos_of_nonpos_of_nonneg (he k) (hx k))

end CollisionCover
```
