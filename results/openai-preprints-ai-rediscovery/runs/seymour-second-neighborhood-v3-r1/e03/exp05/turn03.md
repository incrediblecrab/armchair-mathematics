```lean
open scoped Pointwise

namespace ThreePrime

variable {p : ℕ} [Fact p.Prime]

def arc (A : Fin 3 → Fin 3 → Finset (ZMod p)) (u v : Fin 3 × ZMod p) : Prop :=
  v.2 - u.2 ∈ A u.1 v.1

variable {A : Fin 3 → Fin 3 → Finset (ZMod p)}

private theorem missing_card (X : Finset (ZMod p)) {z : ZMod p} (hz : z ∉ X) :
    X.card < p := by
  have h := Finset.card_le_univ (insert z X)
  rw [Finset.card_insert_of_notMem hz, ZMod.card] at h
  omega

private theorem no_return (hr : IsOriented (arc A)) (i j : Fin 3) :
    (0 : ZMod p) ∉ A i j + A j i := by
  intro h
  obtain ⟨x, hx, y, hy, he⟩ := Finset.mem_add.mp h
  have h₁ : arc A (i, 0) (j, x) := by simpa [arc] using hx
  have h₂ : arc A (j, x) (i, 0) := by
    change 0 - x ∈ A j i
    have e : 0 - x = y := by rw [← he]; abel
    rwa [e]
  exact hr.asymmetric h₁ h₂

private theorem escape (X Y : Finset (ZMod p)) {s t : ZMod p}
    (hne : X.Nonempty) (hsmall : X.card < p) (hst : s + t ≠ 0) :
    (∃ x ∈ X, x + s ∉ Y) ∨ ∃ y ∈ Y, y + t ∉ X := by
  classical
  by_contra hn
  push Not at hn
  have sub : X + ({0, s + t} : Finset (ZMod p)) ⊆ X := by
    intro z hz
    obtain ⟨x, hx, b, hb, rfl⟩ := Finset.mem_add.mp hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · simpa using hx
    · rw [← add_assoc]
      exact hn.2 (x + s) (hn.1 x hx)
  have hc := Finset.card_le_card sub
  have hpair : ({0, s + t} : Finset (ZMod p)).Nonempty := ⟨0, by simp⟩
  have cd := ZMod.cauchy_davenport (Fact.out : p.Prime) hne hpair
  have ht : ({0, s + t} : Finset (ZMod p)).card = 2 := by simp [Ne.symm hst]
  rw [ht] at cd
  omega

private def layer (i : Fin 3) (X : Finset (ZMod p)) : Finset (Fin 3 × ZMod p) :=
  X.image (Prod.mk i)

@[simp] private theorem mem_layer {i q : Fin 3} {X : Finset (ZMod p)} {x : ZMod p} :
    (q, x) ∈ layer i X ↔ i = q ∧ x ∈ X := by
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
    cases he
    exact ⟨rfl, hu⟩
  · rintro ⟨rfl, hx⟩
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

@[simp] private theorem card_layer (i : Fin 3) (X : Finset (ZMod p)) :
    (layer i X).card = X.card :=
  Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

private theorem local_good (hr : IsOriented (arc A)) (hd : ∀ i, A i i = ∅)
    (hn : ∀ i j, i ≠ j → (A i j).Nonempty) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (cover : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k)
    (hbalance : (A i k).card ≤ (A j i).card) :
    (firstNeighbors (arc A) (i, 0)).card ≤ (secondNeighbors (arc A) (i, 0)).card := by
  classical
  have ef : firstNeighbors (arc A) (i, 0) = layer j (A i j) ∪ layer k (A i k) := by
    ext ⟨l, x⟩
    rcases cover l with rfl | rfl | rfl <;>
      simp [firstNeighbors, arc, hd, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk]
  have dis : Disjoint (layer j (A i j)) (layer k (A i k)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨l, x⟩ ha hb
    exact hjk ((mem_layer.mp ha).1.trans (mem_layer.mp hb).1.symm)
  rw [ef, Finset.card_union_of_disjoint dis, card_layer, card_layer]
  have hhome : layer i (A i j + A j i) ⊆ secondNeighbors (arc A) (i, 0) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨x, hx, y, hy, he⟩ := Finset.mem_add.mp hz
    have hz0 : z ≠ 0 := fun h => no_return hr i j (h ▸ hz)
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun e => hz0 (congrArg Prod.snd e), ?_, (j, x), ?_, ?_⟩
    · simp [arc, hd]
    · simpa [arc] using hx
    · simpa [arc, ← he] using hy
  have hsmall : (A i j).card < p := by
    obtain ⟨b, hb⟩ := hn j i hij.symm
    apply missing_card (A i j) (z := -b)
    intro hneg
    exact no_return hr i j (Finset.mem_add.mpr ⟨-b, hneg, b, hb, neg_add_cancel b⟩)
  have step {l m : Fin 3} {x a : ZMod p} (hm : m ≠ i)
      (hx : x ∈ A i l) (ha : a ∈ A l m) (hnew : x + a ∉ A i m) :
      (m, x + a) ∈ secondNeighbors (arc A) (i, 0) := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => hm (congrArg Prod.fst h), ?_, (l, x), ?_, ?_⟩
    · simpa [arc] using hnew
    · simpa [arc] using hx
    · simpa [arc] using ha
  have hoff : ∃ w ∈ secondNeighbors (arc A) (i, 0), w.1 ≠ i := by
    obtain ⟨s, hs⟩ := hn j k hjk
    obtain ⟨t, ht⟩ := hn k j hjk.symm
    have hst : s + t ≠ 0 := fun e =>
      no_return hr j k (Finset.mem_add.mpr ⟨s, hs, t, ht, e⟩)
    rcases escape (A i j) (A i k) (hn i j hij) hsmall hst with
      ⟨x, hx, hnew⟩ | ⟨y, hy, hnew⟩
    · exact ⟨(k, x + s), step hik.symm hx hs hnew, hik.symm⟩
    · exact ⟨(j, y + t), step hij.symm hy ht hnew, hij.symm⟩
  obtain ⟨⟨l, z⟩, hw, hli⟩ := hoff
  have hnot : (l, z) ∉ layer i (A i j + A j i) :=
    fun h => hli (mem_layer.mp h).1.symm
  have hcount := Finset.card_le_card (Finset.insert_subset hw hhome)
  rw [Finset.card_insert_of_notMem hnot, card_layer] at hcount
  have hlt := missing_card _ (no_return hr i j)
  have cd := ZMod.cauchy_davenport (Fact.out : p.Prime) (hn i j hij) (hn j i hij.symm)
  omega

theorem six_nonempty_offsets (hr : IsOriented (arc A)) (hd : ∀ i, A i i = ∅)
    (hn : ∀ i j, i ≠ j → (A i j).Nonempty) :
    ∃ v, (firstNeighbors (arc A) v).card ≤ (secondNeighbors (arc A) v).card := by
  by_cases h : (A 0 1).card ≤ (A 2 0).card
  · exact ⟨(0, 0), local_good hr hd hn (i := 0) (j := 2) (k := 1)
      (by decide) (by decide) (by decide) (by decide) h⟩
  by_cases h' : (A 1 2).card ≤ (A 0 1).card
  · exact ⟨(1, 0), local_good hr hd hn (i := 1) (j := 0) (k := 2)
      (by decide) (by decide) (by decide) (by decide) h'⟩
  · exact ⟨(2, 0), local_good hr hd hn (i := 2) (j := 1) (k := 0)
      (by decide) (by decide) (by decide) (by decide) (by omega)⟩

private theorem one_target (hr : IsOriented (arc A)) (hd : ∀ i, A i i = ∅)
    (i j : Fin 3) (hout : ∀ l, l ≠ j → A i l = ∅) :
    ∃ v, (firstNeighbors (arc A) v).card ≤ (secondNeighbors (arc A) v).card := by
  classical
  by_cases hj : ∃ k, (A j k).Nonempty
  · obtain ⟨k, s, hs⟩ := hj
    have hkj : k ≠ j := by
      rintro rfl
      simpa [hd] using hs
    have ef : firstNeighbors (arc A) (i, 0) = layer j (A i j) := by
      ext ⟨l, x⟩
      by_cases hl : l = j
      · subst l
        simp [firstNeighbors, arc]
      · simp [firstNeighbors, arc, hout l hl, Ne.symm hl]
    refine ⟨(i, 0), ?_⟩
    rw [ef, card_layer]
    apply Finset.card_le_card_of_injOn (fun x : ZMod p => (k, x + s))
    · intro x hx
      change x ∈ A i j at hx
      change (k, x + s) ∈ secondNeighbors (arc A) (i, 0)
      have h₁ : arc A (i, 0) (j, x) := by simpa [arc] using hx
      have h₂ : arc A (j, x) (k, x + s) := by simpa [arc] using hs
      simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, (j, x), h₁, h₂⟩
      · intro he
        exact hr.asymmetric h₁ (he ▸ h₂)
      · simp [arc, hout k hkj]
    · intro x _ y _ he
      exact add_right_cancel (congrArg Prod.snd he)
  · have hempty (l : Fin 3) : A j l = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (fun h => hj ⟨l, h⟩)
    refine ⟨(j, 0), ?_⟩
    have ef : firstNeighbors (arc A) (j, 0) = ∅ := by
      ext ⟨l, x⟩
      simp [firstNeighbors, arc, hempty]
    simp [ef]

theorem independent_prime_layers (hr : IsOriented (arc A)) (hd : ∀ i, A i i = ∅) :
    ∃ v, (firstNeighbors (arc A) v).card ≤ (secondNeighbors (arc A) v).card := by
  classical
  by_cases hm : ∃ i k, i ≠ k ∧ A i k = ∅
  · obtain ⟨i, k, hik, he⟩ := hm
    have third : ∀ i k : Fin 3, i ≠ k →
        ∃ j : Fin 3, ∀ l : Fin 3, l ≠ j → l = i ∨ l = k := by decide
    obtain ⟨j, hj⟩ := third i k hik
    apply one_target hr hd i j
    intro l hl
    rcases hj l hl with h | h
    · simpa only [h] using hd i
    · simpa only [h] using he
  · apply six_nonempty_offsets hr hd
    intro i k hik
    by_contra h
    exact hm ⟨i, k, hik, Finset.not_nonempty_iff_eq_empty.mp h⟩

end ThreePrime
```
