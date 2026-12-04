```lean
noncomputable def tagWeight {K : Type} [CommSemiring K] {n : ℕ}
    (z : Fin n → K) (e : Fin n → Bool) : K :=
  ∏ i, if e i then z i else 1

noncomputable def tagValue {K : Type} [CommSemiring K] {n : ℕ}
    (c : (Fin n → Bool) → K) (z : Fin n → K) : K :=
  ∑ e, c e * tagWeight z e

def tagConsBits (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun e := (e 0, fun j => e j.succ)
  left_inv := by rintro ⟨b, t⟩; rfl
  right_inv := by
    intro e
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

theorem tagWeight_cons {K : Type} [CommSemiring K] {n : ℕ}
    (x : K) (z : Fin n → K) (b : Bool) (e : Fin n → Bool) :
    tagWeight (Fin.cons x z) (Fin.cons b e) =
      (if b then x else 1) * tagWeight z e := by
  simp [tagWeight, Fin.prod_univ_succ]

theorem tagValue_cons {K : Type} [CommSemiring K] {n : ℕ}
    (c : (Fin (n + 1) → Bool) → K) (x : K) (z : Fin n → K) :
    tagValue c (Fin.cons x z) =
      tagValue (fun e => c (Fin.cons false e) + x * c (Fin.cons true e)) z := by
  classical
  unfold tagValue
  calc
    _ = ∑ p : Bool × (Fin n → Bool),
        c (Fin.cons p.1 p.2) * tagWeight (Fin.cons x z) (Fin.cons p.1 p.2) :=
      ((tagConsBits n).sum_comp
        (fun e => c e * tagWeight (Fin.cons x z) e)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      simp only [tagWeight_cons, Bool.false_eq_true, if_false, if_true, one_mul]
      ring

theorem tag_common_pivot {K I T : Type} [Field K] [Fintype K] [Fintype I]
    (a b : I → T → K) (hcard : Fintype.card I < Fintype.card K)
    (h : ∀ i, ∃ t, a i t ≠ 0 ∨ b i t ≠ 0) :
    ∃ x : K, ∀ i, ∃ t, a i t + x * b i t ≠ 0 := by
  classical
  choose t ht using h
  let bad (i : I) := -(a i (t i)) / b i (t i)
  have hns : ¬ Function.Surjective bad := fun hs =>
    (Nat.not_le_of_lt hcard) (Fintype.card_le_of_surjective bad hs)
  obtain ⟨x, hx⟩ := Classical.not_forall.mp
    (show ¬ ∀ x, ∃ i, bad i = x from hns)
  refine ⟨x, fun i => ⟨t i, ?_⟩⟩
  intro he
  by_cases hb : b i (t i) = 0
  · have ha : a i (t i) = 0 := by simpa [hb] using he
    exact (ht i).elim (fun hh => hh ha) (fun hh => hh hb)
  · apply hx
    refine ⟨i, (div_eq_iff hb).2 ?_⟩
    linear_combination -he

theorem tag_common_eval {K I : Type} [Field K] [Fintype K] [Fintype I]
    (hcard : Fintype.card I < Fintype.card K) (n : ℕ)
    (c : I → (Fin n → Bool) → K) (hc : ∀ i, ∃ e, c i e ≠ 0) :
    ∃ z : Fin n → K, ∀ i, tagValue (c i) z ≠ 0 := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => ?_⟩
    obtain ⟨e, he⟩ := hc i
    have hall (t : Fin 0 → Bool) : c i t ≠ 0 := (Subsingleton.elim e t) ▸ he
    simp [tagValue, tagWeight, Fintype.sum_unique]
    exact hall _
  | succ n ih =>
    let a (i : I) (e : Fin n → Bool) := c i (Fin.cons false e)
    let b (i : I) (e : Fin n → Bool) := c i (Fin.cons true e)
    have hh : ∀ i, ∃ t, a i t ≠ 0 ∨ b i t ≠ 0 := by
      intro i
      obtain ⟨e, he⟩ := hc i
      obtain ⟨⟨v, t⟩, rfl⟩ := (tagConsBits n).surjective e
      refine ⟨t, ?_⟩
      cases v with
      | false => exact Or.inl he
      | true => exact Or.inr he
    obtain ⟨x, hx⟩ := tag_common_pivot a b hcard hh
    obtain ⟨z, hz⟩ := ih (fun i e => a i e + x * b i e) hx
    refine ⟨Fin.cons x z, fun i => ?_⟩
    rw [tagValue_cons]
    exact hz i

theorem tag_detect_all {K I : Type} [Field K] [Fintype K] [Fintype I]
    (hcard : Fintype.card I < Fintype.card K) (n : ℕ)
    (accept : I → (Fin n → Bool) → Bool) :
    ∃ z : Fin n → K, ∀ i,
      tagValue (fun e => if accept i e then (1 : K) else 0) z ≠ 0 ↔
        ∃ e, accept i e = true := by
  classical
  let J := {i : I // ∃ e, accept i e = true}
  have hj : Fintype.card J ≤ Fintype.card I :=
    Fintype.card_le_of_injective (fun i : J => i.val) Subtype.val_injective
  let c (i : I) (e : Fin n → Bool) : K := if accept i e then 1 else 0
  have hc (i : J) : ∃ e, c i.val e ≠ 0 := by
    obtain ⟨e, he⟩ := i.property
    exact ⟨e, by simp [c, he]⟩
  obtain ⟨z, hz⟩ := tag_common_eval (lt_of_le_of_lt hj hcard) n (fun i : J => c i.val) hc
  refine ⟨z, fun i => ?_⟩
  by_cases h : ∃ e, accept i e = true
  · exact ⟨fun _ => h, fun _ => hz ⟨i, h⟩⟩
  · have h0 (e : Fin n → Bool) : accept i e = false := by
      cases he : accept i e with
      | false => rfl
      | true => exact (h ⟨e, he⟩).elim
    simp [tagValue, h0, h]

def selectedAccept {n m : ℕ} (clause : Fin m → (Fin n → Bool) → Bool)
    (s : Fin m → Bool) (e : Fin n → Bool) : Bool :=
  decide (∀ j, s j = true → clause j e = true)

theorem one_tag_for_all_selectors {K : Type} [Field K] [Fintype K] {n m : ℕ}
    (clause : Fin m → (Fin n → Bool) → Bool) (hcard : 2 ^ m < Fintype.card K) :
    ∃ z : Fin n → K, ∀ s : Fin m → Bool,
      tagValue (fun e => if selectedAccept clause s e then (1 : K) else 0) z ≠ 0 ↔
        ∃ e, ∀ j, s j = true → clause j e = true := by
  have h : Fintype.card (Fin m → Bool) < Fintype.card K := by simpa using hcard
  simpa only [selectedAccept, decide_eq_true_eq] using
    (tag_detect_all h n (selectedAccept clause))
```
