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
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [tagWeight_cons, add_mul, Finset.sum_add_distrib,
        mul_assoc, mul_left_comm, mul_comm, add_comm]

-- For each nonzero row keep one witness column. Its affine value excludes
-- at most one pivot; choose a pivot outside all the exclusions at once.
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

-- Multiaffinity improves the sufficient field size from n * 2^m to 2^m.
theorem tag_common_eval {K I : Type} [Field K] [Fintype K] [Fintype I]
    (hcard : Fintype.card I < Fintype.card K) (n : ℕ)
    (c : I → (Fin n → Bool) → K) (hc : ∀ i, ∃ e, c i e ≠ 0) :
    ∃ z : Fin n → K, ∀ i, tagValue (c i) z ≠ 0 := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => ?_⟩
    obtain ⟨e, he⟩ := hc i
    simpa [tagValue, tagWeight, Fintype.sum_unique, Subsingleton.elim e default] using he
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
```
