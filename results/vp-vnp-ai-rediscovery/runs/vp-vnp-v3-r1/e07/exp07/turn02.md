```lean
def fiberTwist {K : Type} [CommRing K] (b : Fin 3 → K)
    (lit : Fin 3 → Bool) (m : ℕ) : K :=
  ∑ j, if lit j then b j ^ m else 0

def fiberClause {K : Type} [CommRing K] (b : Fin 3 → K) (lit : Fin 3 → Bool) : K :=
  fiberTwist b lit 1 * fiberTwist b lit 2 * fiberTwist b lit 4

theorem fiberClause_indicator {K : Type} [Field K] [Fintype K] [CharP K 2]
    [Algebra (ZMod 2) K] (hK : Fintype.card K = 8)
    (b : Fin 3 → K) (hb : LinearIndependent (ZMod 2) b) (lit : Fin 3 → Bool) :
    fiberClause b lit = if ∃ j, lit j = true then 1 else 0 := by
  classical
  have sq (m : ℕ) : fiberTwist b lit m ^ 2 = fiberTwist b lit (m * 2) := by
    calc
      _ = (frobenius K 2) (∑ j, if lit j then b j ^ m else 0) := rfl
      _ = ∑ j, (frobenius K 2) (if lit j then b j ^ m else 0) := map_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun j _ => by
        cases h : lit j <;> simp [h, frobenius_def, pow_mul]
  have hpow : fiberClause b lit = fiberTwist b lit 1 ^ 7 := by
    unfold fiberClause
    rw [← (show fiberTwist b lit 2 ^ 2 = fiberTwist b lit 4 from sq 2),
        ← (show fiberTwist b lit 1 ^ 2 = fiberTwist b lit 2 from sq 1)]
    ring
  rw [hpow]
  by_cases h : ∃ j, lit j = true
  · rw [if_pos h]
    obtain ⟨j, hj⟩ := h
    have hn : fiberTwist b lit 1 ≠ 0 := by
      intro hzero
      have hs : ∑ i, (if lit i then (1 : ZMod 2) else 0) • b i = 0 := by
        simpa [fiberTwist, ite_smul] using hzero
      have hc := (Fintype.linearIndependent_iff.mp hb
        (fun i => if lit i then (1 : ZMod 2) else 0) hs) j
      simp [hj] at hc
    simpa [hK] using FiniteField.pow_card_sub_one_eq_one _ hn
  · have hf (j : Fin 3) : lit j = false := by
      cases hj : lit j with
      | false => rfl
      | true => exact (h ⟨j, hj⟩).elim
    simp [h, fiberTwist, hf]

theorem fiberClause_tagged {K A I D : Type} [Field K] [Fintype K] [CharP K 2]
    [Algebra (ZMod 2) K] [CommRing A] [Algebra K A] [Fintype I] [Fintype D]
    (hK : Fintype.card K = 8) (b : Fin 3 → K) (hb : LinearIndependent (ZMod 2) b)
    (lit : D → Fin 3 → Bool) (e : I → Bool) (z : I → A) :
    (∏ c, algebraMap K A (fiberClause b (lit c))) *
        (∏ i, (1 + (z i - 1) * (if e i then 1 else 0))) =
      if ∀ c, ∃ j, lit c j = true then ∏ i, (if e i then z i else 1) else 0 := by
  classical
  have ht (i : I) : 1 + (z i - 1) * (if e i then 1 else 0) =
      (if e i then z i else 1) := by cases h : e i <;> simp [h]
  have hc (c : D) : algebraMap K A (fiberClause b (lit c)) =
      (if ∃ j, lit c j = true then 1 else 0) := by
    rw [fiberClause_indicator hK b hb]
    split <;> simp
  by_cases hall : ∀ c, ∃ j, lit c j = true
  · rw [if_pos hall]
    simp [hc, ht, hall]
  · obtain ⟨c, hbad⟩ := Classical.not_forall.mp hall
    have hz : (∏ d, algebraMap K A (fiberClause b (lit d))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc, hbad])
    rw [hz, zero_mul, if_neg hall]
```
