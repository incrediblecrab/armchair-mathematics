```lean
theorem e3NoBaseTable (readout : (ZMod 3 → ZMod 3) → ZMod 3) :
    ¬ (∀ d : ℕ, d ≤ 3 →
      readout (fun a => a ^ d) = if 3 ∣ d then 1 else 0) := by
  intro h
  have h1 := h 1 (by decide)
  have h3 := h 3 (by decide)
  have hc : (fun a : ZMod 3 => a ^ 3) = (fun a => a ^ 1) := by
    funext a
    fin_cases a <;> decide
  rw [hc, if_pos (dvd_refl 3)] at h3
  rw [if_neg (show ¬ 3 ∣ (1 : ℕ) by decide)] at h1
  exact zero_ne_one (h1.symm.trans h3)

open scoped Classical

private theorem e3GlueRanges {L H V : Type} (S T : Set V)
    (l : L ≃ ↥S) (r : H ≃ ↥(Tᶜ : Set V)) :
    Function.Bijective (Sum.elim (fun a => (l a).val) (fun b => (r b).val)) ↔
      S = T := by
  constructor
  · intro h
    ext x
    constructor
    · intro hs
      by_contra ht
      let a := l.symm ⟨x, hs⟩
      let b := r.symm ⟨x, ht⟩
      have he : (l a).val = (r b).val := by simp [a, b]
      have hc : (Sum.inl a : L ⊕ H) = .inr b := h.1 he
      cases hc
    · intro ht
      obtain ⟨a | b, he⟩ := h.2 x
      · change (l a).val = x at he
        exact he ▸ (l a).property
      · change (r b).val = x at he
        exact ((r b).property (he.symm ▸ ht)).elim
  · rintro rfl
    constructor
    · rintro (a | a) (b | b) he
      · exact congrArg Sum.inl (l.injective (Subtype.ext he))
      · change (l a).val = (r b).val at he
        exact ((r b).property (he ▸ (l a).property)).elim
      · change (r a).val = (l b).val at he
        exact ((r a).property (he.symm ▸ (l b).property)).elim
      · exact congrArg Sum.inr (r.injective (Subtype.ext he))
    · intro x
      by_cases hx : x ∈ S
      · exact ⟨.inl (l.symm ⟨x, hx⟩), by simp⟩
      · exact ⟨.inr (r.symm ⟨x, hx⟩), by simp⟩

abbrev e3MinorSet (V : Type) [Fintype V] (k : ℕ) :=
  ↥((Finset.univ : Finset V).powersetCard k)

private theorem e3MinorSize {V : Type} [Fintype V] {k : ℕ} (s : e3MinorSet V k) :
    s.val.card = k := (Finset.mem_powersetCard.mp s.property).2

private noncomputable def e3MinorLo {V : Type} [Fintype V] {k : ℕ} (s : e3MinorSet V k) :
    Fin k ≃ ↥(s.val : Set V) :=
  Fintype.equivOfCardEq (by simpa using (e3MinorSize s).symm)

private noncomputable def e3MinorHi {V : Type} [Fintype V] {k : ℕ} (s : e3MinorSet V k) :
    Fin (Fintype.card V - k) ≃ ↥((s.val : Set V)ᶜ : Set V) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set]
    simp [e3MinorSize s])

private theorem e3MinorGlue {V : Type} [Fintype V] {k : ℕ} (s t : e3MinorSet V k) :
    Function.Bijective (Sum.elim (fun a => (e3MinorLo s a).val)
      (fun b => (e3MinorHi t b).val)) ↔ s = t := by
  rw [e3GlueRanges (s.val : Set V) (t.val : Set V) (e3MinorLo s) (e3MinorHi t)]
  constructor
  · intro he
    exact Subtype.ext (Finset.coe_injective he)
  · rintro rfl
    rfl

private theorem e3IdentityCost {K A H : Type} [Field K] [Fintype A] [Fintype H]
    (l : Matrix A H K) (r : Matrix H A K)
    (h : ∀ a b, (∑ j, l a j * r j b) = if a = b then 1 else 0) :
    Fintype.card A ≤ Fintype.card H := by
  have he : l * r = (1 : Matrix A A K) := by
    ext i j
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h i j
  have hh : (l * r).rank ≤ Fintype.card H :=
    (Matrix.rank_mul_le_left l r).trans (Matrix.rank_le_card_width l)
  simpa only [he, Matrix.rank_one] using hh

noncomputable def e3Entry {L H V K : Type} [Field K]
    (p q : L → V) (u v : H → V) : K :=
  if Function.Bijective (Sum.elim p u) ∧ Function.Bijective (Sum.elim q v) then 1 else 0

theorem e3MatchingSplitCost {V K H : Type} [Fintype V] [Field K] [Fintype H]
    (k : ℕ)
    (U : (Fin k → V) → (Fin k → V) → H → K)
    (W : H → (Fin (Fintype.card V - k) → V) → (Fin (Fintype.card V - k) → V) → K)
    (h : ∀ p q u v, (∑ j, U p q j * W j u v) = e3Entry p q u v) :
    (Fintype.card V).choose k ^ 2 ≤ Fintype.card H := by
  let M := e3MinorSet V k
  let lo (s : M) : Fin k → V := fun a => (e3MinorLo s a).val
  let hi (s : M) : Fin (Fintype.card V - k) → V := fun b => (e3MinorHi s b).val
  let lm : Matrix (M × M) H K := Matrix.of fun s j => U (lo s.1) (lo s.2) j
  let rm : Matrix H (M × M) K := Matrix.of fun j t => W j (hi t.1) (hi t.2)
  have hh := e3IdentityCost lm rm (by
    intro s t
    change (∑ j, U (lo s.1) (lo s.2) j * W j (hi t.1) (hi t.2)) = _
    rw [h, e3Entry]
    simp only [lo, hi, e3MinorGlue, Prod.ext_iff])
  simpa [M, e3MinorSet, pow_two, Finset.card_powersetCard] using hh
```
