import Mathlib

/-!
# Conjecture 5.5 of Hlavinka (arXiv:2611.12751v1) fails for k = 3

Definition 5.2 (page 48): "A permutation w ∈ S_n [...] is called weak k-boolean if there exists a
reduced word for w [...] which only uses each elementary transposition s_1, ..., s_{n−1} [...] at
most k times."

Conjecture 5.5 (page 49): "Weak k-booleanness is a pattern avoidance condition."

Conventions. A permutation of `Fin n` is read in one-line notation `w(0) w(1) ... w(n-1)`
(0-indexed). The elementary transposition `s_{i+1}` of the paper is `sw n i`, which swaps `i` and
`i + 1`. A word is a list of letters `i` with `i + 1 < n`, and its product is
`s_{a₁} s_{a₂} ⋯ s_{aₗ}` in `Equiv.Perm (Fin n)` (composition of functions). A reduced word for `w`
is a word with product `w` whose length is least among all words with product `w`.
-/

namespace Hlavinka55

open Equiv Finset

/-- The elementary transposition `s_{i+1}` of `S_n`: it swaps `i` and `i + 1` (identity if `i + 1 ≥ n`,
which never occurs for the letters of a word). -/
def sw (n i : ℕ) : Perm (Fin n) :=
  if h : i + 1 < n then swap ⟨i, by omega⟩ ⟨i + 1, h⟩ else 1

/-- A word in the elementary transpositions of `S_n`: every letter `i` names `s_{i+1}`, `i + 1 < n`. -/
def IsWord (n : ℕ) (a : List ℕ) : Prop := ∀ i ∈ a, i + 1 < n

/-- The product `s_{a₁} s_{a₂} ⋯ s_{aₗ}` of a word. -/
def wordProd (n : ℕ) (a : List ℕ) : Perm (Fin n) := (a.map (sw n)).prod

/-- A reduced word for `w`: a word whose product is `w` and whose length is least among all such words. -/
def IsReducedWord (n : ℕ) (w : Perm (Fin n)) (a : List ℕ) : Prop :=
  IsWord n a ∧ wordProd n a = w ∧ ∀ b, IsWord n b → wordProd n b = w → a.length ≤ b.length

/-- Definition 5.2: `w` is weak `k`-boolean if some reduced word for `w` uses each elementary
transposition at most `k` times. -/
def WeakBoolean (k n : ℕ) (w : Perm (Fin n)) : Prop :=
  ∃ a, IsReducedWord n w a ∧ ∀ i, a.count i ≤ k

/-- Classical pattern containment: `σ ∈ S_n` contains `p ∈ S_m` if some `m` entries of `σ`, read left
to right (positions `f 0 < f 1 < ⋯`), are in the same relative order as `p`. -/
def Contains {n m : ℕ} (σ : Perm (Fin n)) (p : Perm (Fin m)) : Prop :=
  ∃ f : Fin m ↪o Fin n, ∀ i j, σ (f i) < σ (f j) ↔ p i < p j

/-- A property of permutations is a pattern avoidance condition if there is a set `B` of patterns
such that a permutation has the property exactly when it contains no pattern of `B`. -/
def IsPatternAvoidanceCondition (P : ∀ n, Perm (Fin n) → Prop) : Prop :=
  ∃ B : Set (Σ m, Perm (Fin m)), ∀ n (σ : Perm (Fin n)), P n σ ↔ ∀ q ∈ B, ¬ Contains σ q.2

/-- Conjecture 5.5: for every `k`, weak `k`-booleanness is a pattern avoidance condition. -/
def Conjecture55 : Prop := ∀ k : ℕ, IsPatternAvoidanceCondition (fun n w => WeakBoolean k n w)

/-! ### Pattern avoidance conditions are closed under taking patterns -/

theorem Contains.trans {n m l : ℕ} {σ : Perm (Fin n)} {p : Perm (Fin m)} {q : Perm (Fin l)}
    (h₁ : Contains σ p) (h₂ : Contains p q) : Contains σ q := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨g.trans f, fun i j => by simpa using (hf (g i) (g j)).trans (hg i j)⟩

theorem closed_of_isPatternAvoidanceCondition {P : ∀ n, Perm (Fin n) → Prop}
    (hP : IsPatternAvoidanceCondition P) {n m : ℕ} {σ : Perm (Fin n)} {p : Perm (Fin m)}
    (hσ : P n σ) (hc : Contains σ p) : P m p := by
  obtain ⟨B, hB⟩ := hP
  rw [hB] at hσ ⊢
  intro q hq hpq
  exact hσ q hq (hc.trans hpq)

/-! ### Inversions bound the length of a word -/

/-- The number of inversions of `σ`: pairs of positions `i < j` with `σ j < σ i`. -/
def inv {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1)).card

theorem swap_lt_iff {n : ℕ} (x y : Fin n) (hxy : (y : ℕ) = x + 1) (u v : Fin n)
    (huv : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) :
    swap x y u < swap x y v ↔ u < v := by
  rw [swap_apply_def, swap_apply_def]
  simp only [Fin.lt_def, Fin.ext_iff] at *
  split_ifs <;> omega

theorem inv_sw_mul_le {n : ℕ} (i : ℕ) (τ : Perm (Fin n)) : inv (sw n i * τ) ≤ inv τ + 1 := by
  unfold sw
  split_ifs with h
  · set x : Fin n := ⟨i, by omega⟩
    set y : Fin n := ⟨i + 1, h⟩
    have hxy : (y : ℕ) = x + 1 := rfl
    -- the only pair whose order can change
    let p₀ : Fin n × Fin n :=
      if τ.symm x < τ.symm y then (τ.symm x, τ.symm y) else (τ.symm y, τ.symm x)
    have hsub : Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 < p.2 ∧ (swap x y * τ) p.2 < (swap x y * τ) p.1) ⊆
        insert p₀ (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ τ p.2 < τ p.1)) := by
      intro p hp
      replace hp := (Finset.mem_filter.mp hp).2
      simp only [Perm.mul_apply] at hp
      rw [Finset.mem_insert]
      by_cases hc : (τ p.2 = x ∧ τ p.1 = y) ∨ (τ p.2 = y ∧ τ p.1 = x)
      · left
        have hne : τ.symm x ≠ τ.symm y := by
          intro he; have := τ.symm.injective he; simp [Fin.ext_iff, x, y] at this
        rcases hc with ⟨h2, h1⟩ | ⟨h2, h1⟩
        · have e1 : p.1 = τ.symm y := by rw [← h1]; simp
          have e2 : p.2 = τ.symm x := by rw [← h2]; simp
          have hlt : ¬ τ.symm x < τ.symm y := by rw [← e1, ← e2]; exact not_lt.mpr hp.1.le
          simp only [p₀, if_neg hlt]
          exact Prod.ext e1 e2
        · have e1 : p.1 = τ.symm x := by rw [← h1]; simp
          have e2 : p.2 = τ.symm y := by rw [← h2]; simp
          have hlt : τ.symm x < τ.symm y := by rw [← e1, ← e2]; exact hp.1
          simp only [p₀, if_pos hlt]
          exact Prod.ext e1 e2
      · right
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp.1, (swap_lt_iff x y hxy (τ p.2) (τ p.1) hc).mp hp.2⟩
    unfold inv
    simp only [Perm.mul_apply] at hsub ⊢
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_insert_le _ _
  · simp only [one_mul]; omega

theorem inv_one (n : ℕ) : inv (1 : Perm (Fin n)) = 0 := by
  unfold inv
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  simp only [Perm.one_apply] at hp
  exact absurd hp.1 (not_lt.mpr hp.2.le)

theorem inv_wordProd_le (n : ℕ) (a : List ℕ) : inv (wordProd n a) ≤ a.length := by
  induction a with
  | nil => simp [wordProd, inv_one]
  | cons i a ih =>
    have : wordProd n (i :: a) = sw n i * wordProd n a := by simp [wordProd]
    rw [this, List.length_cons]
    exact (inv_sw_mul_le i _).trans (by omega)

theorem length_eq_sum_count (N : ℕ) (a : List ℕ) (ha : ∀ i ∈ a, i < N) :
    a.length = ∑ i ∈ Finset.range N, a.count i := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hx : x < N := ha x (by simp)
    rw [List.length_cons, ih (fun i hi => ha i (by simp [hi]))]
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq (Finset.range N) x (fun _ => 1)]
    simp [Finset.mem_range.mpr hx]

/-! ### The witness -/

/-- `w = 5 6 4 3 7 11 10 9 8 2 1` (written 0-indexed). -/
def w : Perm (Fin 11) where
  toFun := ![4, 5, 3, 2, 6, 10, 9, 8, 7, 1, 0]
  invFun := ![10, 9, 3, 2, 0, 1, 4, 8, 7, 6, 5]
  left_inv := by decide
  right_inv := by decide

/-- `w' = 5 6 4 3 10 9 8 7 2 1` (written 0-indexed): `w` with the entry 7 deleted, standardised. -/
def w' : Perm (Fin 10) where
  toFun := ![4, 5, 3, 2, 9, 8, 7, 6, 1, 0]
  invFun := ![9, 8, 3, 2, 0, 1, 7, 6, 5, 4]
  left_inv := by decide
  right_inv := by decide

/-- The reduced word `s₁₀ s₉ s₁₀ s₄ s₅ s₁ s₂ s₃ s₄ s₅ s₁ s₂ s₃ s₄ s₆ s₇ s₈ s₉ s₁₀ s₅ s₆ s₇ s₈ s₉ s₆ s₇ s₁ s₂ s₈ s₃`,
with each letter `s_j` written as `j - 1`. -/
def word : List ℕ :=
  [9, 8, 9, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 5, 6, 7, 8, 5, 6, 0, 1, 7, 2]

theorem word_isWord : IsWord 11 word := by unfold IsWord; decide

theorem wordProd_word : wordProd 11 word = w := by
  ext x
  revert x
  decide +kernel

theorem inv_w : inv w = 30 := by decide

theorem inv_w' : inv w' = 28 := by decide

theorem word_count (i : ℕ) : word.count i ≤ 3 := by
  by_cases hi : i < 10
  · revert i
    decide
  · rw [List.count_eq_zero_of_not_mem]
    · omega
    · intro hm
      have := word_isWord i hm
      omega

/-- `w` is weak 3-boolean. -/
theorem weakBoolean_w : WeakBoolean 3 11 w := by
  refine ⟨word, ⟨word_isWord, wordProd_word, fun b _ hb => ?_⟩, word_count⟩
  have h := inv_wordProd_le 11 b
  rw [hb, inv_w] at h
  simpa [word] using h

/-- `w'` is not weak 3-boolean: a word over `s₁, …, s₉` using each letter at most three times has
length at most 27, while every word for `w'` has length at least `inv w' = 28`. -/
theorem not_weakBoolean_w' : ¬ WeakBoolean 3 10 w' := by
  rintro ⟨a, ⟨ha, hprod, _⟩, hcount⟩
  have h1 := inv_wordProd_le 10 a
  rw [hprod, inv_w'] at h1
  have h2 := length_eq_sum_count 9 a (fun i hi => by have := ha i hi; omega)
  have h3 : ∑ i ∈ Finset.range 9, a.count i ≤ ∑ _i ∈ Finset.range 9, 3 :=
    Finset.sum_le_sum (fun i _ => hcount i)
  simp at h3
  omega

/-- `w'` is a pattern of `w`: delete the entry at position 4 (the entry 7). -/
theorem contains_w_w' : Contains w w' := by
  refine ⟨Fin.succAboveOrderEmb (4 : Fin 11), ?_⟩
  decide

/-- Weak 3-booleanness is not a pattern avoidance condition. -/
theorem not_isPatternAvoidanceCondition_three :
    ¬ IsPatternAvoidanceCondition (fun n w => WeakBoolean 3 n w) := fun h =>
  not_weakBoolean_w' (closed_of_isPatternAvoidanceCondition h weakBoolean_w contains_w_w')

/-- Conjecture 5.5 is false. -/
theorem not_conjecture55 : ¬ Conjecture55 := fun h => not_isPatternAvoidanceCondition_three (h 3)

end Hlavinka55
