import Mathlib

/-!
# Conjecture 6.1 of Daugherty, Fahnestock, Huxtable, Larson, Al Munayes and Peacock (arXiv:2610.29291v1)

Page 12: "Conjecture 6.1. If λ and µ are wide partitions where λ_i = µ_i + 1 for some i ∈ [ℓ(λ) − 1]
and λ_j = µ_j when j ≠ i, then LT(λ) ≥ LT(µ)."

Definitions, quoted from the paper:
* page 1: "A Latin tableau of shape λ and type λ′ is a diagram of λ filled with integers such that
  row i contains exactly the entries 1 through λ_i and no entry repeats within a column."
* page 7: LT(λ) is "the number of Latin tableaux of shape λ and type λ′".
* page 3: "A partition λ = (λ_1, …, λ_k) of n ∈ ℕ is a finite sequence of weakly decreasing positive
  integers"; "The conjugate of a partition λ is defined λ′ = (λ′_1, …, λ′_ℓ) where
  λ′_i = |{j ∈ [ℓ] : λ_j ≥ i}|"; "We say that λ dominates µ, denoted λ ⪰ µ, if
  λ_1 + ⋯ + λ_i ≥ µ_1 + ⋯ + µ_i for all i ∈ [ℓ(λ)]. We say µ is a subpartition of λ, denoted
  µ ⊆ λ, if µ can be obtained by deleting rows of λ."; "Definition 2.2. A partition λ is wide if
  µ ⪰ µ′ for all µ ⊆ λ."

Conventions: a partition is a `List ℕ` (row lengths, top to bottom), indexed from 0, so the paper's
`λ_i` is `la.getD (i - 1) 0` (and 0 beyond the last row). A filling is a `List (List ℕ)`: row `i`
is the list of its entries from left to right.

We show λ = (6,6,4,3,3,1) and µ = (6,6,4,3,2,1) are wide, differ by one box in row 5 < 6 = ℓ(λ),
and LT(λ) = 64 < 88 = LT(µ).
-/

namespace LatinTableaux61

/-- A partition: a finite sequence of weakly decreasing positive integers. -/
def IsPartition (la : List ℕ) : Prop := la.Pairwise (· ≥ ·) ∧ ∀ x ∈ la, 0 < x

/-- The conjugate `λ′`, with `λ′_i = |{j ∈ [ℓ] : λ_j ≥ i}|` for `i = 1, …, λ_1`. -/
def conj (la : List ℕ) : List ℕ :=
  (List.range (la.headD 0)).map (fun i => (la.filter (fun x => decide (i + 1 ≤ x))).length)

/-- `la ⪰ mu`: `λ_1 + ⋯ + λ_i ≥ µ_1 + ⋯ + µ_i` for all `i ∈ [ℓ(λ)]` (parts beyond a partition's
length count as 0). -/
def Dominates (la mu : List ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 la.length, (mu.take i).sum ≤ (la.take i).sum

/-- Definition 2.2: `λ` is wide if `µ ⪰ µ′` for every `µ` obtained by deleting rows of `λ`. -/
def Wide (la : List ℕ) : Prop := ∀ mu : List ℕ, mu.Sublist la → Dominates mu (conj mu)

/-- Two rows have different entries in every column they share. -/
def ColumnsDistinct (r q : List ℕ) : Prop :=
  ∀ j < r.length, j < q.length → r.getD j 0 ≠ q.getD j 0

instance (r q : List ℕ) : Decidable (ColumnsDistinct r q) := by
  unfold ColumnsDistinct; infer_instance

/-- A Latin tableau of shape `λ` (and type `λ′`): row `i` contains exactly the entries
`1, …, λ_i` (so it has `λ_i` boxes), and no entry repeats within a column. -/
def IsLatinTableau (la : List ℕ) (T : List (List ℕ)) : Prop :=
  T.length = la.length ∧
  (∀ i < T.length, (T.getD i []).Perm (List.range' 1 (la.getD i 0))) ∧
  (∀ i₁ < T.length, ∀ i₂ < T.length, i₁ ≠ i₂ → ColumnsDistinct (T.getD i₁ []) (T.getD i₂ []))

instance (la : List ℕ) (T : List (List ℕ)) : Decidable (IsLatinTableau la T) := by
  unfold IsLatinTableau; infer_instance

/-- `LT(λ)`: the number of Latin tableaux of shape `λ`. -/
noncomputable def LT (la : List ℕ) : ℕ := Set.ncard {T : List (List ℕ) | IsLatinTableau la T}

/-- Conjecture 6.1. The paper's `i ∈ [ℓ(λ) − 1]` is the 0-indexed row `i` with `i + 1 < ℓ(λ)`. -/
def Conjecture61 : Prop :=
  ∀ la mu : List ℕ, IsPartition la → IsPartition mu → Wide la → Wide mu →
    (∃ i, i + 1 < la.length ∧ la.getD i 0 = mu.getD i 0 + 1 ∧
      ∀ j, j ≠ i → la.getD j 0 = mu.getD j 0) →
    LT mu ≤ LT la

/-! ### Deciding wideness -/

theorem wide_iff (la : List ℕ) : Wide la ↔ ∀ mu ∈ la.sublists, Dominates mu (conj mu) := by
  simp only [Wide, List.mem_sublists]

instance (la mu : List ℕ) : Decidable (Dominates la mu) := by unfold Dominates; infer_instance

/-! ### A verified search for Latin tableaux -/

/-- `r` has no column clash with any row of `P` (rows compared on their common columns). -/
def compat (r : List ℕ) (P : List (List ℕ)) : Bool :=
  P.all (fun q => (List.zipWith (fun a b => a != b) r q).all id)

/-- All candidate fillings, built from the last row up; each new top row is a permutation of
`1, …, λ_i` with no column clash against the rows below it. -/
def gen : List ℕ → List (List (List ℕ))
  | [] => [[]]
  | L :: la => (gen la).flatMap (fun P =>
      (((List.range' 1 L).permutations').filter (fun r => compat r P)).map (fun r => r :: P))

theorem compat_of (r : List ℕ) (P : List (List ℕ)) (h : ∀ q ∈ P, ColumnsDistinct r q) :
    compat r P = true := by
  unfold compat
  rw [List.all_eq_true]
  intro q hq
  rw [List.all_eq_true]
  intro b hb
  rw [List.mem_iff_getElem] at hb
  obtain ⟨j, hj, rfl⟩ := hb
  simp only [List.length_zipWith] at hj
  rw [List.getElem_zipWith]
  have h1 : j < r.length := by omega
  have h2 : j < q.length := by omega
  have := h q hq j h1 h2
  simp only [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  simpa using this

theorem isLatinTableau_tail {L : ℕ} {la : List ℕ} {r : List ℕ} {T : List (List ℕ)}
    (h : IsLatinTableau (L :: la) (r :: T)) : IsLatinTableau la T := by
  obtain ⟨hlen, hrow, hcol⟩ := h
  refine ⟨by simpa using hlen, fun i hi => ?_, fun i₁ h₁ i₂ h₂ hne => ?_⟩
  · have := hrow (i + 1) (by simp; omega)
    simpa using this
  · have := hcol (i₁ + 1) (by simp; omega) (i₂ + 1) (by simp; omega) (by omega)
    rw [List.getD_cons_succ, List.getD_cons_succ] at this
    exact this

/-- Completeness of the search: every Latin tableau of shape `la` is generated. -/
theorem mem_gen : ∀ (la : List ℕ) (T : List (List ℕ)), IsLatinTableau la T → T ∈ gen la
  | [], T, h => by
    have : T = [] := List.eq_nil_of_length_eq_zero (by simpa using h.1)
    simp [gen, this]
  | L :: la, T, h => by
    match T, h with
    | [], h => exact absurd h.1 (by simp)
    | r :: T, h =>
      have ih := mem_gen la T (isLatinTableau_tail h)
      obtain ⟨_, hrow, hcol⟩ := h
      have hr : r.Perm (List.range' 1 L) := by simpa using hrow 0 (by simp)
      have hc : compat r T = true := by
        apply compat_of
        intro q hq
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
        have := hcol 0 (by simp) (k + 1) (by simp; omega) (by omega)
        rw [List.getD_cons_zero, List.getD_cons_succ, List.getD_eq_getElem _ _ hk] at this
        exact this
      simp only [gen, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_permutations']
      exact ⟨T, ih, r, ⟨hr, hc⟩, rfl⟩

/-- The Latin tableaux of shape `la`, as a finset, read off from the search. -/
def tableaux (la : List ℕ) : Finset (List (List ℕ)) :=
  ((gen la).filter (fun T => decide (IsLatinTableau la T))).toFinset

theorem LT_eq_card (la : List ℕ) : LT la = (tableaux la).card := by
  unfold LT tableaux
  rw [← Set.ncard_coe_finset]
  congr 1
  ext T
  simp only [Set.mem_ofPred_eq, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq, Finset.mem_coe]
  exact ⟨fun h => ⟨mem_gen la T h, h⟩, fun h => h.2⟩

/-! ### The counterexample -/

/-- λ = (6,6,4,3,3,1). -/
def lam : List ℕ := [6, 6, 4, 3, 3, 1]
/-- µ = (6,6,4,3,2,1). -/
def mu : List ℕ := [6, 6, 4, 3, 2, 1]

theorem card_lam : (tableaux lam).card = 64 := by decide +kernel
theorem card_mu : (tableaux mu).card = 88 := by decide +kernel

theorem LT_lam : LT lam = 64 := by rw [LT_eq_card, card_lam]
theorem LT_mu : LT mu = 88 := by rw [LT_eq_card, card_mu]

theorem isPartition_lam : IsPartition lam := by unfold IsPartition lam; decide
theorem isPartition_mu : IsPartition mu := by unfold IsPartition mu; decide
theorem wide_lam : Wide lam := by rw [wide_iff]; decide +kernel
theorem wide_mu : Wide mu := by rw [wide_iff]; decide +kernel

theorem differ_by_one_box : ∃ i, i + 1 < lam.length ∧ lam.getD i 0 = mu.getD i 0 + 1 ∧
    ∀ j, j ≠ i → lam.getD j 0 = mu.getD j 0 := by
  refine ⟨4, by decide, by decide, fun j hj => ?_⟩
  by_cases h : j < 6
  · interval_cases j <;> first | rfl | omega
  · simp only [lam, mu]
    rw [List.getD_eq_default, List.getD_eq_default] <;> simp <;> omega

/-- Conjecture 6.1 is false: LT(6,6,4,3,3,1) = 64 < 88 = LT(6,6,4,3,2,1). -/
theorem not_conjecture61 : ¬ Conjecture61 := by
  intro h
  have := h lam mu isPartition_lam isPartition_mu wide_lam wide_mu differ_by_one_box
  rw [LT_lam, LT_mu] at this
  omega

end LatinTableaux61
