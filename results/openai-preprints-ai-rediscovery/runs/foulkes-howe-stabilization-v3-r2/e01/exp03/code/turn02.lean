import Mathlib

universe u

namespace Problem

noncomputable def symMonomialRaw (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymmetricAlgebra ℂ V :=
  ∏ i : Fin n, SymmetricAlgebra.ι ℂ V (v i)

noncomputable def symPowSubmodule (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (SymmetricAlgebra ℂ V) :=
  Submodule.span ℂ (Set.range (symMonomialRaw n V))

abbrev SymPow (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :=
  ↥(symPowSubmodule n V)

noncomputable def symMonomial (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymPow n V :=
  ⟨symMonomialRaw n V v, Submodule.subset_span (Set.mem_range_self v)⟩

noncomputable def canonicalFormula (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin b → Fin a → V) : SymPow a (SymPow b V) := by
  classical
  exact
    ((a.factorial : ℂ) ^ b)⁻¹ •
      ∑ σ : Fin b → Equiv.Perm (Fin a),
        symMonomial a (SymPow b V)
          (fun i => symMonomial b V (fun j => v j ((σ j) i)))

def IsCanonicalMap (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) : Prop :=
  ∀ v : Fin b → Fin a → V,
    μ (symMonomial b (SymPow a V) (fun j => symMonomial a V (v j))) =
      canonicalFormula a b V v

def P : Prop :=
  ∃ k : ℕ, ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a b : ℕ),
    2 ≤ a → a ^ k + k ≤ b →
      ∃ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
        IsCanonicalMap a b V μ ∧ Function.Surjective μ ∧
          ∀ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
            IsCanonicalMap a b V ν → ν = μ


noncomputable def distinctCol {L R : Type*} (s : Finset L) (c : L → R) : ℂ := by
  classical
  exact if Set.InjOn c (↑s : Set L) then 1 else 0

inductive ColumnExpr {L : Type*} (R : Type*) [DecidableEq L] :
    Finset L → ((L → R) → ℂ) → Prop
  | one : ColumnExpr R ∅ 1
  | col (s : Finset L) : ColumnExpr R s (distinctCol s)
  | zero (s : Finset L) : ColumnExpr R s 0
  | add {s f g} : ColumnExpr R s f → ColumnExpr R s g → ColumnExpr R s (f + g)
  | smul {s f} (z : ℂ) : ColumnExpr R s f → ColumnExpr R s (z • f)
  | mul {s t f g} : Disjoint s t → ColumnExpr R s f → ColumnExpr R t g →
      ColumnExpr R (s ∪ t) (f * g)

noncomputable def matchCount {L R : Type*} (k : L) (s : Finset L) (c : L → R) : ℂ := by
  classical
  exact ∑ j ∈ s, if c j = c k then 1 else 0

theorem distinctCol_match {L R : Type*} [DecidableEq L] (k : L) (s : Finset L)
    (hk : k ∉ s) (c : L → R) :
    distinctCol s c * matchCount k s c = distinctCol s c - distinctCol (insert k s) c := by
  classical
  by_cases hs : Set.InjOn c (↑s : Set L)
  · by_cases hm : ∃ j ∈ s, c j = c k
    · obtain ⟨j,hj,he⟩ := hm
      have hb : ¬ Set.InjOn c (↑(insert k s) : Set L) := by
        intro h
        have hjk : j = k := h (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self k s) he
        exact hk (hjk ▸ hj)
      have hv : matchCount k s c = 1 := by
        unfold matchCount
        rw [Finset.sum_eq_single j]
        · simp [he]
        · intro l hl hlj
          exact if_neg (fun hl' => hlj (hs hl hj (hl'.trans he.symm)))
        · simp [hj]
      simp [distinctCol, hs, hb, hv]
    · have hnot (j) (hj : j ∈ s) : c j ≠ c k := fun h => hm ⟨j,hj,h⟩
      have hi : Set.InjOn c (↑(insert k s) : Set L) := by
        intro p hp q hq h
        rcases Finset.mem_insert.mp hp with rfl | hp
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · rfl
          · exact (hnot q hq h.symm).elim
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · exact (hnot p hp h).elim
          · exact hs hp hq h
      have hv : matchCount k s c = 0 := Finset.sum_eq_zero (fun j hj => if_neg (hnot j hj))
      simp [distinctCol, hs, hi, hv]
  · have hb : ¬ Set.InjOn c (↑(insert k s) : Set L) :=
      fun hi => hs (hi.mono (by intro j hj; exact Finset.mem_insert_of_mem hj))
    simp [distinctCol, hs, hb]

theorem distinctCol_single {L R : Type*} (k : L) :
    distinctCol (R := R) {k} = 1 := by
  classical
  funext c
  simp [distinctCol]

theorem ColumnExpr.attach {L R : Type*} [DecidableEq L] {s : Finset L} {f : (L → R) → ℂ}
    (h : ColumnExpr R s f) (k : L) (hk : k ∉ s) :
    ColumnExpr R (insert k s) (f * matchCount k s) := by
  classical
  induction h with
  | one =>
    have he : matchCount (R := R) k ∅ = 0 := by funext c; simp [matchCount]
    rw [he, mul_zero]
    exact .zero _
  | col t =>
    have h₁ : ColumnExpr R (insert k t) (distinctCol t) := by
      simpa [distinctCol_single] using
        (ColumnExpr.mul (R := R) (s := {k}) (t := t) (by simpa using hk)
          (ColumnExpr.col {k}) (ColumnExpr.col t))
    have he : distinctCol (R := R) t * matchCount k t =
        distinctCol t + (-1 : ℂ) • distinctCol (insert k t) := by
      funext c
      simpa [sub_eq_add_neg] using distinctCol_match k t hk c
    rw [he]
    exact .add h₁ (.smul _ (.col _))
  | zero t => rw [zero_mul]; exact .zero _
  | add hf hg ihf ihg =>
    rw [add_mul]
    exact .add (ihf hk) (ihg hk)
  | smul z hf ih =>
    rw [smul_mul_assoc]
    exact .smul z (ih hk)
  | @mul s t f g hd hf hg ihf ihg =>
    have hks : k ∉ s := fun h => hk (Finset.mem_union_left _ h)
    have hkt : k ∉ t := fun h => hk (Finset.mem_union_right _ h)
    have h₁ : ColumnExpr R (insert k (s ∪ t)) ((f * matchCount k s) * g) := by
      simpa only [Finset.insert_union] using
        (ColumnExpr.mul (show Disjoint (insert k s) t by simp [hkt, hd]) (ihf hks) hg)
    have h₂ : ColumnExpr R (insert k (s ∪ t)) (f * (g * matchCount k t)) := by
      simpa only [Finset.union_insert] using
        (ColumnExpr.mul (show Disjoint s (insert k t) by simp [hks, hd]) hf (ihg hkt))
    have he : (f * g) * matchCount k (s ∪ t) =
        (f * matchCount k s) * g + f * (g * matchCount k t) := by
      funext c
      simp only [Pi.mul_apply, Pi.add_apply, matchCount, Finset.sum_union hd]
      ring
    rw [he]
    exact .add h₁ h₂

#check Finset.union_insert
#check Finset.sum_ite_irrel
#check Finset.sum_const
#check Finset.disjoint_insert_left



end Problem
