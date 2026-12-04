```lean
namespace LowSpan

variable {F V : Type} [CommSemiring F]
local notation "A" => MvPolynomial V F

def Have (l : ℕ → A) (m : ℕ) : Set A := {p | ∃ i < m, l i = p}

inductive Ready (S : Set A) : A → Prop where
  | var (v : V) : Ready S (X v)
  | scalar (a : F) : Ready S (C a)
  | add {p q : A} : p ∈ S → q ∈ S → Ready S (p + q)
  | mul {p q : A} : p ∈ S → q ∈ S → Ready S (p * q)

def Good (l : ℕ → A) (m : ℕ) : Prop :=
  ∀ i < m, Ready (Have l i) (l i)

theorem ready_mono {S T : Set A} (h : S ⊆ T) {p : A}
    (hp : Ready S p) : Ready T p := by
  cases hp with
  | var v => exact .var v
  | scalar a => exact .scalar a
  | add h₁ h₂ => exact .add (h h₁) (h h₂)
  | mul h₁ h₂ => exact .mul (h h₁) (h h₂)

theorem ready_iff {l : ℕ → A} {k : ℕ} {p : A} :
    Ready (Have l k) p ↔
      (∃ v : V, p = X v) ∨ (∃ a : F, p = C a) ∨
      (∃ i < k, ∃ j < k, p = l i + l j) ∨
      (∃ i < k, ∃ j < k, p = l i * l j) := by
  constructor
  · intro h
    cases h with
    | var v => exact Or.inl ⟨v, rfl⟩
    | scalar a => exact Or.inr (Or.inl ⟨a, rfl⟩)
    | add hp hq =>
      obtain ⟨i, hi, ei⟩ := hp
      obtain ⟨j, hj, ej⟩ := hq
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, (congrArg₂ (· + ·) ei ej).symm⟩))
    | mul hp hq =>
      obtain ⟨i, hi, ei⟩ := hp
      obtain ⟨j, hj, ej⟩ := hq
      exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, (congrArg₂ (· * ·) ei ej).symm⟩))
  · rintro (⟨v, rfl⟩ | ⟨a, rfl⟩ | ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact .var v
    · exact .scalar a
    · exact .add ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    · exact .mul ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩

def extend (l : ℕ → A) (m : ℕ) (p : A) (i : ℕ) : A :=
  if i < m then l i else p

theorem have_extend (l : ℕ → A) (m : ℕ) (p : A) {i : ℕ} (hi : i ≤ m) :
    Have l i ⊆ Have (extend l m p) i := by
  rintro q ⟨j, hj, ej⟩
  exact ⟨j, hj, by simpa only [extend, if_pos (hj.trans_le hi)] using ej⟩

/-- Add at most `b` gates to a prefix providing `S`, retaining the prefix's
available values and making every member of `T` available simultaneously. -/
def Make (S T : Set A) (b : ℕ) : Prop :=
  ∀ (l : ℕ → A) (m : ℕ), Good l m → S ⊆ Have l m →
    ∃ (L : ℕ → A) (M : ℕ), M ≤ m + b ∧ Good L M ∧
      Have l m ⊆ Have L M ∧ T ⊆ Have L M

theorem make_known {S T : Set A} (h : T ⊆ S) : Make S T 0 := by
  intro l m hl hs
  exact ⟨l, m, by omega, hl, fun _ hx => hx, h.trans hs⟩

theorem make_mono {S S' T T' : Set A} {b b' : ℕ} (h : Make S T b)
    (hs : S ⊆ S') (ht : T' ⊆ T) (hb : b ≤ b') : Make S' T' b' := by
  intro l m hl hS
  obtain ⟨L, M, hM, hL, hold, hnew⟩ := h l m hl (hs.trans hS)
  exact ⟨L, M, by omega, hL, hold, ht.trans hnew⟩

theorem make_then {S T U : Set A} {b c : ℕ}
    (h : Make S T b) (g : Make T U c) : Make S U (b + c) := by
  intro l m hl hs
  obtain ⟨L, M, hM, hL, h₁, ht⟩ := h l m hl hs
  obtain ⟨L', M', hM', hL', h₂, hu⟩ := g L M hL ht
  exact ⟨L', M', by omega, hL', h₁.trans h₂, hu⟩

theorem make_join {S T U : Set A} {b c : ℕ}
    (h : Make S T b) (g : Make S U c) : Make S (T ∪ U) (b + c) := by
  intro l m hl hs
  obtain ⟨L, M, hM, hL, h₁, ht⟩ := h l m hl hs
  obtain ⟨L', M', hM', hL', h₂, hu⟩ := g L M hL (hs.trans h₁)
  exact ⟨L', M', by omega, hL', h₁.trans h₂, Set.union_subset (ht.trans h₂) hu⟩

theorem make_gate {S : Set A} {p : A} (hp : Ready S p) : Make S {p} 1 := by
  intro l m hl hs
  let L := extend l m p
  have hm : L m = p := by simp [L, extend]
  have hkeep : Have l m ⊆ Have L m := have_extend l m p le_rfl
  refine ⟨L, m + 1, le_rfl, ?_, ?_, ?_⟩
  · intro i hi
    by_cases him : i < m
    · have he : L i = l i := if_pos him
      rw [he]
      exact ready_mono (have_extend l m p him.le) (hl i him)
    · obtain rfl : i = m := by omega
      rw [hm]
      exact ready_mono (hs.trans hkeep) hp
  · intro q hq
    obtain ⟨j, hj, ej⟩ := hkeep hq
    exact ⟨j, by omega, ej⟩
  · rintro q hq
    have eqp : q = p := Set.mem_singleton_iff.mp hq
    exact ⟨m, by omega, hm.trans eqp.symm⟩

theorem finish {p : A} {b : ℕ} (h : Make ∅ {p} b) : Computes p b := by
  obtain ⟨l, m, hmb, hl, _, hp⟩ :=
    h (fun _ => 0) 0 (by intro i hi; omega) (Set.empty_subset _)
  obtain ⟨i, hi, ei⟩ := hp (Set.mem_singleton p)
  let L := extend l m (C 0)
  refine ⟨L, ?_, i, by omega, ?_⟩
  · intro j _
    apply ready_iff.mp
    by_cases hj : j < m
    · have he : L j = l j := if_pos hj
      rw [he]
      exact ready_mono (have_extend l m (C 0) hj.le) (hl j hj)
    · have he : L j = C 0 := if_neg hj
      rw [he]
      exact .scalar 0
  · simpa only [L, extend, if_pos hi] using ei

end LowSpan
```
