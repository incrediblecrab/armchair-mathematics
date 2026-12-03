import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
abbrev S2Star := ℕ × ℕ × ℕ × ℕ

def s2Edge (v w : ℕ) : Bool :=
  [1, 2, 4, 8, 16, 32].contains (v ^^^ w)

def s2Star (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  decide (v < 64) && s2Edge v a && s2Edge v b && s2Edge v c &&
    (a != b) && (a != c) && (b != c)

def s2Agree (f : ℕ → Bool) (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  (f v == f a) || (f v == f b) || (f v == f c)

private def s2Core : List S2Star := [
  (3,2,1,7), (3,2,1,11), (3,2,1,19), (3,2,1,35),
  (6,7,14,38), (6,4,2,22), (10,11,14,42), (10,8,2,26),
  (12,13,8,4), (12,14,8,4), (12,8,4,28), (12,8,4,44),
  (14,10,6,30), (14,10,6,46), (16,18,20,48), (17,16,21,1),
  (17,19,25,49), (18,19,22,50), (18,19,26,50), (18,16,22,2),
  (20,21,28,52), (20,22,16,4), (20,22,28,52), (21,23,29,53),
  (23,19,31,7), (24,26,16,8), (25,27,29,57), (27,31,19,11),
  (28,29,24,20), (30,31,26,22), (36,37,44,52), (36,38,32,4),
  (37,39,33,45), (39,35,47,7), (45,44,47,13), (46,47,42,38),
  (48,49,32,16), (48,50,32,16), (48,52,32,16), (49,53,57,33)
]

theorem s2_noThreePairs (f : ℕ → Bool)
    (hs : ∀ p : S2Star, s2Star p = true → s2Agree f p = true)
    (hp : f 3 = true ∧ f 12 = true ∧ f 48 = true ∧
          f 1 = false ∧ f 2 = false ∧ f 4 = false ∧
          f 8 = false ∧ f 16 = false ∧ f 32 = false) : False := by
  have valid : s2Core.all s2Star = true := by decide
  have cover : s2Core.all (s2Agree f) = true := by
    exact List.all_eq_true.mpr fun p hp' => hs p (List.all_eq_true.mp valid p hp')
  clear hs valid
  simp only [s2Core, List.all_cons, List.all_nil, s2Agree] at cover
  bv_decide

open scoped BigOperators

namespace OrBound

variable {I K : Type} [Fintype I] [Fintype K]

noncomputable def anyRow (g : (I → Bool) → Bool) (x : K × I → Bool) : Bool := by
  classical
  exact decide (∃ a : K, g (fun i => x (a,i)) = true)

def row (x : K × I → Bool) (a : K) : I → Bool := fun i => x (a,i)

theorem any_true {g : (I → Bool) → Bool} {x : K × I → Bool} :
    anyRow g x = true ↔ ∃ a : K, g (row x a) = true := by
  classical
  simp [anyRow, row]

private theorem only_row (g : (I → Bool) → Bool) (x : K × I → Bool) (a : K)
    (h : ∀ b, b ≠ a → g (row x b) = false) :
    anyRow g x = g (row x a) := by
  have eqt : anyRow g x = true ↔ g (row x a) = true := by
    rw [any_true]
    constructor
    · rintro ⟨b, hb⟩
      by_cases e : b = a
      · simpa [e] using hb
      · exact False.elim (Bool.noConfusion ((h b e).symm.trans hb))
    · exact fun ha => ⟨a, ha⟩
  cases e : anyRow g x <;> cases d : g (row x a) <;> simp_all

private theorem edge_iff (g : (I → Bool) → Bool) (x : K × I → Bool) (a : K) (i : I) :
    anyRow g (flip x {(a,i)}) ≠ anyRow g x ↔
      (∀ b, b ≠ a → g (row x b) = false) ∧
        g (flip (row x a) {i}) ≠ g (row x a) := by
  classical
  have self : row (flip x {(a,i)}) a = flip (row x a) {i} := by
    funext j
    simp [row, flip]
  have other (b : K) (hb : b ≠ a) : row (flip x {(a,i)}) b = row x b := by
    funext j
    simp [row, flip, hb]
  by_cases h : ∀ b, b ≠ a → g (row x b) = false
  · have h' : ∀ b, b ≠ a → g (row (flip x {(a,i)}) b) = false := by
      intro b hb
      rw [other b hb, h b hb]
    rw [only_row g x a h, only_row g _ a h', self]
    simp [h]
  · have ex : ∃ b, b ≠ a ∧ g (row x b) = true := by
      by_contra hn
      apply h
      intro b hb
      cases ht : g (row x b) with
      | false => rfl
      | true => exact (hn ⟨b, hb, ht⟩).elim
    obtain ⟨b, hb, ht⟩ := ex
    have on := (any_true (g := g) (x := x)).mpr ⟨b, ht⟩
    have on' := (any_true (g := g) (x := flip x {(a,i)})).mpr
      ⟨b, by rw [other b hb, ht]⟩
    simp [on, on', h]

theorem sens_formula (g : (I → Bool) → Bool) (x : K × I → Bool) :
    sensitivityAt (anyRow g) x =
      ∑ a : K, if (∀ b, b ≠ a → g (row x b) = false)
        then sensitivityAt g (row x a) else 0 := by
  classical
  simp only [sensitivityAt, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ∀ b, b ≠ a → g (row x b) = false <;> simp [edge_iff, h]

theorem sens_off (g : (I → Bool) → Bool) (x : K × I → Bool)
    (h : ∀ a, g (row x a) = false) :
    sensitivityAt (anyRow g) x = ∑ a, sensitivityAt g (row x a) := by
  rw [sens_formula]
  exact Finset.sum_congr rfl fun a _ => if_pos (fun b _ => h b)

theorem sens_on (g : (I → Bool) → Bool) (x : K × I → Bool) (a : K)
    (ha : g (row x a) = true) :
    sensitivityAt (anyRow g) x = if (∀ b, b ≠ a → g (row x b) = false)
      then sensitivityAt g (row x a) else 0 := by
  classical
  rw [sens_formula]
  apply Finset.sum_eq_single a
  · intro b _ hba
    apply if_neg
    intro h
    exact Bool.noConfusion (ha.symm.trans (h a hba.symm))
  · simp

private theorem sens_at_le {J : Type} [Fintype J] (f : (J → Bool) → Bool) (x : J → Bool) :
    sensitivityAt f x ≤ sensitivity f := by
  classical
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

theorem sens_exact (a : K) (g : (I → Bool) → Bool) (p q : ℕ)
    (h₀ : ∀ v, g v = false → sensitivityAt g v ≤ p)
    (h₁ : ∀ v, g v = true → sensitivityAt g v ≤ q)
    (z v : I → Bool) (hz : g z = false) (hv : g v = true)
    (hzp : sensitivityAt g z = p) (hvq : sensitivityAt g v = q) :
    sensitivity (anyRow (K := K) g) = max (Fintype.card K * p) q := by
  classical
  apply le_antisymm
  · unfold sensitivity
    apply Finset.sup_le
    intro x _
    by_cases h : ∃ b : K, g (row x b) = true
    · obtain ⟨b, hb⟩ := h
      rw [sens_on g x b hb]
      split_ifs
      · exact (h₁ _ hb).trans (Nat.le_max_right _ _)
      · exact Nat.zero_le _
    · have off (b : K) : g (row x b) = false := by
        cases e : g (row x b) with
        | false => rfl
        | true => exact (h ⟨b, e⟩).elim
      rw [sens_off g x off]
      calc
        _ ≤ ∑ _b : K, p := Finset.sum_le_sum fun b _ => h₀ _ (off b)
        _ ≤ _ := by simpa using Nat.le_max_left (Fintype.card K * p) q
  · apply max_le
    · let x : K × I → Bool := fun t => z t.2
      have off (b : K) : g (row x b) = false := hz
      have e : sensitivityAt (anyRow g) x = Fintype.card K * p := by
        rw [sens_off g x off]
        simp [row, x, hzp]
      exact e ▸ sens_at_le (anyRow g) x
    · let x : K × I → Bool := fun t => if t.1 = a then v t.2 else z t.2
      have self : row x a = v := by funext i; simp [x, row]
      have on : g (row x a) = true := self ▸ hv
      have alone (b : K) (hb : b ≠ a) : g (row x b) = false := by
        simpa [row, x, hb] using hz
      have e : sensitivityAt (anyRow g) x = q := by
        rw [sens_on g x a on, if_pos alone, self, hvq]
      exact e ▸ sens_at_le (anyRow g) x

end OrBound



end Problem
