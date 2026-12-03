```lean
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
```
