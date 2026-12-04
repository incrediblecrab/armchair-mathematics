```lean
namespace FreshAttachment

open Problem
attribute [local instance] Classical.propDecidable

noncomputable def gap {V : Type} [Fintype V] (r : V → V → Prop)
    (x : V → ℤ) (i : V) : ℤ :=
  ∑ j, signedNeighbor r i j * x j

def withinTwo {V : Type} (r : V → V → Prop) (i j : V) : Prop :=
  r i j ∨ ∃ k, r i k ∧ r k j

noncomputable def loss {V : Type} [Fintype V] (r : V → V → Prop)
    (C : V → Prop) (x : V → ℤ) (i : V) : ℤ :=
  ∑ j, if C j ∧ ¬ withinTwo r i j then x j else 0

noncomputable def profit {V : Type} [Fintype V] (r : V → V → Prop)
    (C : V → Prop) (x : V → ℤ) : ℤ :=
  ∑ j, if C j then x j else if ∃ k, C k ∧ r k j then -x j else 0

/-- The parents of the new vertex can be generated before choosing its children.
A nonpositive row needs the new first neighbor. A row of gap at most `t`
cannot afford the new second neighbor created by an arc to a forced parent. -/
inductive Forced {V : Type} [Fintype V] (r : V → V → Prop)
    (x : V → ℤ) (t : ℤ) : V → Prop
  | seed {i : V} (h : gap r x i ≤ 0) : Forced r x t i
  | pred {i j : V} (h : gap r x i ≤ t) (edge : r i j)
      (child : Forced r x t j) : Forced r x t i

def extend {V : Type} (r : V → V → Prop) (B C : V → Prop) :
    Option V → Option V → Prop
  | none, none => False
  | none, some j => C j
  | some i, none => B i
  | some i, some j => r i j

private theorem option_ex {V : Type} (p : Option V → Prop) :
    (∃ k, p k) ↔ p none ∨ ∃ j : V, p (some j) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | none => exact Or.inl hk
    | some j => exact Or.inr ⟨j, hk⟩
  · rintro (h | ⟨j, h⟩)
    · exact ⟨none, h⟩
    · exact ⟨some j, h⟩

private theorem sign_formula {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (i j : V) :
    signedNeighbor r i j = 2 * (if r i j then (1 : ℤ) else 0) -
      (if withinTwo r i j then 1 else 0) := by
  by_cases ha : r i j
  · simp [signedNeighbor, firstNeighbors, secondNeighbors, withinTwo, ha] <;> norm_num
  · by_cases hp : ∃ k, r i k ∧ r k j
    · have hn : j ≠ i := by
        rintro rfl
        obtain ⟨k, hik, hki⟩ := hp
        exact hr.asymmetric hik hki
      simp [signedNeighbor, firstNeighbors, secondNeighbors, withinTwo, ha, hp, hn]
    · simp [signedNeighbor, firstNeighbors, secondNeighbors, withinTwo, ha, hp]

private theorem refutes {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop}
    (hr : IsOriented r) (x : V → ℤ) (hx : ∀ j, 0 < x j)
    (hg : ∀ i, 0 < gap r x i) : ¬ P := by
  classical
  apply notP_of_weighted_gap hr (fun j => (x j).toNat)
  · intro j
    have := hx j
    omega
  · intro i
    have mass (s : Finset V) :
        (∑ j, (if j ∈ s then (1 : ℤ) else 0) * x j) = s.sum x := by
      have hf : Finset.univ.filter (fun j => j ∈ s) = s := by ext; simp
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hf]
    have h := hg i
    simp only [gap, signedNeighbor, sub_mul, Finset.sum_sub_distrib, mass] at h
    have e (j : V) : ((x j).toNat : ℤ) = x j := Int.toNat_of_nonneg (hx j).le
    have hh :
        (((secondNeighbors r i).sum (fun j => (x j).toNat) : ℕ) : ℤ) <
        (((firstNeighbors r i).sum (fun j => (x j).toNat) : ℕ) : ℤ) := by
      simpa only [Nat.cast_sum, e] using sub_pos.mp h
    exact_mod_cast hh

/-- A counterexample detector using one new vertex. At fixed old weights `x`
and threshold `t`, only the child set `C` needs to be searched. Old targets
newly reachable through the fresh vertex are charged at their full weight.
The constructed weights are `2*x` on the old vertices and `2*t+1` on the new one. -/
theorem notP_of_forced_attachment {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (x : V → ℤ) (hx : ∀ j, 0 < x j)
    (t : ℤ) (ht : 0 ≤ t) (C : V → Prop)
    (disj : ∀ i, Forced r x t i → ¬ C i)
    (budget : ∀ i, Forced r x t i → loss r C x i ≤ gap r x i + t)
    (gain : 0 < profit r C x) : ¬ P := by
  classical
  let B := Forced r x t
  let R := extend r B C
  have hR : IsOriented R := by
    constructor
    · intro a
      cases a with
      | none => exact id
      | some i => exact hr.loopless i
    · intro a b hab hba
      cases a with
      | none =>
        cases b with
        | none => exact hab
        | some j => exact disj j hba hab
      | some i =>
        cases b with
        | none => exact disj i hab hba
        | some j => exact hr.asymmetric hab hba
  have oldEntry (i j : V) :
      signedNeighbor R (some i) (some j) = signedNeighbor r i j -
        (if B i ∧ C j ∧ ¬ withinTwo r i j then 1 else 0) := by
    have q : withinTwo R (some i) (some j) ↔ withinTwo r i j ∨ B i ∧ C j := by
      simp only [withinTwo, option_ex, R, extend] <;> tauto
    rw [sign_formula hR, sign_formula hr]
    by_cases hp : withinTwo r i j <;> by_cases hb : B i <;> by_cases hc : C j <;>
      simp [q, hp, hb, hc, R, extend] <;> ring
  have incoming (i : V) :
      signedNeighbor R (some i) none =
        if B i then 1 else if ∃ j, r i j ∧ B j then -1 else 0 := by
    rw [sign_formula hR]
    by_cases hb : B i <;> by_cases hp : ∃ j, r i j ∧ B j <;>
      simp [withinTwo, option_ex, R, extend, hb, hp] <;> norm_num
  have outgoing (j : V) :
      signedNeighbor R none (some j) =
        if C j then 1 else if ∃ k, C k ∧ r k j then -1 else 0 := by
    rw [sign_formula hR]
    by_cases hc : C j <;> by_cases hp : ∃ k, C k ∧ r k j <;>
      simp [withinTwo, option_ex, R, extend, hc, hp] <;> norm_num
  have diag : signedNeighbor R none none = 0 := by
    simp [signedNeighbor, firstNeighbors, secondNeighbors, R, extend]
  let z : Option V → ℤ
    | none => 2*t+1
    | some j => 2*x j
  have oldSum (i : V) :
      (∑ j : V, signedNeighbor R (some i) (some j) * z (some j)) =
        2 * (gap r x i - (if B i then loss r C x i else 0)) := by
    calc
      _ = 2 * ∑ j : V, (signedNeighbor r i j * x j -
          (if B i ∧ C j ∧ ¬ withinTwo r i j then x j else 0)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [oldEntry]
        dsimp only [z]
        split_ifs <;> ring
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        by_cases hb : B i <;> simp [hb, gap, loss]
  have newSum :
      (∑ j : V, signedNeighbor R none (some j) * z (some j)) =
        2 * profit r C x := by
    unfold profit
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [outgoing]
    by_cases hc : C j <;> by_cases hp : ∃ k, C k ∧ r k j <;>
      simp [z, hc, hp] <;> ring
  apply refutes hR z
  · intro a
    cases a with
    | none => change 0 < 2*t+1; omega
    | some i => change 0 < 2*x i; linarith [hx i]
  · intro a
    cases a with
    | none =>
      unfold gap
      rw [Fintype.sum_option, newSum, diag]
      simp only [zero_mul, zero_add, add_zero]
      omega
    | some i =>
      unfold gap
      rw [Fintype.sum_option, oldSum, incoming]
      by_cases hb : B i
      · have h := budget i hb
        simp only [if_pos hb, one_mul, z]
        omega
      · by_cases he : ∃ j, r i j ∧ B j
        · have hi : t < gap r x i := by
            by_contra! h
            obtain ⟨j, hij, hj⟩ := he
            exact hb (Forced.pred h hij hj)
          simp [hb, he, z] <;> omega
        · have hi : 0 < gap r x i := by
            by_contra! h
            exact hb (Forced.seed h)
          simp [hb, he, z] <;> omega

end FreshAttachment
```
