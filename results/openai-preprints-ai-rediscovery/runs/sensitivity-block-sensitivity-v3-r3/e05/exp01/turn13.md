```lean
namespace WidthOrbit

def pull {I J : Type} (p : Equiv.Perm I) (x : I × J → Bool) (z : I × J) : Bool :=
  x (p z.1, z.2)

def mark (b : Bool) : ℝ := if b then 1 else 0

noncomputable def mass {I J : Type} [Fintype I] (f : (I × J → Bool) → Bool)
    (x : I × J → Bool) : ℝ := ∑ p : Equiv.Perm I, mark (f (pull p x))

theorem pull_flip {I J : Type} (p : Equiv.Perm I) (x : I × J → Bool)
    (a : I) (j : J) :
    pull p (flip x {(a,j)}) = flip (pull p x) {(p.symm a,j)} := by
  classical
  funext ⟨i,k⟩
  have he : p i = a ↔ i = p.symm a := by
    constructor
    · intro h
      simpa using congrArg p.symm h
    · rintro rfl
      simp
  simp [pull, flip, he]

theorem mass_pull {I J : Type} [Fintype I] (f : (I × J → Bool) → Bool)
    (x : I × J → Bool) (q : Equiv.Perm I) : mass f (pull q x) = mass f x := by
  classical
  let e : Equiv.Perm I ≃ Equiv.Perm I :=
    { toFun := fun p => p.trans q
      invFun := fun p => p.trans q.symm
      left_inv := fun p => by ext i; simp
      right_inv := fun p => by ext i; simp }
  exact e.sum_comp (fun p => mark (f (pull p x)))

theorem mass_same_row {I J : Type} [Fintype I] (f : (I × J → Bool) → Bool)
    (x : I × J → Bool) (a b : I) (j : J) (h : ∀ k, x (a,k) = x (b,k)) :
    mass f (flip x {(a,j)}) = mass f (flip x {(b,j)}) := by
  classical
  let q := Equiv.swap a b
  have fixx : pull q x = x := by
    funext ⟨i,k⟩
    by_cases ha : i = a
    · subst i
      simpa [pull, q] using (h k).symm
    · by_cases hb : i = b
      · subst i
        simpa [pull, q] using h k
      · simp [pull, q, Equiv.swap_apply_of_ne_of_ne ha hb]
  rw [← mass_pull f (flip x {(a,j)}) q, pull_flip, fixx]
  simp [q]

theorem row_hop_budget {I J : Type} [Fintype I] [Fintype J]
    (f : (I × J → Bool) → Bool) (x : I × J → Bool) (a : I) (j : J)
    (E : Finset I) (hE : ∀ i ∈ E, ∀ k, x (a,k) = x (i,k)) :
    (E.card : ℝ) * |mass f (flip x {(a,j)}) - mass f x| ≤
      (Fintype.card (Equiv.Perm I) : ℝ) * sensitivity f := by
  classical
  let cost (i : I) (p : Equiv.Perm I) : ℝ :=
    |mark (f (pull p (flip x {(i,j)}))) - mark (f (pull p x))|
  have one (i : I) : |mass f (flip x {(i,j)}) - mass f x| ≤ ∑ p, cost i p := by
    unfold mass
    rw [← Finset.sum_sub_distrib]
    apply Finset.abs_sum_le_sum_abs
  have local_bound (p : Equiv.Perm I) : (∑ i ∈ E, cost i p) ≤ sensitivity f := by
    let y := pull p x
    let D := E.filter fun i => f (flip y {(p.symm i,j)}) ≠ f y
    have eqcost (i : I) : cost i p =
        if f (flip y {(p.symm i,j)}) ≠ f y then 1 else 0 := by
      dsimp [cost]
      rw [pull_flip]
      change |mark (f (flip y {(p.symm i,j)})) - mark (f y)| = _
      cases f (flip y {(p.symm i,j)}) <;> cases f y <;> norm_num [mark]
    have eqsum : (∑ i ∈ E, cost i p) = (D.card : ℝ) := by
      simp only [eqcost, D, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [eqsum]
    exact_mod_cast (show D.card ≤ sensitivity f from by
      apply le_trans _ (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y))
      apply Finset.card_le_card_of_injOn (fun i => (p.symm i,j))
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i _ k _ e
        exact p.symm.injective (congrArg Prod.fst e))
  calc
    _ = ∑ i ∈ E, |mass f (flip x {(i,j)}) - mass f x| := by
      rw [← Finset.sum_congr rfl (fun i hi =>
        congrArg (fun z : ℝ => |z - mass f x|) (mass_same_row f x a i j (hE i hi)))]
      simp
    _ ≤ ∑ i ∈ E, ∑ p, cost i p := Finset.sum_le_sum fun i _ => one i
    _ = ∑ p, ∑ i ∈ E, cost i p := Finset.sum_comm
    _ ≤ ∑ _p : Equiv.Perm I, (sensitivity f : ℝ) :=
      Finset.sum_le_sum fun p _ => local_bound p
    _ = _ := by simp

end WidthOrbit
```
