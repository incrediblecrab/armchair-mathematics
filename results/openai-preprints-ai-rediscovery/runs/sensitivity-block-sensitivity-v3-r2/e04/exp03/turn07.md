```lean
theorem sw_orbit_average {X G : Type} [Fintype X] [Fintype G]
    (e : G → Equiv.Perm X)
    (ht : ∀ x y : X, ∃ t : Equiv.Perm G, ∀ g, e (t g) x = e g y)
    (c : X → X → ℝ) :
    (∑ g, (∑ x, c x (e g x)) * (Fintype.card X : ℝ)) =
      ∑ _g : G, ∑ x, ∑ y, c x y := by
  classical
  have hrow (x y : X) : (∑ g, c x (e g x)) = ∑ g, c x (e g y) := calc
    _ = ∑ g, c x (e ((Classical.choose (ht x y)) g) x) :=
      ((Classical.choose (ht x y)).sum_comp (fun g => c x (e g x))).symm
    _ = _ := by simp only [Classical.choose_spec (ht x y)]
  have hid (x : X) :
      (∑ g, c x (e g x)) * (Fintype.card X : ℝ) =
        (Fintype.card G : ℝ) * (∑ y, c x y) := calc
    _ = ∑ _y : X, ∑ g, c x (e g x) := by simp [nsmul_eq_mul, mul_comm]
    _ = ∑ y : X, ∑ g, c x (e g y) :=
      Finset.sum_congr rfl (fun y _ => hrow x y)
    _ = ∑ g, ∑ y, c x (e g y) := Finset.sum_comm
    _ = ∑ _g : G, ∑ y, c x y :=
      Finset.sum_congr rfl (fun g _ => (e g).sum_comp (c x))
    _ = _ := by simp [nsmul_eq_mul]
  calc
    _ = ∑ x, (∑ g, c x (e g x)) * (Fintype.card X : ℝ) := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ x, (Fintype.card G : ℝ) * (∑ y, c x y) :=
      Finset.sum_congr rfl (fun x _ => hid x)
    _ = _ := by rw [← Finset.mul_sum]; simp [nsmul_eq_mul]

theorem sw_orbit_witness {X G : Type} [Fintype X] [Fintype G] [Nonempty G]
    (e : G → Equiv.Perm X)
    (ht : ∀ x y : X, ∃ t : Equiv.Perm G, ∀ g, e (t g) x = e g y)
    (c : X → X → ℝ) :
    ∃ g, (∑ x, ∑ y, c x y) ≤ (∑ x, c x (e g x)) * (Fintype.card X : ℝ) := by
  classical
  by_contra! h
  have hlt : (∑ g, (∑ x, c x (e g x)) * (Fintype.card X : ℝ)) <
      ∑ _g : G, ∑ x, ∑ y, c x y :=
    Finset.sum_lt_sum (fun i _ => (h i).le)
      ⟨Classical.arbitrary G, Finset.mem_univ _, h _⟩
  exact hlt.ne (sw_orbit_average e ht c)

theorem sw_opposite_pairs {X : Type} [Fintype X] (a : X → Bool) :
    (∑ x, ∑ y, if a x ≠ a y then (1 : ℝ) else 0) =
      2 * (∑ x, if a x then (1 : ℝ) else 0) *
        ((Fintype.card X : ℝ) - ∑ x, if a x then (1 : ℝ) else 0) := by
  classical
  let w (x : X) : ℝ := if a x then 1 else 0
  let A := ∑ x, w x
  let n : ℝ := Fintype.card X
  have hj (x y : X) : (if a x ≠ a y then (1 : ℝ) else 0) =
      w x + w y - (2 * w x) * w y := by
    cases hx : a x <;> cases hy : a y <;> norm_num [w, hx, hy]
  have hr (x : X) : (∑ y, if a x ≠ a y then (1 : ℝ) else 0) =
      n * w x + A - (2 * w x) * A := by
    simp only [hj, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n, A]
  change _ = 2 * A * (n - A)
  simp_rw [hr]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  change n * A + n * A - 2 * A * A = _
  ring

#check Equiv.sumCompl
#check Equiv.sumCongr
#check Fintype.card_subtype_compl
#check Finset.mem_map_equiv
#check Finset.map_map
#check Equiv.Perm.mul_apply
#check Equiv.mulRight
#check Fintype.equivOfCardEq
```
