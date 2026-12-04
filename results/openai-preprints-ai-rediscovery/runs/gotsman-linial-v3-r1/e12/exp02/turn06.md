```lean
abbrev wtLabels (n m : ℕ) := Fin n → Fin m × Bool

def wtReadBit {m : ℕ} (p : Fin m × Bool) (z : Cube m) : Bool :=
  if p.2 then z p.1 else !(z p.1)

def wtRead {n m : ℕ} (r : wtLabels n m) (z : Cube m) : Cube n :=
  fun i => wtReadBit (r i) z

theorem wtOneSlot {m : ℕ} (z : Cube m) (j : Fin m) (x y : Bool) :
    (∑ p : Fin m × Bool,
      if wtReadBit p z = x ∧ wtReadBit p (flipAt j z) = y then (1 : ℝ) else 0) =
      if x = y then (m : ℝ)-1 else 1 := by
  classical
  have slot (a : Fin m) :
      (∑ s : Bool, if wtReadBit (a,s) z = x ∧ wtReadBit (a,s) (flipAt j z) = y
        then (1 : ℝ) else 0) =
      if a = j then (if x = y then 0 else 1) else (if x = y then 1 else 0) := by
    by_cases h : a = j
    · subst a
      cases x <;> cases y <;> cases h : z j <;>
        simp [Fintype.sum_bool, wtReadBit, flipAt, h]
    · cases x <;> cases y <;> cases hz : z a <;>
        simp [Fintype.sum_bool, wtReadBit, flipAt, h, hz]
  rw [Fintype.sum_prod_type]
  simp_rw [slot]
  by_cases h : x = y
  · simp only [if_pos h]
    have comp (a : Fin m) : (if a = j then (0 : ℝ) else 1) =
        1 - (if a = j then 1 else 0) := by split <;> norm_num
    simp_rw [comp]
    simp [Finset.sum_sub_distrib]
  · simp [h]

theorem wtCoordinateProduct {α : Type*} [Fintype α] (n : ℕ) (w : Fin n → α → ℝ) :
    (∑ r : Fin n → α, ∏ i, w i (r i)) = ∏ i, ∑ a, w i a := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let E : (α × (Fin n → α)) ≃ (Fin (n+1) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun r => (r 0, fun i => r i.succ)
        left_inv := by rintro ⟨a,r⟩; simp
        right_inv := by
          intro r
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    rw [← E.sum_comp (fun r : Fin (n+1) → α => ∏ i, w i (r i)), Fintype.sum_prod_type]
    change (∑ a : α, ∑ r : Fin n → α, ∏ i, w i (Fin.cons a r i)) = _
    have factor (a : α) (r : Fin n → α) :
        (∏ i, w i (Fin.cons a r i)) = w 0 a * ∏ i : Fin n, w i.succ (r i) := by
      simp [Fin.prod_univ_succ]
    simp_rw [factor, ← Finset.mul_sum, ih]
    rw [← Finset.sum_mul, Fin.prod_univ_succ]

theorem wtPairCount {n m : ℕ} (z : Cube m) (j : Fin m) (x y : Cube n) :
    (∑ r : wtLabels n m, if wtRead r z = x ∧ wtRead r (flipAt j z) = y
      then (1 : ℝ) else 0) =
      ∏ i : Fin n, if x i = y i then (m : ℝ)-1 else 1 := by
  classical
  have joint (r : wtLabels n m) :
      (if wtRead r z = x ∧ wtRead r (flipAt j z) = y then (1 : ℝ) else 0) =
      ∏ i : Fin n, if wtReadBit (r i) z = x i ∧ wtReadBit (r i) (flipAt j z) = y i
        then 1 else 0 := by
    have equiv : (∀ i ∈ (Finset.univ : Finset (Fin n)),
        wtReadBit (r i) z = x i ∧ wtReadBit (r i) (flipAt j z) = y i) ↔
        wtRead r z = x ∧ wtRead r (flipAt j z) = y := by
      simp [wtRead, funext_iff, forall_and]
    rw [Finset.prod_ite_zero, if_congr equiv rfl rfl]
    simp
  simp_rw [joint]
  rw [wtCoordinateProduct]
  simp_rw [wtOneSlot]

noncomputable def wtBucketWeight {n : ℕ} (m : ℕ) (x y : Cube n) : ℝ :=
  ∏ i : Fin n, if x i = y i then (m : ℝ)-1 else 1

theorem wtBucketLaw {n m : ℕ} (z : Cube m) (j : Fin m) (H : Cube n → Cube n → ℝ) :
    (∑ r : wtLabels n m, H (wtRead r z) (wtRead r (flipAt j z))) =
      ∑ x : Cube n, ∑ y : Cube n, wtBucketWeight m x y * H x y := by
  classical
  have expand (a b : Cube n) : H a b = ∑ x : Cube n, ∑ y : Cube n,
      (if a = x ∧ b = y then (1 : ℝ) else 0) * H x y := by
    calc
      H a b = ∑ x : Cube n, ∑ y : Cube n,
          if x = a then (if y = b then H x y else 0) else 0 := by
        simp [Finset.sum_ite_irrel]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        by_cases hx : x = a <;> by_cases hy : y = b <;> simp_all
  calc
    _ = ∑ r : wtLabels n m, ∑ x : Cube n, ∑ y : Cube n,
        (if wtRead r z = x ∧ wtRead r (flipAt j z) = y then (1 : ℝ) else 0) *
        H x y := Finset.sum_congr rfl fun r _ => expand _ _
    _ = ∑ x : Cube n, ∑ y : Cube n, ∑ r : wtLabels n m,
        (if wtRead r z = x ∧ wtRead r (flipAt j z) = y then (1 : ℝ) else 0) *
        H x y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by simp_rw [← Finset.sum_mul, wtPairCount]; rfl

theorem wtBucketInfluence {n m : ℕ} (f : Cube n → ℝ) :
    (∑ r : wtLabels n m, averageSensitivity (fun z => f (wtRead r z))) =
      (m : ℝ) * ∑ x : Cube n, ∑ y : Cube n,
        wtBucketWeight m x y * (if f x ≠ f y then 1 else 0) := by
  classical
  let H : Cube n → Cube n → ℝ := fun x y => if f x ≠ f y then 1 else 0
  have edge (r : wtLabels n m) (j : Fin m) :
      ((sensitiveVertices (fun z => f (wtRead r z)) j).card : ℝ) =
        ∑ z : Cube m, H (wtRead r z) (wtRead r (flipAt j z)) := by
    dsimp only [H]
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  let T := ∑ x : Cube n, ∑ y : Cube n, wtBucketWeight m x y * H x y
  change _ = (m : ℝ) * T
  unfold averageSensitivity
  simp_rw [edge, ← Finset.sum_div]
  rw [← Finset.sum_div, Finset.sum_comm]
  have coordinate (j : Fin m) :
      (∑ r : wtLabels n m, ∑ z : Cube m, H (wtRead r z) (wtRead r (flipAt j z))) =
        (2 : ℝ)^m * T := by
    rw [Finset.sum_comm]
    simp_rw [wtBucketLaw]
    simp [T, Cube, Fintype.card_pi]
  simp_rw [coordinate]
  simp
  <;> ring
```
