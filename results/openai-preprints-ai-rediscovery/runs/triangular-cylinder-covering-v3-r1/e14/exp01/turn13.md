```lean
open scoped Classical

theorem motif_collision_budget {α β ι : Type*} [Fintype ι] [DecidableEq β]
    (f : ι → α → β)
    (hpair : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    (s : Finset α) :
    2 * (∑ i, (s.card - (s.image (f i)).card)) + s.card ≤ s.card ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    let bad : Finset ι := Finset.univ.filter fun i => f i x ∈ s.image (f i)
    let S (y : α) : Finset ι := Finset.univ.filter fun i => f i x = f i y
    have hone (y : α) (hy : y ∈ s) : (S y).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hne
      have hi' : f i x = f i y := (Finset.mem_filter.mp hi).2
      have hj' : f j x = f j y := (Finset.mem_filter.mp hj).2
      have hxy : x = y := hpair i j hne (Prod.ext hi' hj')
      exact hx (hxy.symm ▸ hy)
    have hsub : bad ⊆ s.biUnion S := by
      intro i hi
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩⟩
    have hb : bad.card ≤ s.card := calc
      _ ≤ (s.biUnion S).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ s, (S y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ s, 1 := Finset.sum_le_sum hone
      _ = _ := by simp
    have he (i : ι) :
        (insert x s).card - ((insert x s).image (f i)).card =
          (s.card - (s.image (f i)).card) + (if i ∈ bad then 1 else 0) := by
      have hle : (s.image (f i)).card ≤ s.card := Finset.card_image_le
      by_cases hi : f i x ∈ s.image (f i)
      · have hb' : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        simp only [if_pos hb', Finset.card_insert_of_notMem hx, Finset.image_insert,
          Finset.insert_eq_of_mem hi]
        omega
      · have hb' : i ∉ bad := fun h => hi (Finset.mem_filter.mp h).2
        simp only [if_neg hb', Finset.card_insert_of_notMem hx, Finset.image_insert,
          Finset.card_insert_of_notMem hi, add_zero]
        omega
    have hsum : (∑ i : ι, if i ∈ bad then 1 else 0 : ℕ) = bad.card := by
      rw [← Finset.sum_filter]
      simp
    simp_rw [he]
    rw [Finset.sum_add_distrib, hsum, Finset.card_insert_of_notMem hx]
    nlinarith only [ih, hb]

theorem motif_two_projection_injective (u v : Space) (hn : ∀ t : ℝ, u ≠ t • v) :
    Function.Injective (fun x => (projection u x, projection v x)) := by
  have par (w x y : Space) (h : projection w x = projection w y) :
      x - y = (inner ℝ w x - inner ℝ w y) • w := by
    calc
      _ = (projection w x - projection w y) + (inner ℝ w x - inner ℝ w y) • w := by
        unfold projection
        rw [sub_smul]
        abel
      _ = _ := by rw [h, sub_self, zero_add]
  intro x y he
  have hu := par u x y (congrArg Prod.fst he)
  have hv := par v x y (congrArg Prod.snd he)
  let a := inner ℝ u x - inner ℝ u y
  let b := inner ℝ v x - inner ℝ v y
  change x - y = a • u at hu
  change x - y = b • v at hv
  by_cases ha : a = 0
  · exact sub_eq_zero.mp (by simpa [ha] using hu)
  · exfalso
    apply hn (a⁻¹ * b)
    calc
      u = a⁻¹ • (a • u) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = a⁻¹ • (b • v) := by rw [← hu, hv]
      _ = _ := smul_smul _ _ _

private theorem motif_one_axis_loss {α β : Type*} [DecidableEq β] (f : α → β)
    (g : β → ℝ) (cap : ℝ) (hg : ∀ p, g p ≤ cap) (s : Finset α) :
    (∑ x ∈ s, g (f x)) ≤ (∑ p ∈ s.image f, g p) +
      cap * ((s.card - (s.image f).card : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hle : (s.image f).card ≤ s.card := Finset.card_image_le
    by_cases h : f x ∈ s.image f
    · simp only [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Finset.image_insert,
        Finset.insert_eq_of_mem h]
      have hd : s.card + 1 - (s.image f).card = (s.card - (s.image f).card) + 1 := by omega
      rw [hd, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith only [ih, hg (f x)]
    · simp only [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Finset.image_insert,
        Finset.card_insert_of_notMem h, Finset.sum_insert h]
      rw [show s.card + 1 - ((s.image f).card + 1) = s.card - (s.image f).card by omega]
      linarith only [ih]

theorem motif_fractional_charge {α β ι : Type*} [Fintype ι] [DecidableEq β]
    (f : ι → α → β) (g : ι → β → ℝ) (s : Finset α) (cap : ℝ)
    (hg : ∀ i p, g i p ≤ cap) (hcov : ∀ x ∈ s, 1 ≤ ∑ i, g i (f i x)) :
    (s.card : ℝ) ≤ (∑ i, ∑ p ∈ s.image (f i), g i p) +
      cap * ((∑ i, (s.card - (s.image (f i)).card) : ℕ) : ℝ) := by
  classical
  calc
    _ = ∑ _x ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ s, ∑ i, g i (f i x) := Finset.sum_le_sum hcov
    _ = ∑ i, ∑ x ∈ s, g i (f i x) := Finset.sum_comm
    _ ≤ ∑ i, ((∑ p ∈ s.image (f i), g i p) +
        cap * ((s.card - (s.image (f i)).card : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun i _ => motif_one_axis_loss (f i) (g i) cap (hg i) s
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum]

-- A fractional cover of low pointwise weight per direction is already a
-- valid price bound for EVERY translated seven-point test with reward four.
-- Its directions need only be distinct as unoriented lines.
theorem motif_seven_fractional_barrier {m : ℕ} (u : Fin m → Space)
    (hn : ∀ i j, i ≠ j → ∀ t : ℝ, u i ≠ t • u j)
    (s : Finset Space) (hs : s.card = 7) (g : Fin m → Space → ℝ)
    (hg : ∀ i p, g i p ≤ 1/7)
    (hcov : ∀ x ∈ s, 1 ≤ ∑ i, g i (projection (u i) x)) :
    4 ≤ ∑ i, ∑ p ∈ s.image (projection (u i)), g i p := by
  have hb := motif_collision_budget (fun i => projection (u i))
    (fun i j h => motif_two_projection_injective _ _ (hn i j h)) s
  have hc := motif_fractional_charge (fun i => projection (u i)) g s (1/7) hg hcov
  rw [hs] at hb hc
  have hL : (∑ i, (7 - (s.image (projection (u i))).card)) ≤ 21 := by omega
  have hR : ((∑ i, (7 - (s.image (projection (u i))).card) : ℕ) : ℝ) ≤ 21 := by
    exact_mod_cast hL
  linarith only [hR, hc]
```
