```lean
noncomputable def fhMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

private theorem fhMean_count {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    fhMean f * (Fintype.card α : ℝ) = ∑ a, f a := by
  exact div_mul_cancel₀ _ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0))

private theorem fhMean_nonneg {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ fhMean f :=
  div_nonneg (Finset.sum_nonneg fun a _ => hf a) (Nat.cast_nonneg _)

private theorem fhNormalizeCounts {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (f : α → β → ℝ) (U Z : ℝ)
    (H : 2*U*(∑ a, ∑ b, f a b) =
      (Fintype.card α : ℝ)*(Fintype.card β : ℝ)*(U-Z)) :
    2*U*fhMean (fun a => fhMean (f a)) = U-Z := by
  have hc : (Fintype.card α : ℝ)*(Fintype.card β : ℝ)*fhMean (fun a => fhMean (f a)) =
      ∑ a, ∑ b, f a b := by
    calc
      _ = (fhMean (fun a => fhMean (f a)) * (Fintype.card α : ℝ)) *
          (Fintype.card β : ℝ) := by ring
      _ = _ := by
        rw [fhMean_count, Finset.sum_mul]
        simp_rw [fhMean_count]
  rw [← hc] at H
  have hp : (Fintype.card α : ℝ) * (Fintype.card β : ℝ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0))
      (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card β ≠ 0))
  apply mul_left_cancel₀ hp
  calc
    _ = 2*U*((Fintype.card α : ℝ)*(Fintype.card β : ℝ)*fhMean (fun a => fhMean (f a))) := by ring
    _ = _ := H

def fhSignedBucket {n m : ℕ} (h : Fin n → Fin m) (σ : Cube n) (x : Cube m) :
    Cube n := fun i => if σ i then x (h i) else !(x (h i))

def fhShift {n : ℕ} (t x : Cube n) : Cube n := fun i =>
  if t i then x i else !(x i)

def fhHashStep {n m : ℕ} (j : Fin m) (h : Fin n → Fin m) : Cube n :=
  fun i => decide (h i ≠ j)

private theorem fhBucketTwice {n m : ℕ} (h : Fin n → Fin m) (x : Cube m)
    (τ : Cube n) : fhSignedBucket h (fhSignedBucket h τ x) x = τ := by
  funext i
  cases ht : τ i <;> cases hx : x (h i) <;> simp [fhSignedBucket, ht, hx]

def fhBucketEquiv {n m : ℕ} (h : Fin n → Fin m) (x : Cube m) : Cube n ≃ Cube n :=
  ⟨fun τ => fhSignedBucket h τ x, fun τ => fhSignedBucket h τ x,
    fhBucketTwice h x, fhBucketTwice h x⟩

theorem fhBucketEdge {n m : ℕ} (h : Fin n → Fin m) (x : Cube m)
    (τ : Cube n) (j : Fin m) :
    fhSignedBucket h τ (flipAt j x) = fhShift (fhHashStep j h) (fhSignedBucket h τ x) := by
  funext i
  by_cases hj : h i = j <;> cases ht : τ i <;>
    simp [fhSignedBucket, fhHashStep, fhShift, flipAt, hj, ht]

noncomputable def fhHits {n m : ℕ} (v : Cube n → ℝ) (h : Fin n → Fin m)
    (x : Cube m) : Finset (Cube n) :=
  Finset.univ.filter fun τ => v (fhSignedBucket h τ x) ≠ 0

private theorem fhActiveSquare (r : ℝ) :
    (if r ≠ 0 then (1 : ℝ) else 0) = (vcG r)^2 := by
  by_cases hr : r = 0
  · simp [hr, vcG]
  · by_cases hp : 0 ≤ r <;> simp [vcG, thresholdSign, hr, hp]

private theorem fhHits_mass {n m : ℕ} (v : Cube n → ℝ) (h : Fin n → Fin m)
    (x : Cube m) :
    ((fhHits v h x).card : ℝ) =
      fhMean (fun y => (vcG (v y))^2) * (Fintype.card (Cube n) : ℝ) := by
  classical
  rw [fhMean_count]
  calc
    _ = ∑ τ ∈ fhHits v h x, (1 : ℝ) := by simp
    _ = ∑ τ : Cube n, if v (fhSignedBucket h τ x) ≠ 0 then (1 : ℝ) else 0 := by
      rw [fhHits, Finset.sum_filter]
    _ = ∑ τ : Cube n, (vcG (v (fhSignedBucket h τ x)))^2 :=
      Finset.sum_congr rfl fun τ _ => fhActiveSquare _
    _ = _ := (fhBucketEquiv h x).sum_comp (fun y => (vcG (v y))^2)

private theorem fhOverlap_correlation {n m : ℕ} (v : Cube n → ℝ)
    (h : Fin n → Fin m) (x : Cube m) (j : Fin m) :
    (∑ τ ∈ fhHits v h x ∩ fhHits v h (flipAt j x),
      vcG (v (fhSignedBucket h τ x)) * vcG (v (fhSignedBucket h τ (flipAt j x)))) =
      fhMean (fun y => vcG (v y) * vcG (v (fhShift (fhHashStep j h) y))) *
        (Fintype.card (Cube n) : ℝ) := by
  classical
  rw [fhMean_count]
  calc
    _ = ∑ τ : Cube n, vcG (v (fhSignedBucket h τ x)) *
        vcG (v (fhSignedBucket h τ (flipAt j x))) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro τ _ hn
      by_cases ha : v (fhSignedBucket h τ x) = 0
      · simp [ha, vcG]
      by_cases hb : v (fhSignedBucket h τ (flipAt j x)) = 0
      · simp [hb, vcG]
      exact False.elim (hn (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩))
    _ = _ := by
      simp_rw [fhBucketEdge]
      exact (fhBucketEquiv h x).sum_comp
        (fun y => vcG (v y) * vcG (v (fhShift (fhHashStep j h) y)))

private theorem fhUnionLoss (M U Y D : ℝ) (hm : 0 ≤ M) (hlo : M ≤ U)
    (hy : U - 2*M ≤ Y) (hd : 0 ≤ D) (he : 2*U*D = U-Y) :
    4*(M-Y) ≤ 9*M*D := by
  by_cases hl : 8*U ≤ 9*M
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hl) hd, he, hlo]
  · have hU : 0 < U := by linarith only [hm, hl]
    have hc : 0 ≤ M-U*D := by linarith only [he, hy]
    have hs : 0 ≤ 8*U-9*M := by linarith only [hl]
    have hmul := congrArg (fun z : ℝ => z*U) he
    apply (mul_le_mul_iff_of_pos_right hU).mp
    nlinarith only [mul_nonneg hs hc, sq_nonneg (2*U-3*M), hmul]

theorem fhEdgeLossOfCount {n m : ℕ} {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (v : Cube n → ℝ) (h : Fin n → Fin m) (x : Cube m) (j : Fin m)
    (F : α → β → Cube m → ℝ)
    (H : 2 * ((fhHits v h x ∪ fhHits v h (flipAt j x)).card : ℝ) *
      (∑ a, ∑ b, if F a b x ≠ F a b (flipAt j x) then (1 : ℝ) else 0) =
      (Fintype.card α : ℝ)*(Fintype.card β : ℝ) *
        (((fhHits v h x ∪ fhHits v h (flipAt j x)).card : ℝ) -
          ∑ τ ∈ fhHits v h x ∩ fhHits v h (flipAt j x),
            vcG (v (fhSignedBucket h τ x)) * vcG (v (fhSignedBucket h τ (flipAt j x))))) :
    let ρ := fhMean (fun y => (vcG (v y))^2)
    4*(ρ - fhMean (fun y => vcG (v y) * vcG (v (fhShift (fhHashStep j h) y)))) ≤
      9*ρ*fhMean (fun a => fhMean (fun b =>
        if F a b x ≠ F a b (flipAt j x) then (1 : ℝ) else 0)) := by
  classical
  let A := fhHits v h x
  let B := fhHits v h (flipAt j x)
  let N : ℝ := Fintype.card (Cube n)
  let U : ℝ := (A ∪ B).card
  let ρ := fhMean (fun y => (vcG (v y))^2)
  let R := fhMean (fun y => vcG (v y) * vcG (v (fhShift (fhHashStep j h) y)))
  let f (a : α) (b : β) : ℝ := if F a b x ≠ F a b (flipAt j x) then 1 else 0
  let D := fhMean (fun a => fhMean (f a))
  have D0 : 0 ≤ D := fhMean_nonneg _ fun a => fhMean_nonneg _ fun b => by
    dsimp only [f]
    split <;> norm_num
  have hA : (A.card : ℝ) = ρ*N := fhHits_mass v h x
  have hB : (B.card : ℝ) = ρ*N := fhHits_mass v h (flipAt j x)
  have hlo : ρ*N ≤ U := by
    rw [← hA]
    change (A.card : ℝ) ≤ ((A ∪ B).card : ℝ)
    exact_mod_cast Finset.card_le_card (Finset.subset_union_left (s₁ := A) (s₂ := B))
  have hU : U + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    dsimp only [U]
    exact_mod_cast Finset.card_union_add_card_inter A B
  have point (r s : ℝ) : (-1 : ℝ) ≤ vcG r * vcG s := by
    unfold vcG thresholdSign
    split_ifs <;> norm_num
  have hR : -((A ∩ B).card : ℝ) ≤ R*N := by
    calc
      _ = ∑ _τ ∈ A ∩ B, (-1 : ℝ) := by simp
      _ ≤ ∑ τ ∈ A ∩ B, vcG (v (fhSignedBucket h τ x)) *
          vcG (v (fhSignedBucket h τ (flipAt j x))) :=
        Finset.sum_le_sum fun τ _ => point _ _
      _ = _ := fhOverlap_correlation v h x j
  rw [fhOverlap_correlation] at H
  have heq : 2*U*D = U-R*N := fhNormalizeCounts f U (R*N) H
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  have hM : 0 ≤ ρ*N := by rw [← hA]; positivity
  have hbound := fhUnionLoss (ρ*N) U (R*N) D hM hlo
    (by linarith only [hA, hB, hU, hR]) D0 heq
  change 4*(ρ-R) ≤ 9*ρ*D
  apply (mul_le_mul_iff_of_pos_right hN).mp
  linarith only [hbound]
```
