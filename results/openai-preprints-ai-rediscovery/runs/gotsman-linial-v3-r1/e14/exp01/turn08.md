```lean
noncomputable def fhPick {α β : Type*} [LinearOrder β]
    (A : Finset α) (hA : A.Nonempty) (π : α ≃ β) : α :=
  Classical.choose (Finset.exists_min_image A (fun x => π x) hA)

private theorem fhPick_spec {α β : Type*} [LinearOrder β]
    (A : Finset α) (hA : A.Nonempty) (π : α ≃ β) :
    fhPick A hA π ∈ A ∧ ∀ x ∈ A, π (fhPick A hA π) ≤ π x :=
  Classical.choose_spec (Finset.exists_min_image A (fun x => π x) hA)

private theorem fhPick_unique {α β : Type*} [LinearOrder β]
    (A : Finset α) (hA : A.Nonempty) (π : α ≃ β)
    {a : α} (ha : a ∈ A) (hl : ∀ x ∈ A, π a ≤ π x) :
    fhPick A hA π = a := by
  obtain ⟨hm, hmin⟩ := fhPick_spec A hA π
  exact π.injective (le_antisymm (hmin a ha) (hl _ hm))

private def fhPrecomp {α β : Type*} (e : α ≃ α) : (α ≃ β) ≃ (α ≃ β) where
  toFun π := e.trans π
  invFun π := e.symm.trans π
  left_inv π := by ext x; simp
  right_inv π := by ext x; simp

private theorem fhSwap_iff {α β : Type*} [DecidableEq α] [LinearOrder β]
    (A : Finset α) (hA : A.Nonempty) (π : α ≃ β)
    (a b : α) (ha : a ∈ A) (hb : b ∈ A) :
    fhPick A hA ((Equiv.swap a b).trans π) = a ↔ fhPick A hA π = b := by
  have keep (x : α) (hx : x ∈ A) : Equiv.swap a b x ∈ A := by
    by_cases h₁ : x = a
    · simpa [h₁] using hb
    by_cases h₂ : x = b
    · simpa [h₂] using ha
    rwa [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have cancel (x : α) : Equiv.swap a b (Equiv.swap a b x) = x :=
    (Equiv.swap a b).left_inv x
  constructor
  · intro h
    apply fhPick_unique A hA π hb
    intro x hx
    have H := (fhPick_spec A hA ((Equiv.swap a b).trans π)).2 _ (keep x hx)
    rw [h] at H
    simpa only [Equiv.trans_apply, Equiv.swap_apply_left, cancel] using H
  · intro h
    apply fhPick_unique A hA ((Equiv.swap a b).trans π) ha
    intro x hx
    have H := (fhPick_spec A hA π).2 _ (keep x hx)
    rw [h] at H
    simpa only [Equiv.trans_apply, Equiv.swap_apply_left] using H

theorem fhFirst_weighted {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [LinearOrder β] (A : Finset α) (hA : A.Nonempty) (w : α → ℝ) :
    (A.card : ℝ) * (∑ π : α ≃ β, w (fhPick A hA π)) =
      (Fintype.card (α ≃ β) : ℝ) * ∑ b ∈ A, w b := by
  classical
  let N (z : α) := ∑ π : α ≃ β, if fhPick A hA π = z then (1 : ℝ) else 0
  have eqN (a b : α) (ha : a ∈ A) (hb : b ∈ A) : N a = N b := by
    let F (π : α ≃ β) := if fhPick A hA π = a then (1 : ℝ) else 0
    calc
      N a = ∑ π : α ≃ β, F ((Equiv.swap a b).trans π) :=
        ((fhPrecomp (β := β) (Equiv.swap a b)).sum_comp F).symm
      _ = N b := by
        apply Finset.sum_congr rfl
        intro π _
        simp only [F, fhSwap_iff A hA π a b ha hb]
  have hN (a : α) (ha : a ∈ A) : (A.card : ℝ) * N a = Fintype.card (α ≃ β) := by
    calc
      _ = ∑ b ∈ A, N a := by simp [nsmul_eq_mul]
      _ = ∑ b ∈ A, N b := Finset.sum_congr rfl fun b hb => eqN a b ha hb
      _ = ∑ π : α ≃ β, ∑ b ∈ A, if fhPick A hA π = b then (1 : ℝ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        have hm (π : α ≃ β) := (fhPick_spec A hA π).1
        simp [hm]
  have expand (π : α ≃ β) : w (fhPick A hA π) =
      ∑ b ∈ A, (if fhPick A hA π = b then (1 : ℝ) else 0) * w b := by
    simp [ite_mul, (fhPick_spec A hA π).1]
  calc
    _ = (A.card : ℝ) * ∑ π : α ≃ β, ∑ b ∈ A,
          (if fhPick A hA π = b then (1 : ℝ) else 0) * w b := by
      apply congrArg ((A.card : ℝ) * ·)
      exact Finset.sum_congr rfl fun π _ => expand π
    _ = ∑ b ∈ A, (A.card : ℝ) * (N b * w b) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [N]
      rw [Finset.sum_mul]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb => by rw [← mul_assoc, hN b hb]

noncomputable def fhLabel {α : Type*} (σ : α → Bool) (a : α) : ℝ :=
  if σ a then 1 else -1

private theorem fhLabel_ortho {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    (∑ σ : α → Bool, fhLabel σ a * fhLabel σ b) =
      if a = b then (Fintype.card (α → Bool) : ℝ) else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    have h (σ : α → Bool) : fhLabel σ a * fhLabel σ a = 1 := by
      cases hσ : σ a <;> norm_num [fhLabel, hσ]
    simp [h]
  · let F (σ : α → Bool) := Function.update σ a (!(σ a))
    have inv : Function.Involutive F := by
      intro σ
      funext j
      by_cases hj : j = a
      · subst j
        simp [F]
      · simp [F, hj]
    let e : (α → Bool) ≃ (α → Bool) := ⟨F, F, inv, inv⟩
    have flip (σ : α → Bool) : fhLabel (F σ) a * fhLabel (F σ) b =
        -(fhLabel σ a * fhLabel σ b) := by
      cases ha : σ a <;> cases hb : σ b <;> norm_num [F, fhLabel, ha, hb, Ne.symm hab]
    have H := e.sum_comp (fun σ => fhLabel σ a * fhLabel σ b)
    change (∑ σ : α → Bool, fhLabel (F σ) a * fhLabel (F σ) b) = _ at H
    simp only [flip, Finset.sum_neg_distrib] at H
    rw [if_neg hab]
    linarith only [H]

theorem fhFirstLabelCorrelation {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [LinearOrder β] (A B : Finset α)
    (hA : A.Nonempty) (hB : B.Nonempty) (u v : α → ℝ) :
    ((A ∪ B).card : ℝ) * (∑ π : α ≃ β, ∑ σ : α → Bool,
      (fhLabel σ (fhPick A hA π) * u (fhPick A hA π)) *
      (fhLabel σ (fhPick B hB π) * v (fhPick B hB π))) =
      (Fintype.card (α ≃ β) : ℝ) * (Fintype.card (α → Bool) : ℝ) *
        ∑ z ∈ A ∩ B, u z * v z := by
  classical
  let U := A ∪ B
  have hU : U.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨a, Finset.mem_union.mpr (Or.inl ha)⟩
  let W (z : α) := if z ∈ A ∩ B then u z * v z else 0
  let L : ℝ := Fintype.card (α → Bool)
  have single (π : α ≃ β) : (∑ σ : α → Bool,
      (fhLabel σ (fhPick A hA π) * u (fhPick A hA π)) *
      (fhLabel σ (fhPick B hB π) * v (fhPick B hB π))) =
        L * W (fhPick U hU π) := by
    let a := fhPick A hA π
    let b := fhPick B hB π
    let z := fhPick U hU π
    have am : a ∈ A := (fhPick_spec A hA π).1
    have bm : b ∈ B := (fhPick_spec B hB π).1
    have zm : z ∈ A ∪ B := (fhPick_spec U hU π).1
    have ha (h : z ∈ A) : a = z :=
      fhPick_unique A hA π h fun x hx =>
        (fhPick_spec U hU π).2 x (Finset.mem_union.mpr (Or.inl hx))
    have hb (h : z ∈ B) : b = z :=
      fhPick_unique B hB π h fun x hx =>
        (fhPick_spec U hU π).2 x (Finset.mem_union.mpr (Or.inr hx))
    change (∑ σ : α → Bool, (fhLabel σ a * u a) * (fhLabel σ b * v b)) = L * W z
    calc
      _ = (∑ σ : α → Bool, fhLabel σ a * fhLabel σ b) * (u a * v b) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun σ _ => by ring
      _ = L * W z := by
        rw [fhLabel_ortho]
        by_cases hj : z ∈ A ∩ B
        · obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hj
          simp only [ha h₁, hb h₂, if_true, W, if_pos hj, L]
        · have hn : a ≠ b := by
            intro eq
            apply hj
            rcases Finset.mem_union.mp zm with h | h
            · exact Finset.mem_inter.mpr ⟨h, by rw [← ha h, eq]; exact bm⟩
            · exact Finset.mem_inter.mpr ⟨by rw [← hb h, ← eq]; exact am, h⟩
          simp only [if_neg hn, W, if_neg hj, zero_mul, mul_zero]
  have Wsum : (∑ z ∈ U, W z) = ∑ z ∈ A ∩ B, u z * v z := by
    have hu : U.filter (fun z => z ∈ A ∩ B) = A ∩ B := by
      ext z
      rw [Finset.mem_filter]
      exact ⟨And.right, fun hz =>
        ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hz).1), hz⟩⟩
    dsimp only [W]
    rw [← Finset.sum_filter, hu]
  calc
    _ = (U.card : ℝ) * (∑ π : α ≃ β, L * W (fhPick U hU π)) := by
      apply congrArg ((U.card : ℝ) * ·)
      exact Finset.sum_congr rfl fun π _ => single π
    _ = L * ((U.card : ℝ) * ∑ π : α ≃ β, W (fhPick U hU π)) := by
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      rw [fhFirst_weighted, Wsum]
      dsimp only [L]
      ring

private theorem fhTwoSignIndicator (r s : ℝ) (hr : r = 1 ∨ r = -1)
    (hs : s = 1 ∨ s = -1) :
    2 * (if r ≠ s then (1 : ℝ) else 0) = 1 - r*s := by
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

private theorem fhLabeledSign {α : Type*} (σ : α → Bool) (a : α) (r : ℝ)
    (hr : r = 1 ∨ r = -1) :
    fhLabel σ a * r = 1 ∨ fhLabel σ a * r = -1 := by
  cases h : σ a <;> rcases hr with rfl | rfl <;> norm_num [fhLabel, h]

theorem fhExactDisagreement {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [LinearOrder β] (A B : Finset α)
    (hA : A.Nonempty) (hB : B.Nonempty) (u v : α → ℝ)
    (hu : ∀ z ∈ A, u z = 1 ∨ u z = -1)
    (hv : ∀ z ∈ B, v z = 1 ∨ v z = -1) :
    2 * ((A ∪ B).card : ℝ) * (∑ π : α ≃ β, ∑ σ : α → Bool,
      if fhLabel σ (fhPick A hA π) * u (fhPick A hA π) ≠
         fhLabel σ (fhPick B hB π) * v (fhPick B hB π) then (1 : ℝ) else 0) =
      (Fintype.card (α ≃ β) : ℝ) * (Fintype.card (α → Bool) : ℝ) *
        (((A ∪ B).card : ℝ) - ∑ z ∈ A ∩ B, u z * v z) := by
  classical
  let F (π : α ≃ β) (σ : α → Bool) := fhLabel σ (fhPick A hA π) * u (fhPick A hA π)
  let G (π : α ≃ β) (σ : α → Bool) := fhLabel σ (fhPick B hB π) * v (fhPick B hB π)
  have ones (π : α ≃ β) (σ : α → Bool) :
      2 * (if F π σ ≠ G π σ then (1 : ℝ) else 0) = 1 - F π σ * G π σ :=
    fhTwoSignIndicator (F π σ) (G π σ)
      (fhLabeledSign σ _ _ (hu _ (fhPick_spec A hA π).1))
      (fhLabeledSign σ _ _ (hv _ (fhPick_spec B hB π).1))
  have H := fhFirstLabelCorrelation (β := β) A B hA hB u v
  change _ * (∑ π : α ≃ β, ∑ σ : α → Bool, F π σ * G π σ) = _ at H
  have count : 2 * (∑ π : α ≃ β, ∑ σ : α → Bool, if F π σ ≠ G π σ then (1 : ℝ) else 0) =
      (Fintype.card (α ≃ β) : ℝ) * (Fintype.card (α → Bool) : ℝ) -
        ∑ π : α ≃ β, ∑ σ : α → Bool, F π σ * G π σ := by
    simp_rw [Finset.mul_sum, ones, Finset.sum_sub_distrib]
    simp [nsmul_eq_mul]
  change 2 * _ * (∑ π : α ≃ β, ∑ σ : α → Bool, if F π σ ≠ G π σ then (1 : ℝ) else 0) = _
  rw [mul_comm 2, mul_assoc, count]
  linarith only [H]

theorem fhDisagreementRatio (ρ e o : ℝ) (hρ : 0 < ρ) (he : 0 ≤ e)
    (ho : 0 ≤ o) (hs : e + o ≤ ρ) :
    4 * (e + 2*o) / (9*ρ) ≤ (e+o)/(ρ+e) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  by_cases h : 8*e ≤ ρ
  · have h₁ : 0 ≤ 5*ρ - 4*e := by linarith
    nlinarith only [mul_nonneg he h₁, mul_nonneg ho (sub_nonneg.mpr h)]
  · have h₁ : 0 ≤ 8*e-ρ := by linarith
    nlinarith only [sq_nonneg (ρ-2*e), mul_nonneg (sub_nonneg.mpr hs) h₁]
```
