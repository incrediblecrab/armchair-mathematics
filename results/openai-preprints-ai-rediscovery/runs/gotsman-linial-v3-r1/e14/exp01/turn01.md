```lean
noncomputable def fhPick {α β : Type*} [LinearOrder β]
    (A : Finset α) (hA : A.Nonempty) (π : α ≃ β) : α :=
  Classical.choose (Finset.exists_min_image A (fun x => π x) hA)

theorem fhPick_spec {α β : Type*} [LinearOrder β]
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

theorem fhFirst_uniform {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [LinearOrder β] (A : Finset α) (hA : A.Nonempty)
    (a : α) (ha : a ∈ A) :
    A.card * (∑ π : α ≃ β, if fhPick A hA π = a then (1 : ℕ) else 0) =
      Fintype.card (α ≃ β) := by
  classical
  let N (z : α) := ∑ π : α ≃ β, if fhPick A hA π = z then (1 : ℕ) else 0
  change A.card * N a = _
  have eqN (b : α) (hb : b ∈ A) : N a = N b := by
    let F (π : α ≃ β) := if fhPick A hA π = a then (1 : ℕ) else 0
    calc
      N a = ∑ π : α ≃ β, F ((Equiv.swap a b).trans π) :=
        ((fhPrecomp (β := β) (Equiv.swap a b)).sum_comp F).symm
      _ = N b := by
        apply Finset.sum_congr rfl
        intro π _
        simp only [F, fhSwap_iff A hA π a b ha hb]
  calc
    A.card * N a = ∑ b ∈ A, N a := by simp [nsmul_eq_mul]
    _ = ∑ b ∈ A, N b := Finset.sum_congr rfl fun b hb => eqN b hb
    _ = ∑ π : α ≃ β, ∑ b ∈ A, if fhPick A hA π = b then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = Fintype.card (α ≃ β) := by
      have hm (π : α ≃ β) := (fhPick_spec A hA π).1
      simp [hm]
```
