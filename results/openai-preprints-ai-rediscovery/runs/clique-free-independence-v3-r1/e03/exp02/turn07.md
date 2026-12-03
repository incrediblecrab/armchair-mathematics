```lean
noncomputable def coreClosed {V : Type} (G : SimpleGraph V)
    (A I : Finset V) : Finset V := by
  classical
  exact A.filter fun x => x ∈ I ∨ ∃ y ∈ I, G.Adj y x

noncomputable def coreLoad {V : Type} (G : SimpleGraph V) (J : Finset V)
    (x : V) : ℕ := by
  classical
  exact ∑ y ∈ J, if G.Adj y x then 1 else 0

noncomputable def sparseExits {V : Type} (G : SimpleGraph V) (U J : Finset V)
    (b : ℕ) : Finset V := by
  classical
  exact ((coreClosed G U J) \ J).filter fun x => coreLoad G J x ≤ b

theorem coreLoad_swap {V : Type} (G : SimpleGraph V) (A J : Finset V) :
    ∑ x ∈ A, coreLoad G J x = ∑ y ∈ J, coreLoad G A y := by
  classical
  unfold coreLoad
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : G.Adj y x
  · simp [h, h.symm]
  · have hh : ¬ G.Adj x y := fun e => h e.symm
    simp [h, hh]

theorem sparseExits_bound {V : Type} (G : SimpleGraph V) (U J : Finset V)
    (b D : ℕ) (hD : ∀ y ∈ J, coreLoad G U y ≤ D) :
    (b+1) * (coreClosed G U J).card ≤
      (b+1) * (J.card + (sparseExits G U J b).card) + J.card * D := by
  classical
  let X := coreClosed G U J
  let H := X.filter fun x => b < coreLoad G J x
  let W := sparseExits G U J b
  have hHU : H ⊆ U := by
    intro x hx
    have hX : x ∈ X := (Finset.mem_filter.mp hx).1
    exact (Finset.mem_filter.mp hX).1
  have hcover : X ⊆ (J ∪ W) ∪ H := by
    intro x hx
    by_cases hj : x ∈ J
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hj)
    by_cases hh : b < coreLoad G J x
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hh⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hj⟩, Nat.le_of_not_gt hh⟩))
  have hc : X.card ≤ J.card + W.card + H.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _))
  have hs : (b+1) * H.card ≤ J.card * D := calc
    _ = ∑ _x ∈ H, (b+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ H, coreLoad G J x := by
      exact Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ U, coreLoad G J x :=
      Finset.sum_le_sum_of_subset_of_nonneg hHU (fun _ _ _ => Nat.zero_le _)
    _ = ∑ y ∈ J, coreLoad G U y := coreLoad_swap G U J
    _ ≤ J.card * D := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul J (coreLoad G U) D hD
  change (b+1) * X.card ≤ (b+1) * (J.card + W.card) + J.card * D
  calc
    _ ≤ (b+1) * (J.card + W.card + H.card) := Nat.mul_le_mul_left _ hc
    _ = (b+1) * (J.card + W.card) + (b+1)*H.card := Nat.mul_add .. 
    _ ≤ _ := Nat.add_le_add_left hs _

theorem expanding_sparseExits {V : Type} (G : SimpleGraph V) (U J : Finset V)
    (b D : ℕ) (L : ℝ) (hD : ∀ y ∈ J, coreLoad G U y ≤ D)
    (hexp : L * J.card < (coreClosed G U J).card)
    (hb : 2 * (D : ℝ) ≤ ((b : ℝ)+1) * (L-1)) :
    (L-1) * J.card < 2 * (sparseExits G U J b).card := by
  have h₁ : ((b : ℝ)+1) * (coreClosed G U J).card ≤
      ((b : ℝ)+1) * ((J.card : ℝ) + (sparseExits G U J b).card) +
        (J.card : ℝ) * D := by exact_mod_cast sparseExits_bound G U J b D hD
  have h₂ := mul_lt_mul_of_pos_left hexp (show 0 < (b : ℝ)+1 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hb (show 0 ≤ (J.card : ℝ) by positivity)
  by_contra! h
  have h₄ := mul_le_mul_of_nonneg_left h (show 0 ≤ (b : ℝ)+1 by positivity)
  linarith only [h₁, h₂, h₃, h₄]

theorem fiber_tail_mass {ι : Type} (F : Finset ι) (f : ι → ℕ) (b D : ℕ)
    [DecidablePred fun i => b < f i] (hD : ∀ i ∈ F, f i ≤ D) :
    ∑ i ∈ F, f i ≤ F.card * b + (F.filter fun i => b < f i).card * (D-b) := by
  classical
  calc
    _ ≤ ∑ i ∈ F, (b + if b < f i then D-b else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      have hd := hD i hi
      split_ifs <;> omega
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite]
```
