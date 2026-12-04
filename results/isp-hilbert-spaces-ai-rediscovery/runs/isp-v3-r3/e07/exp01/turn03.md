```lean
abbrev ShiftSeq (E : Type) [NormedAddCommGroup E] := ↥(lp (fun _ : ℕ => E) 2)

theorem shift_mem_iff {E : Type} [NormedAddCommGroup E] (v : ℕ → E) :
    Memℓp v 2 ↔ Summable (fun n => ‖v n‖ ^ 2) := by
  simpa using (memℓp_gen_iff (p := 2) (f := v) (by norm_num))

theorem shift_norm_sq {E : Type} [NormedAddCommGroup E] (v : ShiftSeq E) :
    ‖v‖ ^ 2 = ∑' n : ℕ, ‖v n‖ ^ 2 := by
  simpa using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v)

noncomputable def backwardShift (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ShiftSeq E →L[ℂ] ShiftSeq E := by
  let L : ShiftSeq E →ₗ[ℂ] ShiftSeq E :=
    { toFun := fun v => ⟨fun n => v (n + 1), (shift_mem_iff _).mpr
          (((shift_mem_iff _).mp v.property).comp_injective Nat.succ_injective)⟩
      map_add' := fun _ _ => by apply Subtype.ext; rfl
      map_smul' := fun _ _ => by apply Subtype.ext; rfl }
  apply L.mkContinuous 1
  intro v
  have ha := (shift_mem_iff _).mp v.property
  have h : ‖L v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [shift_norm_sq, shift_norm_sq v, ha.tsum_eq_zero_add]
    change (∑' n : ℕ, ‖v (n + 1)‖ ^ 2) ≤ ‖v 0‖ ^ 2 + _
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [one_mul]
  nlinarith [norm_nonneg (L v), norm_nonneg v]

theorem backwardShift_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : ShiftSeq E) (n : ℕ) : backwardShift E v n = v (n + 1) := rfl

section
variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
#find ∃ (s : Set H) (b : HilbertBasis s ℂ H), _
#find ∀ {ι : Type} {v : ι → H}, Orthonormal ℂ v → Countable ι
#check HilbertBasis.reindex
#check Infinite.natEmbedding
#check Denumerable.eqv
#synth TopologicalSpace.SeparableSpace (ShiftSeq (ShiftSeq ℂ))
end
```
