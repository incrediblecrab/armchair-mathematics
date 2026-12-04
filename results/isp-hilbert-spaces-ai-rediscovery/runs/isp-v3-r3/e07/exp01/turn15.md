```lean
abbrev ShiftSeq (E : Type) [NormedAddCommGroup E] := ↥(lp (fun _ : ℕ => E) 2)

theorem shift_mem_iff {E : Type} [NormedAddCommGroup E] (v : ℕ → E) :
    Memℓp v 2 ↔ Summable (fun n => ‖v n‖ ^ 2) := by
  simpa using (memℓp_gen_iff (p := 2) (f := v) (by norm_num))

theorem shift_norm_sq {E : Type} [NormedAddCommGroup E] (v : ShiftSeq E) :
    ‖v‖ ^ 2 = ∑' n : ℕ, ‖v n‖ ^ 2 := by
  simpa using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v)

noncomputable def shiftForward : ShiftSeq ℂ →L[ℂ] ShiftSeq ℂ := by
  let u (x : ShiftSeq ℂ) : ℕ → ℂ := fun n => Nat.casesOn n 0 (fun j => x j)
  have tail (x : ShiftSeq ℂ) : Summable (fun n : ℕ => ‖u x (n + 1)‖ ^ 2) :=
    (shift_mem_iff _).mp x.property
  have hs (x : ShiftSeq ℂ) : Summable (fun n : ℕ => ‖u x n‖ ^ 2) :=
    (summable_nat_add_iff 1).mp (tail x)
  let L : ShiftSeq ℂ →ₗ[ℂ] ShiftSeq ℂ :=
    { toFun := fun x => ⟨u x, (shift_mem_iff _).mpr (hs x)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext n
        cases n with
        | zero => change (0 : ℂ) = 0 + 0; simp
        | succ n => rfl
      map_smul' := by
        intro a x
        apply Subtype.ext
        funext n
        cases n with
        | zero => change (0 : ℂ) = a • (0 : ℂ); simp
        | succ n => rfl }
  apply L.mkContinuous 1
  intro x
  have he : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [shift_norm_sq (L x), shift_norm_sq x]
    change (∑' n, ‖u x n‖ ^ 2) = _
    rw [(hs x).tsum_eq_zero_add]
    change ‖(0 : ℂ)‖ ^ 2 + (∑' n : ℕ, ‖x n‖ ^ 2) = _
    simp
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.le

theorem shift_forward_strict_descent
    (M : Submodule ℂ (ShiftSeq ℂ)) (hc : IsClosed (M : Set (ShiftSeq ℂ)))
    (hn : M ≠ ⊥) (hi : ∀ x ∈ M, shiftForward x ∈ M) :
    ∃ K : Submodule ℂ (ShiftSeq ℂ), K < M ∧ IsClosed (K : Set (ShiftSeq ℂ)) ∧
      K ≠ ⊥ ∧ ∀ x ∈ K, shiftForward x ∈ K := by
  classical
  have hex : ∃ j : ℕ, ∃ x ∈ M, x j ≠ 0 := by
    by_contra! h
    apply hn
    refine le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    exact Subtype.ext (funext fun j => h j x hx)
  let k := Nat.find hex
  obtain ⟨x, hx, hxk⟩ := Nat.find_spec hex
  let f := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k
  let K := M ⊓ LinearMap.ker f.toLinearMap
  have hz (y : ShiftSeq ℂ) (hy : y ∈ M) : shiftForward y k = 0 := by
    cases hk : k with
    | zero => rfl
    | succ j =>
      change y j = 0
      by_contra hh
      have hlt : j < k := by omega
      exact Nat.find_min hex hlt ⟨y, hy, hh⟩
  have hK (y : ShiftSeq ℂ) (hy : y ∈ M) : shiftForward y ∈ K :=
    ⟨hi _ hy, hz y hy⟩
  refine ⟨K, lt_of_le_of_ne inf_le_left ?_, hc.inter f.isClosed_ker, ?_,
    fun y hy => hK y hy.1⟩
  · intro he
    have hh : x ∈ K := he ▸ hx
    exact hxk hh.2
  · intro he
    have hh := hK x hx
    rw [he] at hh
    have hzero : shiftForward x = 0 := hh
    exact hxk (congrArg (fun z : ShiftSeq ℂ => z (k + 1)) hzero)
```
