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

theorem shift_graph_energy
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : E →L[ℂ] E) (hS : ‖S‖ ≤ 1 / 2) (x : E) :
    let a := fun n : ℕ => ‖(S ^ n) x‖ ^ 2
    Summable a ∧ ‖x‖ ^ 2 ≤ (∑' n : ℕ, a n) ∧
      (∑' n : ℕ, a n) ≤ (4 / 3 : ℝ) * ‖x‖ ^ 2 ∧
      (∑' n : ℕ, a (n + 1)) ≤ (1 / 4 : ℝ) * (∑' n : ℕ, a n) := by
  let a := fun n : ℕ => ‖(S ^ n) x‖ ^ 2
  change Summable a ∧ _ ∧ _ ∧ _
  have hstep (n : ℕ) : a (n + 1) ≤ (1 / 4 : ℝ) * a n := by
    have hn : ‖S ((S ^ n) x)‖ ≤ (1 / 2 : ℝ) * ‖(S ^ n) x‖ :=
      (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    dsimp only [a]
    rw [pow_succ' S n]
    change ‖S ((S ^ n) x)‖ ^ 2 ≤ _
    calc
      _ ≤ ((1 / 2 : ℝ) * ‖(S ^ n) x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = _ := by ring
  have hdom (n : ℕ) : a n ≤ (1 / 4 : ℝ) ^ n * ‖x‖ ^ 2 := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      calc
        a (n + 1) ≤ (1 / 4 : ℝ) * a n := hstep n
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ' (1 / 4 : ℝ) n]; ring
  have hg := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
    (by norm_num : (1 / 4 : ℝ) < 1)
  have hmaj : HasSum (fun n : ℕ => (1 / 4 : ℝ) ^ n * ‖x‖ ^ 2)
      ((4 / 3 : ℝ) * ‖x‖ ^ 2) := by
    convert hg.mul_right (‖x‖ ^ 2) using 1 <;> norm_num
  have ha : Summable a :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hdom hmaj.summable
  have ht : Summable (fun n : ℕ => a (n + 1)) :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hstep (ha.mul_left (1 / 4 : ℝ))
  refine ⟨ha, ?_, ?_, ?_⟩
  · calc
      ‖x‖ ^ 2 = a 0 := by simp [a]
      _ ≤ a 0 + (∑' n : ℕ, a (n + 1)) :=
        le_add_of_nonneg_right (tsum_nonneg fun n => sq_nonneg _)
      _ = ∑' n : ℕ, a n := ha.tsum_eq_zero_add.symm
  · exact (ha.tsum_le_tsum hdom hmaj.summable).trans_eq hmaj.tsum_eq
  · exact (ht.tsum_le_tsum hstep (ha.mul_left (1 / 4 : ℝ))).trans_eq
      (ha.hasSum.mul_left (1 / 4 : ℝ)).tsum_eq

theorem shift_graph_model
    {H E : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : H ≃ₗᵢ[ℂ] E) (S : H →L[ℂ] H) (hS : ‖S‖ ≤ 1 / 2) :
    ∃ (J : H →L[ℂ] ShiftSeq E) (R : ShiftSeq E →L[ℂ] H),
      (∀ x, R (J x) = x) ∧ (∀ x, backwardShift E (J x) = J (S x)) ∧
      (∀ x, ‖x‖ ^ 2 ≤ ‖J x‖ ^ 2 ∧ ‖J x‖ ^ 2 ≤ (4 / 3 : ℝ) * ‖x‖ ^ 2) ∧
      (∀ x, ‖backwardShift E (J x)‖ ≤ (1 / 2 : ℝ) * ‖J x‖) ∧
      IsClosed (LinearMap.range J.toLinearMap : Set (ShiftSeq E)) := by
  let L : H →ₗ[ℂ] ShiftSeq E :=
    { toFun := fun x => ⟨fun n => e ((S ^ n) x), (shift_mem_iff _).mpr (by
          simpa only [e.norm_map] using (shift_graph_energy S hS x).1)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext n
        change e ((S ^ n) (x + y)) = e ((S ^ n) x) + e ((S ^ n) y)
        simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext n
        change e ((S ^ n) (c • x)) = c • e ((S ^ n) x)
        simp }
  have energy (x : H) : ‖L x‖ ^ 2 = ∑' n : ℕ, ‖(S ^ n) x‖ ^ 2 := by
    rw [shift_norm_sq]
    exact tsum_congr fun n => by change ‖e _‖ ^ 2 = _; rw [e.norm_map]
  have bounds (x : H) :
      ‖x‖ ^ 2 ≤ ‖L x‖ ^ 2 ∧ ‖L x‖ ^ 2 ≤ (4 / 3 : ℝ) * ‖x‖ ^ 2 := by
    rw [energy]
    exact ⟨(shift_graph_energy S hS x).2.1, (shift_graph_energy S hS x).2.2.1⟩
  let J := L.mkContinuous 2 (fun x => by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [(bounds x).2, sq_nonneg ‖x‖])
  let R := e.symm.toLinearIsometry.toContinuousLinearMap.comp
    (lp.evalCLM ℂ (fun _ : ℕ => E) 2 0)
  have left (x : H) : R (J x) = x := by
    change e.symm (e ((S ^ 0) x)) = x
    simp
  refine ⟨J, R, left, ?_, bounds, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext n
    change e ((S ^ (n + 1)) x) = e ((S ^ n) (S x))
    rw [pow_succ S n]
  · intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have ht : ‖backwardShift E (J x)‖ ^ 2 = ∑' n : ℕ, ‖(S ^ (n + 1)) x‖ ^ 2 := by
      rw [shift_norm_sq]
      exact tsum_congr fun n => by change ‖e _‖ ^ 2 = _; rw [e.norm_map]
    change ‖backwardShift E (J x)‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖L x‖) ^ 2
    rw [ht, mul_pow, energy]
    convert (shift_graph_energy S hS x).2.2.2 using 1 <;> norm_num
  · have hr : (LinearMap.range J.toLinearMap : Set (ShiftSeq E)) =
        {y | J (R y) = y} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact congrArg J (left x)
      · intro hy
        exact ⟨R y, hy⟩
    rw [hr]
    exact isClosed_eq (J.continuous.comp R.continuous) continuous_id
```
