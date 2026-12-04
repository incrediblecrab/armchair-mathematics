```lean
theorem word_observable_hilbert_map
    {X E I : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : I → X →L[ℂ] E) (hs : Summable (fun w => ‖C w‖ ^ 2)) :
    ∃ J : X →L[ℂ] ↥(lp (fun _ : I => E) 2), ∀ x w, (J x) w = C w x := by
  let K := ∑' w, ‖C w‖ ^ 2
  have hK : 0 ≤ K := tsum_nonneg (fun _ => sq_nonneg _)
  have hmaj (x : X) (w : I) : ‖C w x‖ ^ 2 ≤ ‖C w‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((C w).le_opNorm x) 2
  have hsum (x : X) : Summable (fun w => ‖C w x‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hmaj x) (hs.mul_right _)
  let L : X →ₗ[ℂ] ↥(lp (fun _ : I => E) 2) :=
    { toFun := fun x => ⟨fun w => C w x, by
        apply memℓp_gen
        simpa using hsum x⟩
      map_add' := fun x y => lp.ext (funext fun w => (C w).map_add x y)
      map_smul' := fun c x => lp.ext (funext fun w => (C w).map_smul c x) }
  have hb (x : X) : ‖L x‖ ≤ Real.sqrt K * ‖x‖ := by
    have hsq : ‖L x‖ ^ 2 ≤ (Real.sqrt K * ‖x‖) ^ 2 := calc
      ‖L x‖ ^ 2 = ∑' w, ‖C w x‖ ^ 2 := by
        simpa [L] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (L x)
      _ ≤ ∑' w, ‖C w‖ ^ 2 * ‖x‖ ^ 2 :=
        (hsum x).tsum_le_tsum (hmaj x) (hs.mul_right _)
      _ = _ := by rw [tsum_mul_right, mul_pow, Real.sq_sqrt hK]
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq
  exact ⟨L.mkContinuous _ hb, fun _ _ => rfl⟩

theorem word_coordinate_contraction
    {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : I → I) (hinj : Function.Injective s) :
    ∃ R : ↥(lp (fun _ : I => E) 2) →L[ℂ] ↥(lp (fun _ : I => E) 2),
      ‖R‖ ≤ 1 ∧ ∀ z i, (R z) i = z (s i) := by
  let Y := ↥(lp (fun _ : I => E) 2)
  have hs (z : Y) : Summable (fun i => ‖z i‖ ^ 2) := by
    simpa using (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp z)
  have ht (z : Y) : Summable (fun i => ‖z (s i)‖ ^ 2) :=
    (hs z).comp_injective hinj
  let L : Y →ₗ[ℂ] Y :=
    { toFun := fun z => ⟨fun i => z (s i), by
        apply memℓp_gen
        simpa using ht z⟩
      map_add' := fun _ _ => lp.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => lp.ext (funext fun _ => rfl) }
  have hnorm (z : Y) : ‖z‖ ^ 2 = ∑' i, ‖z i‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z
  have hb (z : Y) : ‖L z‖ ≤ 1 * ‖z‖ := by
    rw [one_mul]
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg z)
    rw [hnorm, hnorm]
    exact Summable.tsum_le_tsum_of_inj s hinj (fun _ _ => sq_nonneg _)
      (fun _ => le_rfl) (ht z) (hs z)
  let R := L.mkContinuous 1 hb
  exact ⟨R, R.opNorm_le_bound zero_le_one hb, fun _ _ => rfl⟩

#check ContinuousLinearMap.codRestrict
#check DenseRange.subtype_mk
#check closure_subtype
#check Submodule.isClosed_topologicalClosure
#check Submodule.orthogonalProjectionOnto_apply_sub
#check Submodule.sub_starProjection_mem_orthogonal
#check Submodule.mem_orthogonal_singleton_iff_inner_right
#check Submodule.inf_orthogonal_eq_bot
#check ContinuousLinearMap.restrict
#check ContinuousLinearMap.restrict_apply
#check Polynomial.aeval_def
#check Polynomial.aeval_eq_sum_range
#check Polynomial.eval₂_at_apply
```
