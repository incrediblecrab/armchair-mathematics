```lean
abbrev ShiftSeq (E : Type) [NormedAddCommGroup E] := ↥(lp (fun _ : ℕ => E) 2)

def ShiftMinimal {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ (∀ x ∈ M, B x ∈ M) ∧
    ∀ N : Submodule ℂ H, N ≤ M → IsClosed (N : Set H) → N ≠ ⊥ →
      (∀ x ∈ N, B x ∈ N) → N = M

theorem shift_minimal_propagates_coefficients
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : ShiftSeq E →L[ℂ] ShiftSeq E) (hB : ∀ v n, B v n = v (n + 1))
    (M : Submodule ℂ (ShiftSeq E)) (hm : ShiftMinimal B M)
    (D : Submodule ℂ E) (hD : IsClosed (D : Set E))
    (v : ShiftSeq E) (hv : v ∈ M) (hv0 : v ≠ 0) (hcoeff : ∀ n, v n ∈ D) :
    ∀ w ∈ M, ∀ n : ℕ, w n ∈ D := by
  let N : Submodule ℂ (ShiftSeq E) :=
    { carrier := {w | w ∈ M ∧ ∀ n : ℕ, w n ∈ D}
      zero_mem' := ⟨M.zero_mem, fun _ => D.zero_mem⟩
      add_mem' := fun hx hy => ⟨M.add_mem hx.1 hy.1, fun n => D.add_mem (hx.2 n) (hy.2 n)⟩
      smul_mem' := fun a _ hx => ⟨M.smul_mem a hx.1, fun n => D.smul_mem a (hx.2 n)⟩ }
  have hc : IsClosed (N : Set (ShiftSeq E)) := by
    change IsClosed ((M : Set (ShiftSeq E)) ∩ {w : ShiftSeq E | ∀ n : ℕ, w n ∈ D})
    apply hm.1.inter
    rw [Set.setOf_forall]
    exact isClosed_iInter fun n =>
      hD.preimage (lp.evalCLM ℂ (fun _ : ℕ => E) 2 n).continuous
  have hn : N ≠ ⊥ := by
    intro he
    have hh : v ∈ N := ⟨hv, hcoeff⟩
    rw [he] at hh
    exact hv0 hh
  have hi : ∀ w ∈ N, B w ∈ N := by
    intro w hw
    refine ⟨hm.2.2.1 w hw.1, fun n => ?_⟩
    rw [hB]
    exact hw.2 (n + 1)
  have he := hm.2.2.2 N (fun _ hw => hw.1) hc hn hi
  intro w hw
  rw [← he] at hw
  exact hw.2

theorem shift_zero_coordinate_control
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : ShiftSeq E →L[ℂ] ShiftSeq E) (hB : ∀ v n, B v n = v (n + 1))
    (M : Submodule ℂ (ShiftSeq E)) (r : ℝ) (hr₀ : 0 ≤ r) (hr : r < 1)
    (hb : ∀ v ∈ M, ‖B v‖ ≤ r * ‖v‖) :
    (∀ v : M, (1 - r ^ 2) * ‖v‖ ^ 2 ≤ ‖(v : ShiftSeq E) 0‖ ^ 2) ∧
      Function.Injective (fun v : M => (v : ShiftSeq E) 0) := by
  have norm_sq (v : ShiftSeq E) : ‖v‖ ^ 2 = ∑' n : ℕ, ‖v n‖ ^ 2 := by
    simpa using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v)
  have energy (v : ShiftSeq E) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖B v‖ ^ 2 := by
    have hs : Summable (fun n : ℕ => ‖v n‖ ^ 2) := by
      simpa using ((memℓp_gen_iff (p := 2) (by norm_num)).mp v.property)
    rw [norm_sq v, norm_sq (B v)]
    simp only [hB]
    exact hs.tsum_eq_zero_add
  have low (v : M) : (1 - r ^ 2) * ‖v‖ ^ 2 ≤ ‖(v : ShiftSeq E) 0‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg (B v)) (hb v v.property) 2
    rw [mul_pow] at h
    change (1 - r ^ 2) * ‖(v : ShiftSeq E)‖ ^ 2 ≤ _
    linarith only [energy v, h]
  refine ⟨low, ?_⟩
  intro x y hxy
  have hz : ((x - y : M) : ShiftSeq E) 0 = 0 := sub_eq_zero.mpr hxy
  have h := low (x - y)
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  have hp : 0 < 1 - r ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < 1 + r by linarith)]
  by_contra hn
  exact (not_lt_of_ge h) (mul_pos hp (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2))

theorem shift_minimal_one_seed_rank_bound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : ShiftSeq E →L[ℂ] ShiftSeq E) (hB : ∀ v n, B v n = v (n + 1))
    (M : Submodule ℂ (ShiftSeq E)) (hm : ShiftMinimal B M)
    (r : ℝ) (hr₀ : 0 ≤ r) (hr : r < 1) (hb : ∀ w ∈ M, ‖B w‖ ≤ r * ‖w‖)
    (D : Submodule ℂ E) [FiniteDimensional ℂ D]
    (v : ShiftSeq E) (hv : v ∈ M) (hv0 : v ≠ 0) (hcoeff : ∀ n, v n ∈ D) :
    FiniteDimensional ℂ M ∧ Module.finrank ℂ M ≤ Module.finrank ℂ D := by
  have hD := shift_minimal_propagates_coefficients B hB M hm D
    D.isClosed_of_finiteDimensional v hv hv0 hcoeff
  let L : M →ₗ[ℂ] D :=
    (((lp.evalCLM ℂ (fun _ : ℕ => E) 2 0).toLinearMap).comp M.subtype).codRestrict D
      (fun w => hD w w.property 0)
  have hinj : Function.Injective L := by
    intro x y he
    exact (shift_zero_coordinate_control B hB M r hr₀ hr hb).2
      (congrArg (fun z : D => (z : E)) he)
  haveI : FiniteDimensional ℂ M := FiniteDimensional.of_injective L hinj
  exact ⟨inferInstance, LinearMap.finrank_le_finrank_of_injective hinj⟩
```
