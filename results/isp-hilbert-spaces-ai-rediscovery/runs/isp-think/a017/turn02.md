```lean
open scoped ENNReal in
set_option maxHeartbeats 1500000 in
theorem hilbert_core_for_countably_many_contractions
    {X E : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : X →L[ℂ] E) (F : ℕ → X →L[ℂ] X)
    (hF : ∀ i x, ‖F i x‖ ≤ ‖x‖) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : TopologicalSpace.SeparableSpace H)
      (J : X →L[ℂ] H), DenseRange J ∧ (∀ x, ‖U x‖ ≤ ‖J x‖) ∧
      ∀ i x, ‖J (F i x)‖ ≤ (2 : ℝ) ^ (i + 1) * ‖J x‖ := by
  classical
  let enc : List ℕ → ℕ := List.foldr (fun i k => 2 ^ i * (2 * k + 1)) 0
  have enc_pos (i : ℕ) (w : List ℕ) : 0 < enc (i :: w) := by
    change 0 < 2 ^ i * (2 * enc w + 1)
    positivity
  have parts (i j k l : ℕ) (h : 2 ^ i * (2*k+1) = 2 ^ j * (2*l+1)) :
      i = j ∧ k = l := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => simp only [pow_zero, one_mul] at h; exact ⟨rfl, by omega⟩
      | succ j =>
        have he : 2*k+1 = 2*(2^j*(2*l+1)) := by
          simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
        omega
    | succ i ih =>
      cases j with
      | zero =>
        have he : 2*(2^i*(2*k+1)) = 2*l+1 := by
          simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
        omega
      | succ j =>
        have he : 2*(2^i*(2*k+1)) = 2*(2^j*(2*l+1)) := by
          simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
        obtain ⟨hij, hkl⟩ := ih j (by omega)
        exact ⟨congrArg Nat.succ hij, hkl⟩
  have henc : Function.Injective enc := by
    intro u
    induction u with
    | nil =>
      intro v h
      cases v with
      | nil => rfl
      | cons j v => exact ((enc_pos j v).ne' h.symm).elim
    | cons i u ih =>
      intro v h
      cases v with
      | nil => exact ((enc_pos i u).ne' h).elim
      | cons j v =>
        obtain ⟨hij, huv⟩ := parts i j (enc u) (enc v) h
        rw [hij, ih huv]

  let r (i : ℕ) : ℝ := 2 ^ (i + 1)
  have hr (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  let col : List ℕ → X →L[ℂ] E :=
    List.foldr (fun i B => (r i : ℂ)⁻¹ • B.comp (F i)) U
  have step (i : ℕ) (w : List ℕ) (x : X) :
      ‖col (i :: w) x‖ = (r i)⁻¹ * ‖col w (F i x)‖ := by
    change ‖(r i : ℂ)⁻¹ • col w (F i x)‖ = _
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (hr i)]
  have bound (w : List ℕ) (x : X) :
      ((enc w : ℝ) + 1) * ‖col w x‖ ≤ ‖U‖ * ‖x‖ := by
    induction w generalizing x with
    | nil => simpa [enc, col] using U.le_opNorm x
    | cons i w ih =>
      have he : (enc (i :: w) : ℝ) + 1 ≤ r i * ((enc w : ℝ) + 1) := by
        change ((2 ^ i * (2 * enc w + 1) : ℕ) : ℝ) + 1 ≤
          2 ^ (i+1) * ((enc w : ℝ) + 1)
        push_cast
        rw [pow_succ]
        nlinarith [show (1 : ℝ) ≤ 2 ^ i from one_le_pow₀ (by norm_num)]
      calc
        _ ≤ (r i * ((enc w : ℝ) + 1)) * ‖col (i :: w) x‖ :=
          mul_le_mul_of_nonneg_right he (norm_nonneg _)
        _ = ((enc w : ℝ) + 1) * ‖col w (F i x)‖ := by
          rw [step]
          field_simp [(hr i).ne']
        _ ≤ ‖U‖ * ‖F i x‖ := ih _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hF i x) (norm_nonneg _)

  let wt (w : List ℕ) : ℝ := 1 / ((enc w : ℝ) + 1)
  have hseries : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
    have htwo : 1 < (2 : ℕ) := by decide
    first
    | exact Real.summable_one_div_nat_pow.mpr htwo
    | exact summable_one_div_nat_pow.mpr htwo
    | exact?
  have hshift : Summable (fun n : ℕ => 1 / ((n+1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 hseries
  have hwt : Summable (fun w : List ℕ => wt w ^ 2) := by
    simpa [wt, one_div, inv_pow, Function.comp_def] using hshift.comp_injective henc
  have major (x : X) (w : List ℕ) :
      ‖col w x‖ ^ 2 ≤ wt w ^ 2 * (‖U‖ * ‖x‖) ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [show wt w * (‖U‖ * ‖x‖) = (‖U‖ * ‖x‖) / ((enc w : ℝ) + 1) by
      dsimp [wt]; ring]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm ‖col w x‖] using bound w x
  have hsum (x : X) : Summable (fun w : List ℕ => ‖col w x‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (major x) (hwt.mul_right _)

  let V := lp (fun _ : List ℕ => E) 2
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem (x : X) : Memℓp (fun w : List ℕ => col w x) 2 := by
    first
    | simpa [Memℓp, Real.rpow_two] using hsum x
    | apply (memℓp_gen_iff hp).2
      simpa only [htwo, Real.rpow_two] using hsum x
    | have h : Summable (fun w : List ℕ => ‖col w x‖ ^ (2 : ℝ≥0∞).toReal) := by
        simpa only [htwo, Real.rpow_two] using hsum x
      exact?
  let L : X →ₗ[ℂ] V :=
    { toFun := fun x => ⟨fun w => col w x, hmem x⟩
      map_add' := fun x y => Subtype.ext (funext fun w => (col w).map_add x y)
      map_smul' := fun a x => Subtype.ext (funext fun w => (col w).map_smul a x) }
  have energy (x : X) : ‖L x‖ ^ 2 = ∑' w : List ℕ, ‖col w x‖ ^ 2 := by
    let v : lp (fun _ : List ℕ => E) 2 := L x
    have he : ‖v‖ ^ (2 : ℝ≥0∞).toReal = ∑' w, ‖v w‖ ^ (2 : ℝ≥0∞).toReal := by
      first | apply lp.norm_rpow_eq_tsum <;> norm_num | exact?
    simpa only [htwo, Real.rpow_two] using he

  let C := Real.sqrt (∑' w : List ℕ, wt w ^ 2) * ‖U‖
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hL (x : X) : ‖L x‖ ≤ C * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [energy]
    calc
      _ ≤ ∑' w : List ℕ, wt w ^ 2 * (‖U‖ * ‖x‖) ^ 2 :=
        (hsum x).tsum_le_tsum (major x) (hwt.mul_right _)
      _ = (C * ‖x‖) ^ 2 := by
        rw [tsum_mul_right]
        simp only [C, mul_pow, Real.sq_sqrt (tsum_nonneg fun w : List ℕ => sq_nonneg (wt w))]
        ring
  have anchor (x : X) : ‖U x‖ ≤ ‖L x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [energy]
    simpa [col] using (hsum x).sum_le_tsum ({[]} : Finset (List ℕ))
      (fun _ _ => sq_nonneg _)
  have liftBound (i : ℕ) (x : X) : ‖L (F i x)‖ ≤ r i * ‖L x‖ := by
    have inj : Function.Injective (List.cons i : List ℕ → List ℕ) :=
      fun _ _ h => (List.cons.inj h).2
    have hsub : (∑' w : List ℕ, ‖col (i :: w) x‖ ^ 2) ≤
        ∑' w : List ℕ, ‖col w x‖ ^ 2 := by
      have hs := (hsum x).comp_injective inj
      apply le_of_tendsto hs.hasSum
      apply Filter.Eventually.of_forall
      intro s
      calc
        _ = ∑ v ∈ s.image (List.cons i), ‖col v x‖ ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ hab => inj hab)]
          rfl
        _ ≤ _ := (hsum x).sum_le_tsum _ (fun _ _ => sq_nonneg _)
    have he (w : List ℕ) :
        ‖col w (F i x)‖ ^ 2 = ‖col (i :: w) x‖ ^ 2 * r i ^ 2 := by
      rw [step]
      field_simp [(hr i).ne']
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hr i).le (norm_nonneg _))).mp
    rw [energy, mul_pow, energy]
    calc
      _ = (∑' w : List ℕ, ‖col (i :: w) x‖ ^ 2) * r i ^ 2 := by
        simp_rw [he]
        rw [tsum_mul_right]
      _ ≤ _ := by
        simpa only [mul_comm (r i ^ 2)] using
          mul_le_mul_of_nonneg_right hsub (sq_nonneg (r i))

  let K := (LinearMap.range L).topologicalClosure
  have hK : IsClosed (K : Set V) := isClosed_closure
  letI : CompleteSpace K := hK.completeSpace_coe
  let L' := L.codRestrict K (fun x => subset_closure
    (show L x ∈ LinearMap.range L from ⟨x, rfl⟩))
  let J : X →L[ℂ] K := L'.mkContinuous C hL
  have hden : DenseRange J := by
    intro y
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp
      (show (y : V) ∈ closure (LinearMap.range L : Set V) from y.property) ε hε
    obtain ⟨x, rfl⟩ := hv
    exact ⟨J x, ⟨x, rfl⟩, hdist⟩
  have hc : Continuous J := J.continuous
  letI : TopologicalSpace.SeparableSpace K := by
    first | exact hden.separableSpace hc | exact hc.separableSpace hden | exact?
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, J, hden,
    anchor, liftBound⟩
```
