```lean
private def TransferWord : ℕ → Type
  | 0 => Unit
  | n + 1 => ℕ × TransferWord n

private def wordWeight (d : ℕ → ℝ) : (n : ℕ) → TransferWord n → ℝ
  | 0, _ => 1
  | n + 1, w => d w.1 * wordWeight d n w.2

private theorem wordWeight_nonneg (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∀ n (w : TransferWord n), 0 ≤ wordWeight d n w := by
  intro n
  induction n with
  | zero => intro w; exact zero_le_one
  | succ n ih => intro w; exact mul_nonneg (hd w.1) (ih w.2)

private theorem wordWeight_level (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hs : Summable d) : ∀ n, Summable (wordWeight d n) ∧
      ∑' w, wordWeight d n w = (∑' i, d i) ^ n := by
  intro n
  induction n with
  | zero =>
    change Summable (fun _ : Unit => (1 : ℝ)) ∧
      (∑' _ : Unit, (1 : ℝ)) = (∑' i, d i) ^ 0
    rw [pow_zero]
    exact ⟨(hasSum_unique _).summable, (hasSum_unique _).tsum_eq⟩
  | succ n ih =>
    have h := hs.mul_of_nonneg ih.1 hd (wordWeight_nonneg d hd n)
    refine ⟨h, ?_⟩
    change (∑' p : ℕ × TransferWord n, d p.1 * wordWeight d n p.2) = _
    rw [h.tsum_prod]
    simp only [tsum_mul_left, ih.2, tsum_mul_right, pow_succ']

private def wordObservable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (U : X →L[ℂ] E)
    (D : ℕ → X →L[ℂ] X) : (n : ℕ) → TransferWord n → X →L[ℂ] E
  | 0, _ => U
  | n + 1, w => (wordObservable U D n w.2).comp (D w.1)

theorem normalized_word_observables
    {X E : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (U : X →L[ℂ] E)
    (D : ℕ → X →L[ℂ] X) (hs : Summable (fun i => ‖D i‖ ^ 2))
    (hr : ∑' i, ‖D i‖ ^ 2 < 1) :
    ∃ (I : Type) (e : I) (push : ℕ → I → I) (C : I → X →L[ℂ] E),
      C e = U ∧ (∀ i, Function.Injective (push i)) ∧
      (∀ i w, C (push i w) = (C w).comp (D i)) ∧
      Summable (fun w => ‖C w‖ ^ 2) := by
  let d (i : ℕ) := ‖D i‖ ^ 2
  have hd (i : ℕ) : 0 ≤ d i := sq_nonneg _
  let I := Sigma TransferWord
  let push (i : ℕ) (w : I) : I := ⟨w.1 + 1, i, w.2⟩
  let pop (w : I) : I := match w with
    | ⟨0, _⟩ => ⟨0, ()⟩
    | ⟨n + 1, p⟩ => ⟨n, p.2⟩
  let C (w : I) := wordObservable U D w.1 w.2
  refine ⟨I, ⟨0, ()⟩, push, C, rfl, fun i => ?_, fun _ _ => rfl, ?_⟩
  · exact (show Function.LeftInverse pop (push i) from fun ⟨_, _⟩ => rfl).injective
  · have hsum : Summable (fun w : I => wordWeight d w.1 w.2) := by
      apply (summable_sigma_of_nonneg (fun w => wordWeight_nonneg d hd w.1 w.2)).mpr
      refine ⟨fun n => (wordWeight_level d hd hs n).1, ?_⟩
      simp only [(wordWeight_level d hd hs _).2]
      exact (hasSum_geometric_of_lt_one (tsum_nonneg hd) hr).summable
    have hb (n : ℕ) : ∀ w : TransferWord n,
        ‖wordObservable U D n w‖ ^ 2 ≤ ‖U‖ ^ 2 * wordWeight d n w := by
      induction n with
      | zero => intro w; simp [wordObservable, wordWeight]
      | succ n ih =>
        intro w
        calc
          _ ≤ (‖wordObservable U D n w.2‖ * ‖D w.1‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) 2
          _ = ‖wordObservable U D n w.2‖ ^ 2 * d w.1 := mul_pow ..
          _ ≤ (‖U‖ ^ 2 * wordWeight d n w.2) * d w.1 :=
            mul_le_mul_of_nonneg_right (ih _) (hd _)
          _ = _ := by change _ = ‖U‖ ^ 2 * (d w.1 * wordWeight d n w.2); ring
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun w => hb w.1 w.2)
      (hsum.mul_left (‖U‖ ^ 2))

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
    exact le_of_pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (by decide : (2 : ℕ) ≠ 0) hsq
  exact ⟨L.mkContinuous _ hb, fun _ _ => rfl⟩
```
