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
    change Summable (fun _ : Unit => (1 : ℝ)) ∧ _ = _
    exact ⟨(hasSum_unique _).summable, by simpa using
      (hasSum_unique (fun _ : Unit => (1 : ℝ))).tsum_eq⟩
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
```
