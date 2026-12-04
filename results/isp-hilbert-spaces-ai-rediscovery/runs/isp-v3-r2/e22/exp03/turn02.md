```lean
namespace PencilSeq

abbrev X (H : Type*) [NormedAddCommGroup H] : Type _ :=
  ↥(lp (fun _ : ℕ => H) 2)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem squares (f : X H) :
    HasSum (fun n : ℕ => ‖f n‖ ^ 2) (‖f‖ ^ 2) := by
  convert lp.hasSum_norm (p := 2) (by norm_num) f using 1 <;> norm_num

theorem power_bound (T : H →L[ℂ] H) (k : ℕ) (v : H) :
    ‖(T ^ k) v‖ ≤ ‖T‖ ^ k * ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖(T ^ (k+1)) v‖ = ‖T ((T ^ k) v)‖ := by rw [pow_succ']; rfl
      _ ≤ ‖T‖ * ‖(T ^ k) v‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (‖T‖ ^ k * ‖v‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = _ := by rw [pow_succ' ‖T‖]; ring

theorem power_sq_bound (T : H →L[ℂ] H) (k : ℕ) (v : H) :
    ‖(T ^ k) v‖ ^ 2 ≤ (‖T‖ ^ k) ^ 2 * ‖v‖ ^ 2 := by
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (power_bound T k v) 2

noncomputable def piece (T : H →L[ℂ] H) (f : X H) (k b : ℕ) : X H :=
  ⟨fun n => (T ^ k) (f (n+b)), by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
    have hs := (summable_nat_add_iff b).2 (squares f).summable
    have h : Summable (fun n : ℕ => ‖(T ^ k) (f (n+b))‖ ^ 2) := by
      apply (hs.mul_left ((‖T‖ ^ k) ^ 2)).of_norm_bounded
      intro n
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] using
        power_sq_bound T k (f (n+b))
    convert h using 1 <;> norm_num⟩

theorem norm_piece (T : H →L[ℂ] H) (f : X H) (k b : ℕ) :
    ‖piece T f k b‖ ≤ ‖T‖ ^ k * ‖f‖ := by
  have h := Summable.tsum_le_tsum_of_inj
    (f := fun n : ℕ => ‖(piece T f k b) n‖ ^ 2)
    (g := fun n : ℕ => (‖T‖ ^ k) ^ 2 * ‖f n‖ ^ 2)
    (fun n : ℕ => n+b) (fun _ _ h => Nat.add_right_cancel h)
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun n => power_sq_bound T k (f (n+b)))
    (squares _).summable ((squares f).summable.mul_left _)
  rw [(squares _).tsum_eq, tsum_mul_left, (squares f).tsum_eq, ← mul_pow] at h
  nlinarith [mul_nonneg (pow_nonneg (norm_nonneg T) k) (norm_nonneg f)]

variable [CompleteSpace H]

theorem summable_pieces (T : H →L[ℂ] H) (hT : ‖T‖ < 1) (f : X H) (b : ℕ → ℕ) :
    Summable fun k => piece T f k (b k) := by
  exact (((hasSum_geometric_of_lt_one (norm_nonneg T) hT).summable).mul_right ‖f‖
    ).of_norm_bounded (fun k => norm_piece T f k (b k))

noncomputable def quotientSeq (T : H →L[ℂ] H) (f : X H) : X H :=
  ∑' k : ℕ, piece T f k (k+1)

theorem norm_quotientSeq (T : H →L[ℂ] H) (hT : ‖T‖ < 1) (f : X H) :
    ‖quotientSeq T f‖ ≤ ‖f‖ / (1 - ‖T‖) := by
  have hg := (hasSum_geometric_of_lt_one (norm_nonneg T) hT).mul_right ‖f‖
  calc
    ‖quotientSeq T f‖ ≤ ∑' k : ℕ, ‖T‖ ^ k * ‖f‖ :=
      norm_tsum_le_of_le hg.summable (fun k => norm_piece T f k (k+1))
    _ = _ := by rw [hg.tsum_eq, div_eq_inv_mul]

#check ContinuousLinearMap.hasSum
#check ContinuousLinearMap.map_tsum
#check Summable.tsum_eq_zero_add
#check Summable.sum_add_tsum_nat_add
#check lp.singleContinuousLinearMap
#check LinearMap.mkContinuous
end PencilSeq
```
