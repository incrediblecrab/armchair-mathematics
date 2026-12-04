```lean
namespace PencilSeq

abbrev X (H : Type*) [NormedAddCommGroup H] : Type _ :=
  ↥(lp (fun _ : ℕ => H) 2)

variable {H : Type*} [NormedAddCommGroup H]

theorem squares (f : X H) :
    HasSum (fun n : ℕ => ‖f n‖ ^ 2) (‖f‖ ^ 2) := by
  convert lp.hasSum_norm (p := 2) (by norm_num) f using 1 <;> norm_num

variable [NormedSpace ℂ H]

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
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖(T ^ k) (f (n+b))‖)]
      exact power_sq_bound T k (f (n+b))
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
  have hb (k : ℕ) := norm_piece T f k (k+1)
  have hn : Summable (fun k : ℕ => ‖piece T f k (k+1)‖) :=
    hg.summable.of_norm_bounded (fun k => by simpa using hb k)
  calc
    ‖quotientSeq T f‖ ≤ ∑' k : ℕ, ‖piece T f k (k+1)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ _ := by
      rw [div_eq_inv_mul, ← hg.tsum_eq]
      exact hn.tsum_le_tsum hb hg.summable

noncomputable def tail (T : H →L[ℂ] H) (f : X H) (b : ℕ) : H :=
  ∑' k : ℕ, (T ^ k) (f (k+b))

theorem summable_tail (T : H →L[ℂ] H) (hT : ‖T‖ < 1) (f : X H) (b : ℕ) :
    Summable fun k : ℕ => (T ^ k) (f (k+b)) := by
  apply ((hasSum_geometric_of_lt_one (norm_nonneg T) hT).summable.mul_right ‖f‖).of_norm_bounded
  intro k
  exact (power_bound T k _).trans (mul_le_mul_of_nonneg_left
    (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) f _)
    (pow_nonneg (norm_nonneg T) _))

theorem tail_step (T : H →L[ℂ] H) (hT : ‖T‖ < 1) (f : X H) (b : ℕ) :
    tail T f b = f b + T (tail T f (b+1)) := by
  have h (k : ℕ) : (T ^ (k+1)) (f (k+1+b)) = T ((T ^ k) (f (k+(b+1)))) := by
    rw [pow_succ', show k+1+b = k+(b+1) by omega]
    rfl
  unfold tail
  rw [(summable_tail T hT f b).tsum_eq_zero_add, T.map_tsum (summable_tail T hT f (b+1))]
  simp [h]

theorem quotientSeq_coord (T : H →L[ℂ] H) (hT : ‖T‖ < 1) (f : X H) (n : ℕ) :
    quotientSeq T f n = tail T f (n+1) := by
  let ev := lp.evalCLM ℂ (fun _ : ℕ => H) 2 n
  change ev (∑' k : ℕ, piece T f k (k+1)) = _
  rw [ev.map_tsum (summable_pieces T hT f (fun k => k+1))]
  apply tsum_congr
  intro k
  change (T ^ k) (f (n+(k+1))) = (T ^ k) (f (k+(n+1)))
  rw [show n+(k+1) = k+(n+1) by omega]

theorem kernel_iff_pencil (T : H →L[ℂ] H) (hT : ‖T‖ < 1) (f : X H) :
    tail T f 0 = 0 ↔
      ∃ g : X H, f 0 = -T (g 0) ∧ ∀ n : ℕ, f (n+1) = g n - T (g (n+1)) := by
  constructor
  · intro h
    refine ⟨quotientSeq T f, ?_, fun n => ?_⟩
    · rw [quotientSeq_coord T hT]
      have hzero := tail_step T hT f 0
      rw [h] at hzero
      exact eq_neg_of_add_eq_zero_left hzero.symm
    · rw [quotientSeq_coord T hT, quotientSeq_coord T hT]
      rw [tail_step T hT f (n+1), add_sub_cancel_right]
  · rintro ⟨g, hzero, hs⟩
    have hg : Summable fun k : ℕ => (T ^ k) (g k) := by
      simpa using summable_tail T hT g 0
    have hg' := (summable_nat_add_iff 1).2 hg
    have ht : tail T f 1 = g 0 := by
      calc
        tail T f 1 = ∑' k : ℕ, ((T ^ k) (g k) - (T ^ (k+1)) (g (k+1))) := by
          apply tsum_congr
          intro k
          rw [hs k, map_sub, pow_succ] <;> rfl
        _ = _ := by rw [hg.tsum_sub hg', hg.tsum_eq_zero_add]; simp
    rw [tail_step T hT f 0, hzero, show 0+1 = 1 by rfl, ht, neg_add_cancel]

end PencilSeq
```
