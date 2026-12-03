```lean
namespace MixedPruning

variable {I : Type} [Fintype I]

def act (A : I → I → ℚ) (x : I → ℚ) (i : I) : ℚ :=
  ∑ j, A i j * x j

def NoBad (A : I → I → ℚ) : Prop :=
  ¬ ∃ x : I → ℚ, (∀ i, 0 < x i) ∧ ∀ i, 0 < act A x i

theorem single_tail_test {N : I → I → ℚ} {v : I} {w z : I → ℚ}
    (hN : NoBad N) (hw : ∀ i, 0 < w i)
    (hwN : ∀ i, i ≠ v → 0 < act N w i)
    (hz : ∀ i, 0 ≤ z i)
    (hzN : ∀ i, i ≠ v → 0 ≤ act N z i) :
    act N z v ≤ 0 := by
  classical
  by_contra! h
  let c := act N z v
  let d := |act N w v| + 1
  have hc : 0 < c := h
  have hd : 0 < d := by dsimp [d]; positivity
  have hdv : 0 < act N w v + d := by
    dsimp [d]
    linarith [neg_abs_le (act N w v)]
  let x : I → ℚ := fun i => c * w i + d * z i
  have eval_x (i : I) : act N x i = c * act N w i + d * act N z i := by
    simp only [act, x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
  apply hN
  refine ⟨x, fun i => add_pos_of_pos_of_nonneg (mul_pos hc (hw i))
    (mul_nonneg hd.le (hz i)), ?_⟩
  intro i
  by_cases hi : i = v
  · subst i
    calc
      0 < c * (act N w v + d) := mul_pos hc hdv
      _ = act N x v := by rw [eval_x]; dsimp [c]; ring
  · rw [eval_x]
    exact add_pos_of_pos_of_nonneg (mul_pos hc (hwN i hi))
      (mul_nonneg hd.le (hzN i hi))

theorem one_tail_mixed {M N D B : I → I → ℚ} {v : I} {w β : I → ℚ}
    (hMB : ∀ (t : I → ℚ) i, act M (act B t) i = t i)
    (hD : ∀ i j, D i j = M i j - N i j)
    (hout : ∀ i, i ≠ v → ∀ j, D i j ≤ 0)
    (hw : ∀ i, 0 < w i) (hMw : ∀ i, 0 < act M w i)
    (hN : NoBad N) (hβ : ∀ i, 0 ≤ β i)
    (hcut : ∀ i, β i ≤ act B (act D β) i) :
    act D β v ≤ act D (act B (act D β)) v := by
  classical
  let z := act B (act D β)
  have diff (t : I → ℚ) (i : I) :
      act D t i = act M t i - act N t i := by
    simp only [act, hD, sub_mul, Finset.sum_sub_distrib]
  have nz (i : I) : act N z i = act D β i - act D z i := by
    have h := hMB (act D β) i
    change act M z i = act D β i at h
    linarith [diff z i]
  have dw (i : I) (hi : i ≠ v) : act D w i ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    exact mul_nonpos_of_nonpos_of_nonneg (hout i hi j) (hw j).le
  have dz (i : I) (hi : i ≠ v) : act D z i ≤ act D β i := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonpos_left (hcut j) (hout i hi j)
  have ht := single_tail_test (N := N) (v := v) (w := w) (z := z) hN hw
    (fun i hi => by linarith [diff w i, dw i hi, hMw i])
    (fun i => (hβ i).trans (hcut i))
    (fun i hi => by rw [nz]; exact sub_nonneg.mpr (dz i hi))
  change act D β v ≤ act D z v
  linarith [nz v]

theorem single_arc_mixed [DecidableEq I] {M N D B : I → I → ℚ}
    {v u : I} {w : I → ℚ}
    (hMB : ∀ (t : I → ℚ) i, act M (act B t) i = t i)
    (hD : ∀ i j, D i j = M i j - N i j)
    (hout : ∀ i, i ≠ v → ∀ j, D i j ≤ 0)
    (hw : ∀ i, 0 < w i) (hMw : ∀ i, 0 < act M w i)
    (hN : NoBad N)
    (hcut : ∀ i, (if i = u then (1 : ℚ) else 0) ≤ act B (fun k => D k u) i) :
    D v u ≤ act D (act B (fun k => D k u)) v := by
  let e : I → ℚ := fun j => if j = u then 1 else 0
  have he (j : I) : 0 ≤ e j := by dsimp [e]; split <;> norm_num
  have hDe : act D e = fun k => D k u := by
    funext k
    simp [act, e, mul_ite]
  have hcut' (i : I) : e i ≤ act B (act D e) i := by
    rw [hDe]
    exact hcut i
  simpa only [hDe] using
    (one_tail_mixed hMB hD hout hw hMw hN he hcut')

end MixedPruning
```
