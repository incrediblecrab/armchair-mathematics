```lean
open scoped BigOperators

def bdLiftCoeff : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | i + 1, j + 1 => (i+j).choose i

theorem bd_lift_local_recurrence (i j : ℕ) :
    bdLiftCoeff (i+1) (j+1) =
      bdLiftCoeff i (j+1) + bdLiftCoeff (i+1) j +
        (if i = 0 ∧ j = 0 then 1 else 0) := by
  cases i with
  | zero => cases j <;> simp [bdLiftCoeff]
  | succ i =>
    cases j with
    | zero => simp [bdLiftCoeff]
    | succ j =>
      change (i.succ + j.succ).choose i.succ =
        (i + j.succ).choose i + (i.succ + j).choose i.succ +
          (if i.succ = 0 ∧ j.succ = 0 then 1 else 0)
      rw [if_neg (show ¬ (i.succ = 0 ∧ j.succ = 0) by omega), Nat.add_zero,
        show i.succ + j.succ = (i+j.succ).succ by omega,
        show i.succ + j = i+j.succ by omega]
      first
      | exact Nat.choose_succ_succ _ _
      | simpa only [Nat.add_comm] using Nat.choose_succ_succ (i+j.succ) i

def bdLocalMu : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | _ + 2 => 0

theorem bd_lift_signed_identity (i j : ℕ) :
    (bdLiftCoeff i j : ℤ) -
      (if i = 0 then 0 else (bdLiftCoeff (i-1) j : ℤ)) -
      (if j = 0 then 0 else (bdLiftCoeff i (j-1) : ℤ)) =
        bdLocalMu i * bdLocalMu j := by
  cases i with
  | zero =>
    cases j with
    | zero => decide
    | succ j => cases j <;> simp [bdLiftCoeff, bdLocalMu]
  | succ i =>
    cases j with
    | zero => cases i <;> simp [bdLiftCoeff, bdLocalMu]
    | succ j =>
      have hh := congrArg (fun n : ℕ => (n : ℤ)) (bd_lift_local_recurrence i j)
      simp only [Nat.cast_add, apply_ite (fun n : ℕ => (n : ℤ)), Nat.cast_one,
        Nat.cast_zero] at hh
      cases i <;> cases j <;> simp [bdLocalMu] at hh ⊢ <;> linarith only [hh]

theorem bd_lift_generating_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x+y < 1) :
    HasSum (fun k : ℕ => ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℝ) * x^(i+1) * y^(k-i+1))
      ((1-x)*(1-y)/(1-x-y)-1) := by
  have hc (k : ℕ) : (∑ i ∈ Finset.range (k+1),
      (k.choose i : ℝ) * x^(i+1) * y^(k-i+1)) = (x*y)*(x+y)^k := by
    rw [add_pow x y k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_succ]
    ring
  have hd : 1-(x+y) ≠ 0 := (sub_pos.mpr hxy).ne'
  have he : (1-x)*(1-y)/(1-x-y)-1 = (x*y)*(1-(x+y))⁻¹ := by
    rw [show 1-x-y = 1-(x+y) by ring]
    field_simp [hd] <;> ring
  simp_rw [hc]
  rw [he]
  exact (hasSum_geometric_of_lt_one (add_nonneg hx hy) hxy).mul_left (x*y)

theorem bd_lift_complex_error {x y : ℂ} (h : ‖x‖ + ‖y‖ < 1) :
    1-x-y ≠ 0 ∧
      ‖(1-x)*(1-y)/(1-x-y)-1‖ ≤ ‖x‖*‖y‖/(1-(‖x‖+‖y‖)) := by
  have ht := norm_add_le (1-x-y) (x+y)
  rw [show 1-x-y+(x+y) = 1 by ring, norm_one] at ht
  have hl : 1-(‖x‖+‖y‖) ≤ ‖1-x-y‖ := by linarith only [ht, norm_add_le x y]
  have hd := norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr h) hl)
  refine ⟨hd, ?_⟩
  rw [show (1-x)*(1-y)/(1-x-y)-1 = x*y/(1-x-y) by field_simp [hd] <;> ring,
    norm_div, norm_mul]
  exact div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (sub_pos.mpr h) hl

theorem bd_lift_product_budget {ι : Type*} (S : Finset ι) (x y : ι → ℝ)
    {r : ℝ} (hr : r < 1) (hx : ∀ p ∈ S, 0 ≤ x p) (hy : ∀ p ∈ S, 0 ≤ y p)
    (hxy : ∀ p ∈ S, x p + y p ≤ r) :
    (∏ p ∈ S, ((1-x p)*(1-y p)/(1-x p-y p))) ≤
      Real.exp (∑ p ∈ S, x p*y p/(1-r)) := by
  classical
  let F (p : ι) := (1-x p)*(1-y p)/(1-x p-y p)
  let A (p : ι) := x p*y p/(1-r)
  have hpoint (p : ι) (hp : p ∈ S) : 0 ≤ F p ∧ F p ≤ Real.exp (A p) := by
    have hd : 0 < 1-x p-y p := by linarith only [hxy p hp, hr]
    have he : F p = 1 + x p*y p/(1-x p-y p) := by
      dsimp [F]
      field_simp [hd.ne'] <;> ring
    rw [he]
    have hprod := mul_nonneg (hx p hp) (hy p hp)
    refine ⟨add_nonneg zero_le_one (div_nonneg hprod hd.le), ?_⟩
    have hb : x p*y p/(1-x p-y p) ≤ A p :=
      div_le_div_of_nonneg_left hprod (sub_pos.mpr hr) (by linarith only [hxy p hp])
    linarith only [hb, Real.add_one_le_exp (A p)]
  have H (T : Finset ι) (hT : T ⊆ S) :
      (∏ p ∈ T, F p) ≤ Real.exp (∑ p ∈ T, A p) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hnot ih =>
      have hp := hpoint p (hT (Finset.mem_insert_self _ _))
      have hTS : T ⊆ S := fun _ hq => hT (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hnot, Finset.sum_insert hnot, Real.exp_add]
      exact (mul_le_mul_of_nonneg_left (ih hTS) hp.1).trans
        (mul_le_mul_of_nonneg_right hp.2 (Real.exp_pos _).le)
  exact H S (Finset.Subset.refl _)
```
