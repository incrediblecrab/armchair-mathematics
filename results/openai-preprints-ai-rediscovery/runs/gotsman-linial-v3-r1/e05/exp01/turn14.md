```lean
def scHitBound : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, _+1 => 1
  | _+1, 0 => 0
  | m+1, r+1 => scHitBound m r + scHitBound m (r+2)

noncomputable def scAtoms : List ℝ → ℝ → ℕ
  | [], t => if t = 0 then 1 else 0
  | a :: l, t => scAtoms l t + scAtoms l (t-a)

noncomputable def scWeight : (l : List ℝ) → Cube l.length → ℝ
  | [], _ => 0
  | a :: l, x => (if x 0 then a else 0) + scWeight l (fun i => x i.succ)

theorem scAtoms_count (l : List ℝ) (t : ℝ) :
    scAtoms l t = ∑ x : Cube l.length, if scWeight l x = t then (1 : ℕ) else 0 := by
  classical
  induction l generalizing t with
  | nil => by_cases h : t = 0 <;> simp_all [scWeight, scAtoms, eq_comm]
  | cons a l ih =>
    let F : Cube (l.length+1) → ℕ := fun x => if scWeight (a::l) x = t then 1 else 0
    change scAtoms l t + scAtoms l (t-a) = ∑ x, F x
    apply Eq.trans ?_ ((blockSplitCube l.length).sum_comp F)
    rw [ih t, ih (t-a), Fintype.sum_prod_type, Fintype.sum_bool]
    have h (z : ℝ) : a + z = t ↔ z = t-a := by constructor <;> intro hz <;> linarith
    simp only [F, blockSplitCube, Equiv.coe_fn_mk, scWeight, Fin.cons_zero,
      Fin.cons_succ, Bool.false_eq_true, ite_false, ite_true, zero_add, h]
    omega

-- On nine independent coordinates with m live coefficients, the
-- nonzero density is at least (193/256) * m/9, including m = 0.
theorem scNineAffineProfile (m : ℕ) (hm : m ≤ 9) :
    193 * m * 2^m ≤ 9 * 256 * (2^m - scHitBound m 1) := by
  interval_cases m <;> decide

theorem scNineIndependentImpossible {Y : Type*} [Fintype Y]
    (m : Y → ℕ) (w : Y → ℝ) (H : ℝ) (hH : 0 < H)
    (hm : ∀ y, m y ≤ 9)
    (hnz : ∀ y, ((2^(m y) - scHitBound (m y) 1 : ℕ) : ℝ) ≤
      (2 : ℝ)^(m y) * w y)
    (hder : 9*H ≤ ∑ y, (m y : ℝ)) (hsparse : ∑ y, w y ≤ (3/4)*H) : False := by
  have hp (y : Y) : 193 * (m y : ℝ) ≤ (9*256) * w y := by
    have h : (193 : ℝ) * (m y : ℝ) * (2 : ℝ)^(m y) ≤
        (9*256 : ℝ) * ((2^(m y) - scHitBound (m y) 1 : ℕ) : ℝ) := by
      exact_mod_cast scNineAffineProfile (m y) (hm y)
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2 : ℝ)^(m y))).mp
    linarith only [h, hnz y]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hp y)
  simp only [← Finset.mul_sum] at h
  linarith only [h, hder, hsparse, hH]
```
