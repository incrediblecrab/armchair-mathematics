import Mathlib

namespace Problem

noncomputable def linePolynomial {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) p

def IsHyperbolic {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Prop :=
  (∃ d : ℕ, p.IsHomogeneous d) ∧ MvPolynomial.eval e p ≠ 0 ∧
    ∀ (x : ι → ℝ) (t : ℂ), Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0

def hyperbolicityCone {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∀ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0 ∧ 0 ≤ t.re}

def IsSpectrahedral {ι : Type} [Fintype ι] (K : Set (ι → ℝ)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ A : ι → Matrix (Fin N) (Fin N) ℝ, (∀ i, (A i).IsSymm) ∧
    K = {x : ι → ℝ | (∑ i, x i • A i).PosSemidef}

def P : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (e : ι → ℝ),
    IsHyperbolic p e → IsSpectrahedral (hyperbolicityCone p e)


open scoped ComplexConjugate

def PolarBound (p : Polynomial ℂ) (d : ℕ) : Prop :=
  ∀ z : ℂ, 0 < z.im →
    ‖(d : ℂ) * p.eval z + (conj z - z) * p.derivative.eval z‖ ≤
      (d : ℝ) * ‖p.eval z‖

theorem polarBound_C (c : ℂ) (d : ℕ) : PolarBound (Polynomial.C c) d := by
  intro z hz
  simp [norm_mul]

theorem polarBound_X_sub_C (r : ℂ) (hr : r.im ≤ 0) :
    PolarBound (Polynomial.X - Polynomial.C r) 1 := by
  intro z hz
  have he : z - r + (conj z - z) = conj z - r := by ring
  simp only [Nat.cast_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
    Polynomial.eval_one, mul_one, one_mul, he]
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hz.le hr]

theorem PolarBound.mul {p q : Polynomial ℂ} {m n : ℕ}
    (hp : PolarBound p m) (hq : PolarBound q n) : PolarBound (p * q) (m + n) := by
  intro z hz
  let a := (m : ℂ) * p.eval z + (conj z - z) * p.derivative.eval z
  let b := (n : ℂ) * q.eval z + (conj z - z) * q.derivative.eval z
  have he :
      ((m + n : ℕ) : ℂ) * (p * q).eval z + (conj z - z) * (p * q).derivative.eval z =
        a * q.eval z + p.eval z * b := by
    simp only [a, b, Nat.cast_add, Polynomial.eval_mul, Polynomial.derivative_mul,
      Polynomial.eval_add]
    ring
  rw [he]
  calc
    _ ≤ ‖a * q.eval z‖ + ‖p.eval z * b‖ := norm_add_le _ _
    _ = ‖a‖ * ‖q.eval z‖ + ‖p.eval z‖ * ‖b‖ := by simp only [norm_mul]
    _ ≤ ((m : ℝ) * ‖p.eval z‖) * ‖q.eval z‖ +
        ‖p.eval z‖ * ((n : ℝ) * ‖q.eval z‖) :=
      add_le_add (mul_le_mul_of_nonneg_right (hp z hz) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hq z hz) (norm_nonneg _))
    _ = _ := by rw [Nat.cast_add, Polynomial.eval_mul, norm_mul]; ring

theorem polarBound_prod (s : Multiset ℂ) (hs : ∀ r ∈ s, r.im ≤ 0) :
    PolarBound ((s.map (fun r => Polynomial.X - Polynomial.C r)).prod) s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [PolarBound]
  | cons r s ih =>
    have h := (polarBound_X_sub_C r (hs r (by simp))).mul
      (ih (fun u hu => hs u (Multiset.mem_cons_of_mem hu)))
    simpa [Nat.add_comm] using h

theorem polarSplit_ne_zero {p : Polynomial ℂ} {d : ℕ} (hd : 0 < d)
    (hb : PolarBound p d) (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (hp : p.eval z ≠ 0) :
    (d : ℂ) * p.eval z + (w - z) * p.derivative.eval z ≠ 0 := by
  intro hh
  have hid : (conj z - w) * ((d : ℂ) * p.eval z) =
      (z - w) * ((d : ℂ) * p.eval z + (conj z - z) * p.derivative.eval z) := by
    linear_combination (conj z - z) * hh
  have hdist : ‖z - w‖ < ‖conj z - w‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_lt_sqrt (Complex.normSq_nonneg _)
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]
    nlinarith [mul_pos hz hw]
  have hid' := congrArg (fun v : ℂ => ‖v‖) hid
  simp only [norm_mul, Complex.norm_natCast] at hid'
  have hle := mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg (z - w))
  have hlt := mul_lt_mul_of_pos_right hdist
    (mul_pos (show 0 < (d : ℝ) by exact_mod_cast hd) (norm_pos_iff.mpr hp))
  linarith

#check IsAlgClosed.splits
#check Polynomial.Splits.eq_prod_roots
#check Polynomial.card_roots'
#check Polynomial.isRoot_of_mem_roots



end Problem
