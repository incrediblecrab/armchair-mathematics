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


namespace Polarization

open scoped ComplexConjugate

def PolarBound (p : Polynomial ℂ) (d : ℕ) : Prop :=
  ∀ z : ℂ, 0 < z.im →
    ‖(d : ℂ) * p.eval z + (conj z - z) * p.derivative.eval z‖ ≤
      (d : ℝ) * ‖p.eval z‖

theorem polarBound_C (c : ℂ) (d : ℕ) : PolarBound (Polynomial.C c) d := by
  intro z hz
  simp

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

def UpperNonvanishing (p : Polynomial ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0

theorem polarBound_of_upper {p : Polynomial ℂ} {d : ℕ}
    (hd : p.natDegree ≤ d) (hp : UpperNonvanishing p) : PolarBound p d := by
  have hr (r : ℂ) (hr : r ∈ p.roots) : r.im ≤ 0 := by
    by_contra! h
    exact hp r h (Polynomial.isRoot_of_mem_roots hr)
  have hc := (Polynomial.card_roots' p).trans hd
  have hb := (polarBound_C p.leadingCoeff (d - p.roots.card)).mul
    (polarBound_prod p.roots hr)
  rw [Nat.sub_add_cancel hc, ← (IsAlgClosed.splits p).eq_prod_roots] at hb
  exact hb

noncomputable def polarStep (p : Polynomial ℂ) (d : ℕ) (w : ℂ) : Polynomial ℂ :=
  Polynomial.C (d : ℂ)⁻¹ *
    (Polynomial.C (d : ℂ) * p + (Polynomial.C w - Polynomial.X) * p.derivative)

theorem polarStep_upper (p : Polynomial ℂ) (d : ℕ) (w : ℂ)
    (hd : 0 < d) (hdeg : p.natDegree ≤ d) (hp : UpperNonvanishing p)
    (hw : 0 < w.im) : UpperNonvanishing (polarStep p d w) := by
  intro z hz
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  simpa only [polarStep, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X] using
    mul_ne_zero (inv_ne_zero hd')
      (polarSplit_ne_zero hd (polarBound_of_upper hdeg hp) z w hz hw (hp z hz))

theorem polarStep_diagonal (p : Polynomial ℂ) (d : ℕ) (w : ℂ) (hd : 0 < d) :
    (polarStep p d w).eval w = p.eval w := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  simp [polarStep, ← mul_assoc, hd']

theorem polarStep_degree (p : Polynomial ℂ) (d : ℕ) (w : ℂ)
    (hd : p.natDegree ≤ d + 1) : (polarStep p (d + 1) w).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have he : p.coeff (n + 1 + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  by_cases hn : n = d
  · subst n
    simp [polarStep, sub_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative, he] <;> ring
  · have he' : p.coeff (n + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [polarStep, sub_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative, he, he']

noncomputable def polarEval (z : ℂ) : List ℂ → Polynomial ℂ → ℂ
  | [], p => p.eval z
  | w :: ws, p => polarEval z ws (polarStep p (ws.length + 2) w)

theorem polarEval_upper (z : ℂ) (hz : 0 < z.im) (ws : List ℂ) :
    ∀ p : Polynomial ℂ, p.natDegree ≤ ws.length + 1 →
      (∀ w ∈ ws, 0 < w.im) → UpperNonvanishing p → polarEval z ws p ≠ 0 := by
  induction ws with
  | nil => intro p hd hw hp; exact hp z hz
  | cons w ws ih =>
    intro p hd hw hp
    exact ih _ (polarStep_degree p (ws.length + 1) w hd)
      (fun a ha => hw a (List.mem_cons_of_mem _ ha))
      (polarStep_upper p (ws.length + 2) w (by omega) hd hp (hw w (by simp)))

theorem polarEval_diagonal (z : ℂ) (n : ℕ) (p : Polynomial ℂ) :
    polarEval z (List.replicate n z) p = p.eval z := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, polarEval, ih]
    exact polarStep_diagonal _ _ _ (by omega)

end Polarization



end Problem
