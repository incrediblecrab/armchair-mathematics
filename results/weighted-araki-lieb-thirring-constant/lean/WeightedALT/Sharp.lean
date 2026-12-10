import Mathlib

/-!
# No constant below G² = (a + b)²/(4ab) works

For `ρ = [[p, q], [q, p]]` with `p = (a + b)/2`, `q = (a − b)/2`, whose eigenvalues are `a` (on
`(1, 1)`) and `b` (on `(1, −1)`), and every `c < (a + b)²/(4ab)`, there are positive semidefinite
`A`, `C` in `M₂(ℂ)` with `c · Tr(ρ C²A·AC²) < Tr(ρ (CAC)²)` (`sharp`). With `B = C²` this is the
inequality of `WeightedALT.weighted_ALT` with the constant `c`, which therefore fails. The density
is fixed before `c`; only `A` and `C` depend on it. The family is the one of the proof of
Proposition 5.53 of arXiv:2610.34388v1: `C = diag(t, 1)`, `A = u uᵀ` with `u = (p, −q t²)`, and
`t → 0`.

`sharp_loewner` is the same with `ρ` constrained only by `b ≤ ρ ≤ a` in the Loewner order (the
hypotheses of `WeightedALT.core`).
-/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace WeightedALT

/-- `u uᵀ` for a real vector `u = (x, y)` is positive semidefinite. -/
lemma psd_rank_one (x y : ℝ) :
    (!![((x * x : ℝ) : ℂ), ((x * y : ℝ) : ℂ); ((x * y : ℝ) : ℂ), ((y * y : ℝ) : ℂ)] :
      Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  have h : (!![((x * x : ℝ) : ℂ), ((x * y : ℝ) : ℂ); ((x * y : ℝ) : ℂ), ((y * y : ℝ) : ℂ)] :
      Matrix (Fin 2) (Fin 2) ℂ)
      = (!![(x : ℂ), (y : ℂ); 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![(x : ℂ), (y : ℂ); 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> (try ring)
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- `diag(x², y²)` is positive semidefinite. -/
lemma psd_diag (x y : ℝ) :
    (!![((x * x : ℝ) : ℂ), 0; 0, ((y * y : ℝ) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  have h : (!![((x * x : ℝ) : ℂ), 0; 0, ((y * y : ℝ) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)
      = (!![(x : ℂ), 0; 0, (y : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![(x : ℂ), 0; 0, (y : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> (try ring)
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- The value of `Tr(ρ (CAC)²)` on the family. -/
noncomputable def Lp (p q t : ℝ) : ℝ :=
  t ^ 4 * p * (p ^ 2 + q ^ 2 * t ^ 2) * (p ^ 2 - 2 * q ^ 2 * t + q ^ 2 * t ^ 2)

/-- The value of `Tr(ρ C²A·AC²)` on the family. -/
noncomputable def Rp (p q t : ℝ) : ℝ :=
  t ^ 4 * p * (p ^ 2 + q ^ 2 * t ^ 4) * (p ^ 2 - q ^ 2)

/-- The family, with its positivity facts and the two traces in closed form
(`p = b + σ²`, `q = σ²`, `t = r²`, so that the extreme eigenvalues of `ρ` are `b` and `b + 2σ²`). -/
lemma sharp_loewner_aux (b σ r : ℝ) :
    ∃ ρ A C : Matrix (Fin 2) (Fin 2) ℂ, A.PosSemidef ∧ C.PosSemidef ∧
      (ρ - (b : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ∧
      (((b + 2 * σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ρ).PosSemidef ∧
      (ρ * (C * A * C) * (C * A * C)).trace = ((Lp (b + σ ^ 2) (σ ^ 2) (r * r) : ℝ) : ℂ) ∧
      (ρ * (C * C * A) * (A * C * C)).trace = ((Rp (b + σ ^ 2) (σ ^ 2) (r * r) : ℝ) : ℂ) := by
  refine ⟨!![((b + σ ^ 2 : ℝ) : ℂ), ((σ ^ 2 : ℝ) : ℂ); ((σ ^ 2 : ℝ) : ℂ), ((b + σ ^ 2 : ℝ) : ℂ)],
    !![(((b + σ ^ 2) * (b + σ ^ 2) : ℝ) : ℂ), (((b + σ ^ 2) * (-(σ ^ 2 * (r * r) ^ 2)) : ℝ) : ℂ);
       (((b + σ ^ 2) * (-(σ ^ 2 * (r * r) ^ 2)) : ℝ) : ℂ),
       (((-(σ ^ 2 * (r * r) ^ 2)) * (-(σ ^ 2 * (r * r) ^ 2)) : ℝ) : ℂ)],
    !![((r * r : ℝ) : ℂ), 0; 0, (((1 : ℝ) * 1 : ℝ) : ℂ)],
    psd_rank_one (b + σ ^ 2) (-(σ ^ 2 * (r * r) ^ 2)), psd_diag r 1, ?_, ?_, ?_, ?_⟩
  · have e : (!![((b + σ ^ 2 : ℝ) : ℂ), ((σ ^ 2 : ℝ) : ℂ); ((σ ^ 2 : ℝ) : ℂ), ((b + σ ^ 2 : ℝ) : ℂ)] :
          Matrix (Fin 2) (Fin 2) ℂ) - (b : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        = !![((σ * σ : ℝ) : ℂ), ((σ * σ : ℝ) : ℂ); ((σ * σ : ℝ) : ℂ), ((σ * σ : ℝ) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_fin_two] <;> (try push_cast) <;> (try ring)
    rw [e]
    exact psd_rank_one σ σ
  · have e : ((b + 2 * σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          - (!![((b + σ ^ 2 : ℝ) : ℂ), ((σ ^ 2 : ℝ) : ℂ); ((σ ^ 2 : ℝ) : ℂ), ((b + σ ^ 2 : ℝ) : ℂ)] :
          Matrix (Fin 2) (Fin 2) ℂ)
        = !![((σ * σ : ℝ) : ℂ), ((σ * (-σ) : ℝ) : ℂ); ((σ * (-σ) : ℝ) : ℂ), (((-σ) * (-σ) : ℝ) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_fin_two] <;> (try push_cast) <;> (try ring)
    rw [e]
    exact psd_rank_one σ (-σ)
  · simp only [Matrix.mul_fin_two, Matrix.trace_fin_two_of, Lp]
    push_cast
    ring
  · simp only [Matrix.mul_fin_two, Matrix.trace_fin_two_of, Rp]
    push_cast
    ring

/-- The real inequality behind the limit `t → 0`. -/
lemma poly_ineq {p q t c : ℝ} (hp : 0 < p) (ht : 0 < t) (ht1 : t ≤ 1)
    (h1 : c * (p ^ 2 - q ^ 2) < p ^ 2 - 2 * q ^ 2 * t) (h2 : 0 < p ^ 2 - 2 * q ^ 2 * t) :
    c * Rp p q t < Lp p q t := by
  have hU : 0 < p ^ 2 + q ^ 2 * t ^ 4 := by positivity
  have hV : 0 < p ^ 2 + q ^ 2 * t ^ 2 := by positivity
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have hUV : p ^ 2 + q ^ 2 * t ^ 4 ≤ p ^ 2 + q ^ 2 * t ^ 2 := by
    have h : 0 ≤ q ^ 2 * t ^ 2 * (1 - t ^ 2) := mul_nonneg (by positivity) (by linarith)
    nlinarith [h]
  have a1 : c * (p ^ 2 - q ^ 2) * (p ^ 2 + q ^ 2 * t ^ 4)
      < (p ^ 2 - 2 * q ^ 2 * t) * (p ^ 2 + q ^ 2 * t ^ 4) := mul_lt_mul_of_pos_right h1 hU
  have a2 : (p ^ 2 - 2 * q ^ 2 * t) * (p ^ 2 + q ^ 2 * t ^ 4)
      ≤ (p ^ 2 - 2 * q ^ 2 * t) * (p ^ 2 + q ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_left hUV h2.le
  have a3 : (p ^ 2 - 2 * q ^ 2 * t) * (p ^ 2 + q ^ 2 * t ^ 2)
      ≤ (p ^ 2 - 2 * q ^ 2 * t + q ^ 2 * t ^ 2) * (p ^ 2 + q ^ 2 * t ^ 2) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hV.le
  have a4 := lt_of_lt_of_le a1 (a2.trans a3)
  have hK : 0 < t ^ 4 * p := by positivity
  have a5 := mul_lt_mul_of_pos_left a4 hK
  unfold Rp Lp
  first
    | linarith [a5]
    | nlinarith [a5]

/-- **Sharpness in the Loewner form.** For `0 < b ≤ a` and every `c < (a + b)² / (4ab)` there are
`ρ`, `A`, `C` in `M₂(ℂ)` with `b ≤ ρ ≤ a`, `A ≥ 0`, `C ≥ 0` and `c · Tr(ρ C²A·AC²) < Tr(ρ (CAC)²)`: the constant of
`WeightedALT.core` cannot be lowered. -/
theorem sharp_loewner {a b c : ℝ} (hb : 0 < b) (hab : b ≤ a) (hc : c < (a + b) ^ 2 / (4 * a * b)) :
    ∃ ρ A C : Matrix (Fin 2) (Fin 2) ℂ, A.PosSemidef ∧ C.PosSemidef ∧
      (ρ - (b : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ∧
      ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ρ).PosSemidef ∧
      c * (ρ * (C * C * A) * (A * C * C)).trace.re < (ρ * (C * A * C) * (C * A * C)).trace.re := by
  obtain ⟨σ, rfl⟩ : ∃ σ : ℝ, a = b + 2 * σ ^ 2 :=
    ⟨Real.sqrt ((a - b) / 2), by rw [Real.sq_sqrt (by linarith)]; ring⟩
  have hp : 0 < b + σ ^ 2 := by positivity
  have hden0 : 0 < 4 * (b + 2 * σ ^ 2) * b := by positivity
  rw [lt_div_iff₀ hden0] at hc
  have hc' : c * ((b + σ ^ 2) ^ 2 - (σ ^ 2) ^ 2) < (b + σ ^ 2) ^ 2 := by nlinarith [hc]
  obtain ⟨D, hD, hD1, hD2⟩ : ∃ D : ℝ, 0 < D ∧
      D ≤ (b + σ ^ 2) ^ 2 - c * ((b + σ ^ 2) ^ 2 - (σ ^ 2) ^ 2) ∧ D ≤ (b + σ ^ 2) ^ 2 :=
    ⟨min ((b + σ ^ 2) ^ 2 - c * ((b + σ ^ 2) ^ 2 - (σ ^ 2) ^ 2)) ((b + σ ^ 2) ^ 2),
      lt_min (by linarith) (by positivity), min_le_left _ _, min_le_right _ _⟩
  have hden : 0 < D + 2 * (σ ^ 2) ^ 2 + 1 := by positivity
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = D / (D + 2 * (σ ^ 2) ^ 2 + 1) := ⟨_, rfl⟩
  have ht : 0 < t := by rw [ht_def]; exact div_pos hD hden
  have hmul : t * (D + 2 * (σ ^ 2) ^ 2 + 1) = D := by
    rw [ht_def]; exact div_mul_cancel₀ D hden.ne'
  have ht1 : t ≤ 1 := by
    rw [ht_def, div_le_one hden]
    nlinarith [sq_nonneg (σ ^ 2)]
  have hkey : 2 * (σ ^ 2) ^ 2 * t < D := by
    nlinarith [mul_pos ht (by linarith : (0 : ℝ) < D + 1), hmul]
  have h1 : c * ((b + σ ^ 2) ^ 2 - (σ ^ 2) ^ 2) < (b + σ ^ 2) ^ 2 - 2 * (σ ^ 2) ^ 2 * t := by
    linarith
  have h2 : 0 < (b + σ ^ 2) ^ 2 - 2 * (σ ^ 2) ^ 2 * t := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * r = t := ⟨Real.sqrt t, Real.mul_self_sqrt ht.le⟩
  obtain ⟨ρ, A, C, hA, hC, hlo, hhi, hL, hR⟩ := sharp_loewner_aux b σ r
  refine ⟨ρ, A, C, hA, hC, hlo, hhi, ?_⟩
  rw [hL, hR, Complex.ofReal_re, Complex.ofReal_re, hr]
  exact poly_ineq hp ht ht1 h1 h2

/-! ### The density fixed in advance -/

/-- The density of the family: `[[p, q], [q, p]]`. -/
noncomputable def ρ0 (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(p : ℂ), (q : ℂ); (q : ℂ), (p : ℂ)]

/-- `(1, 1)` is an eigenvector of `ρ0 p q` for `p + q`. -/
theorem ρ0_eig_top (p q : ℝ) : ρ0 p q *ᵥ ![1, 1] = ((p : ℂ) + (q : ℂ)) • ![1, 1] := by
  ext i
  fin_cases i <;> simp [ρ0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- `(1, -1)` is an eigenvector of `ρ0 p q` for `p - q`. -/
theorem ρ0_eig_bot (p q : ℝ) : ρ0 p q *ᵥ ![1, -1] = ((p : ℂ) - (q : ℂ)) • ![1, -1] := by
  ext i
  fin_cases i <;> simp [ρ0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The family for a fixed density: positivity of `A` and `C` and the two traces in closed form. -/
lemma sharp_aux (p q r : ℝ) :
    ∃ A C : Matrix (Fin 2) (Fin 2) ℂ, A.PosSemidef ∧ C.PosSemidef ∧
      (ρ0 p q * (C * A * C) * (C * A * C)).trace = ((Lp p q (r * r) : ℝ) : ℂ) ∧
      (ρ0 p q * (C * C * A) * (A * C * C)).trace = ((Rp p q (r * r) : ℝ) : ℂ) := by
  refine ⟨!![((p * p : ℝ) : ℂ), ((p * (-(q * (r * r) ^ 2)) : ℝ) : ℂ);
       ((p * (-(q * (r * r) ^ 2)) : ℝ) : ℂ),
       (((-(q * (r * r) ^ 2)) * (-(q * (r * r) ^ 2)) : ℝ) : ℂ)],
    !![((r * r : ℝ) : ℂ), 0; 0, (((1 : ℝ) * 1 : ℝ) : ℂ)],
    psd_rank_one p (-(q * (r * r) ^ 2)), psd_diag r 1, ?_, ?_⟩
  · simp only [ρ0, Matrix.mul_fin_two, Matrix.trace_fin_two_of, Lp]
    push_cast
    ring
  · simp only [ρ0, Matrix.mul_fin_two, Matrix.trace_fin_two_of, Rp]
    push_cast
    ring

/-- Sharpness with the density fixed in advance: for `ρ = [[p, q], [q, p]]` (eigenvalues `p ± q`, so
`G(ρ)² = p² / (p² - q²)` when `|q| < p`) and every `c` with `c (p² - q²) < p²`, there are positive
semidefinite `A`, `C` with `c · Tr(ρ C²A·AC²) < Tr(ρ (CAC)²)`. The density does not depend on `c`. -/
theorem sharp_pq {p q c : ℝ} (hp : 0 < p) (hc : c * (p ^ 2 - q ^ 2) < p ^ 2) :
    ∃ A C : Matrix (Fin 2) (Fin 2) ℂ, A.PosSemidef ∧ C.PosSemidef ∧
      c * (ρ0 p q * (C * C * A) * (A * C * C)).trace.re
        < (ρ0 p q * (C * A * C) * (C * A * C)).trace.re := by
  obtain ⟨D, hD, hD1, hD2⟩ : ∃ D : ℝ, 0 < D ∧ D ≤ p ^ 2 - c * (p ^ 2 - q ^ 2) ∧ D ≤ p ^ 2 :=
    ⟨min (p ^ 2 - c * (p ^ 2 - q ^ 2)) (p ^ 2), lt_min (by linarith) (pow_pos hp 2),
      min_le_left _ _, min_le_right _ _⟩
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have hden : 0 < D + 2 * q ^ 2 + 1 := by linarith
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = D / (D + 2 * q ^ 2 + 1) := ⟨_, rfl⟩
  have ht : 0 < t := by rw [ht_def]; exact div_pos hD hden
  have hmul : t * (D + 2 * q ^ 2 + 1) = D := by
    rw [ht_def]; exact div_mul_cancel₀ D hden.ne'
  have ht1 : t ≤ 1 := by
    rw [ht_def, div_le_one hden]
    linarith
  have hkey : 2 * q ^ 2 * t < D := by
    nlinarith [mul_pos ht (by linarith : (0 : ℝ) < D + 1), hmul]
  have h1 : c * (p ^ 2 - q ^ 2) < p ^ 2 - 2 * q ^ 2 * t := by linarith
  have h2 : 0 < p ^ 2 - 2 * q ^ 2 * t := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * r = t := ⟨Real.sqrt t, Real.mul_self_sqrt ht.le⟩
  obtain ⟨A, C, hA, hC, hL, hR⟩ := sharp_aux p q r
  refine ⟨A, C, hA, hC, ?_⟩
  rw [hL, hR, Complex.ofReal_re, Complex.ofReal_re, hr]
  exact poly_ineq hp ht ht1 h1 h2

/-- **Sharpness, with the density fixed in advance.** For `0 < b ≤ a` and every
`c < (a + b)² / (4ab)`, the density `ρ0 ((a+b)/2) ((a-b)/2)`, whose eigenvalues are `a` and `b`
(`ρ0_eig_top`, `ρ0_eig_bot`), has positive semidefinite `A`, `C` in `M₂(ℂ)` with
`c · Tr(ρ C²A·AC²) < Tr(ρ (CAC)²)`. With `B = C²` (so `B^{1/2} = C`, by `sqrt_eq_of_sq`) this says
that `weighted_ALT` fails for every smaller constant. -/
theorem sharp {a b c : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (hc : c < (a + b) ^ 2 / (4 * a * b)) :
    ∃ A C : Matrix (Fin 2) (Fin 2) ℂ, A.PosSemidef ∧ C.PosSemidef ∧
      c * (ρ0 ((a + b) / 2) ((a - b) / 2) * (C * C * A) * (A * C * C)).trace.re
        < (ρ0 ((a + b) / 2) ((a - b) / 2) * (C * A * C) * (C * A * C)).trace.re := by
  have ha : 0 < a := lt_of_lt_of_le hb hab
  have h4 : 0 < 4 * a * b := by positivity
  rw [lt_div_iff₀ h4] at hc
  apply sharp_pq
  · linarith
  · have e : ((a + b) / 2) ^ 2 - ((a - b) / 2) ^ 2 = a * b := by ring
    rw [e]
    nlinarith [hc]

end WeightedALT
