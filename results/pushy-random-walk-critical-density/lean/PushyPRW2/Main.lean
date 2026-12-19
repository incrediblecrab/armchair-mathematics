import Mathlib

/-!
# Eigenvalue 1 of the PRW2 mean offspring matrix occurs only at the critical density

Source: J. Klinger, "Pushy Random Walk on the Bethe lattice: a Galton–Watson perspective",
arXiv:2611.27386v2, Section IV, Eqs. (34)–(37), and Appendix C, Eqs. (C1)–(C4) (PDF labels; the
arXiv HTML numbers the Appendix C equations differently). With `n = z - 1`, the mean offspring
matrix of the four-type process (types s, f, b, d) is `M = M̄ + d πᵀ` (C1), where the columns of
`M` are the mean offspring vectors `E[X^s], E[X^f], E[X^b], E[X^d]` (the paper's convention
`M_ij = E[X^j_i]`), `d = (-1, 2 - r, r, -1)`, `π = (0, π_f, 0, π_d)`, and the rows of `M̄ᵀ` are
(C3): `(n a, n b, n c, 0)`, `(e_s, e_f - 1, e_b, 1)`, `(0, n(1-r) - (1-rⁿ), n(r-rⁿ), 1-rⁿ)`,
`(e_s - 1, e_f - r + p, e_b + r - n p, 1 - p)`, with `a = 1-ρ`, `b = ρ(1-r)`, `c = ρ r`, `r = ρⁿ`,
`S = 1 - r`, `e_s = n a / S`, `e_f = n b (1 - ρ^(n-1)) / S`, `e_b = n c (1 - ρ^(n-1)) / S`,
`p = n a c^(n-1) r / S` (C2). The matrix below is these printed closed forms; the offspring laws
(30)–(33) from which the paper derives them are not formalized. The pushing probabilities
`π_f, π_d` of (C4) are probabilities, so they lie in `[0, 1]`; here they are free parameters.

The paper (Appendix D) shows that the Perron root is 1 at `ρ_c = 1 - (z-1)^(-3)` and says, in
its paragraph a, "We do not prove uniqueness here". We prove: for `n ≥ 2`, `0 < ρ < 1` and any
`π_f, π_d ∈ [0, 1]`, `1` is an eigenvalue of `M` if and only if `ρ = 1 - 1/n³`.

Not formalized here: at the paper's own `π_f(ρ), π_d(ρ)` the matrix `M` is entrywise nonnegative
(each column is the mean of a nonnegative integer vector; for some other `π` in `[0, 1]` it has
negative entries), and the spectral radius of a nonnegative matrix is an eigenvalue
(Perron–Frobenius), so with the theorem below the Perron root equals 1 only at `ρ_c`. The
statement needs `0 < ρ`: at `ρ = 0` the closed-form `M` has eigenvalue 1.

Proof and Lean by Claude Opus 5.5 (Anthropic), December 19, 2026.
-/

open Matrix

namespace PRW2

/-- The matrix `M` of (C1) with the power quantities passed as arguments:
`nn = n`, `r = ρⁿ`, `rn = rⁿ`, `q = ρ^(n-1)`, `cn = c^(n-1)`; entry `(i, j)` is the mean number of
type-`i` children of a type-`j` node, types ordered `(s, f, b, d) = (0, 1, 2, 3)`. -/
noncomputable def Mgen (nn r rn q cn ρ πf πd : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![nn * (1 - ρ),
      nn * (1 - ρ) / (1 - r) + πf * (-1),
      0,
      nn * (1 - ρ) / (1 - r) - 1 + πd * (-1);
    nn * (ρ * (1 - r)),
      nn * (ρ * (1 - r)) * (1 - q) / (1 - r) - 1 + πf * (2 - r),
      nn * (1 - r) - (1 - rn),
      nn * (ρ * (1 - r)) * (1 - q) / (1 - r) - r + nn * (1 - ρ) * cn * r / (1 - r) + πd * (2 - r);
    nn * (ρ * r),
      nn * (ρ * r) * (1 - q) / (1 - r) + πf * r,
      nn * (r - rn),
      nn * (ρ * r) * (1 - q) / (1 - r) + r - nn * (nn * (1 - ρ) * cn * r / (1 - r)) + πd * r;
    0,
      1 + πf * (-1),
      1 - rn,
      1 - nn * (1 - ρ) * cn * r / (1 - r) + πd * (-1)]

/-- The mean offspring matrix of PRW2 for `n = z - 1`, density `ρ` and pushing probabilities
`πf`, `πd` (Eqs. (C1)–(C3) of arXiv:2611.27386v2). -/
noncomputable def M (n : ℕ) (ρ πf πd : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Mgen n (ρ ^ n) ((ρ ^ n) ^ n) (ρ ^ (n - 1)) ((ρ * ρ ^ n) ^ (n - 1)) ρ πf πd

/-- Laplace expansion of a 4 × 4 determinant along the first row. -/
theorem det4 (A : Matrix (Fin 4) (Fin 4) ℝ) : A.det =
    A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
        + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
    - A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
        + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
    + A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
        + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))
    - A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)
        + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  simp (config := { decide := true }) [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The key identity: with `r = ρ q`, `rⁿ = ρ q t`, `c^(n-1) = q t`. -/
theorem det_formula (nn ρ q t πf πd : ℝ) (hS : (1 : ℝ) - ρ * q ≠ 0) :
    (Mgen nn (ρ * q) (ρ * q * t) q (q * t) ρ πf πd - 1).det =
      -(ρ * q ^ 2 * t * (nn ^ 3 * ρ - nn ^ 3 + 1) *
        (-nn * (1 - ρ) * (1 - πf * (1 - ρ * q)) - ρ * (1 - ρ * q) * (1 - πf)
          - πd * ρ * (1 - ρ * q))) / (1 - ρ * q) := by
  rw [det4]
  simp only [Matrix.sub_apply]
  simp [Mgen]
  field_simp
  ring

theorem M_eq (m : ℕ) (ρ πf πd : ℝ) :
    M (m + 2) ρ πf πd =
      Mgen ((m + 2 : ℕ) : ℝ) (ρ * ρ ^ (m + 1)) (ρ * ρ ^ (m + 1) * (ρ ^ (m + 2)) ^ (m + 1))
        (ρ ^ (m + 1)) (ρ ^ (m + 1) * (ρ ^ (m + 2)) ^ (m + 1)) ρ πf πd := by
  have e4 : m + 2 - 1 = m + 1 := by omega
  have e2 : (ρ ^ (m + 2)) ^ (m + 2) = ρ * ρ ^ (m + 1) * (ρ ^ (m + 2)) ^ (m + 1) := by
    rw [pow_succ (ρ ^ (m + 2)) (m + 1)]; ring
  have e3 : (ρ * ρ ^ (m + 2)) ^ (m + 1) = ρ ^ (m + 1) * (ρ ^ (m + 2)) ^ (m + 1) := by
    rw [mul_pow]
  have e1 : ρ ^ (m + 2) = ρ * ρ ^ (m + 1) := by ring
  unfold M
  rw [e4, e2, e3, e1]

/-- `1` is an eigenvalue of `M` iff `det (M - 1) = 0`. -/
theorem eigen_one_iff (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ A *ᵥ v = v) ↔ (A - 1).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, h, sub_self]⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    exact h

/-- **Uniqueness of the critical density.** For `z ≥ 3` (`n = z - 1 ≥ 2`), `0 < ρ < 1` and any
pushing probabilities `πf, πd ∈ [0, 1]`, the mean offspring matrix has eigenvalue `1` exactly at
`ρ = ρ_c = 1 - 1/n³`. -/
theorem unique_critical (n : ℕ) (hn : 2 ≤ n) (ρ πf πd : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1)
    (hf0 : 0 ≤ πf) (hf1 : πf ≤ 1) (hd0 : 0 ≤ πd) (hd1 : πd ≤ 1) :
    (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ M n ρ πf πd *ᵥ v = v) ↔ ρ = 1 - 1 / (n : ℝ) ^ 3 := by
  rw [eigen_one_iff]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [M_eq]
  set q : ℝ := ρ ^ (m + 1) with hq
  set t : ℝ := (ρ ^ (m + 2)) ^ (m + 1) with ht
  have hq0 : 0 < q := pow_pos h0 _
  have ht0 : 0 < t := pow_pos (pow_pos h0 _) _
  have hr0 : 0 < ρ * q := mul_pos h0 hq0
  have hr1 : ρ * q < 1 := by
    have : ρ * q = ρ ^ (m + 2) := by rw [hq]; ring
    rw [this]; exact pow_lt_one₀ h0.le h1 (by omega)
  have hS : (1 : ℝ) - ρ * q ≠ 0 := by linarith
  rw [det_formula _ _ _ _ _ _ hS]
  set nn : ℝ := ((m + 2 : ℕ) : ℝ) with hnn
  have hnn2 : (2 : ℝ) ≤ nn := by rw [hnn]; push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hA : 0 < 1 - πf * (1 - ρ * q) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hf1) (sub_nonneg.2 hr1.le)]
  have hL : -nn * (1 - ρ) * (1 - πf * (1 - ρ * q)) - ρ * (1 - ρ * q) * (1 - πf)
      - πd * ρ * (1 - ρ * q) < 0 := by
    have h1' : 0 < nn * (1 - ρ) * (1 - πf * (1 - ρ * q)) := by
      have : 0 < nn * (1 - ρ) := mul_pos (by linarith) (by linarith)
      exact mul_pos this hA
    have h2' : 0 ≤ ρ * (1 - ρ * q) * (1 - πf) := by
      apply mul_nonneg (mul_nonneg h0.le (by linarith)) (by linarith)
    have h3' : 0 ≤ πd * ρ * (1 - ρ * q) := by
      apply mul_nonneg (mul_nonneg hd0 h0.le) (by linarith)
    nlinarith [h1', h2', h3']
  have hpos : ρ * q ^ 2 * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero h0.ne' (pow_ne_zero _ hq0.ne')) ht0.ne'
  have hS' : (1 : ℝ) - ρ * q ≠ 0 := hS
  have hn3 : nn ^ 3 ≠ 0 := pow_ne_zero _ (by linarith)
  constructor
  · intro h
    rw [neg_div, neg_eq_zero, div_eq_zero_iff] at h
    rcases h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hpos
        · field_simp
          linarith
      · exact absurd h hL.ne
    · exact absurd h hS'
  · intro h
    have : nn ^ 3 * ρ - nn ^ 3 + 1 = 0 := by
      rw [h]; field_simp; ring
    rw [this]; simp

end PRW2

