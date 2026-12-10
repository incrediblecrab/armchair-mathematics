import Mathlib

/-!
# The weighted Araki–Lieb–Thirring inequality with the Kantorovich constant

Item 7 of Table 3 of arXiv:2610.34388v1 is φ((B^{1/2}AB^{1/2})²) ≤ φ(BA²B) with φ = Tr(ρ ·).
For a positive definite ρ with largest and smallest eigenvalues a ≥ b > 0 and positive
semidefinite A, B, this file proves

  Tr(ρ (B^{1/2}AB^{1/2})²) ≤ ((a + b)² / (4ab)) · Tr(ρ BA²B)   (`weighted_ALT`),

the upper half of the clause V_n = G² − 1 for item 7 of Conjecture 11.1, with
G² = (a + b)²/(4ab) = 1/(1 − δ²) (`kantorovich_eq`).

With C = B^{1/2}, X = CAC and Y = C²A: `commutator_step` is Tr(YX) + Tr(XY*) − 2 Tr(X²) =
Tr(C · M C M*) ≥ 0 with M = CA − AC; `quad_form` is Tr(N (cY − dX)(cY − dX)*) ≥ 0 for N ≥ 0;
`core` combines the two with N = ρ − b and N = a − ρ. `loewner_lower` and `loewner_upper` turn
the eigenvalue bounds into b ≤ ρ ≤ a in the Loewner order.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace WeightedALT

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every positive semidefinite matrix is `Zᴴ * Z` (take `Z` its positive square root). -/
lemma exists_conjTranspose_mul_self {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    ∃ Z : Matrix n n ℂ, Q = Zᴴ * Z := by
  refine ⟨CFC.sqrt Q, ?_⟩
  have h1 : (CFC.sqrt Q).PosSemidef := (CFC.sqrt_nonneg Q).posSemidef
  have h2 : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  rw [h1.isHermitian.eq, h2]

/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
lemma trace_mul_nonneg {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  obtain ⟨Z, rfl⟩ := exists_conjTranspose_mul_self hQ
  have h : (P * (Zᴴ * Z)).trace = (Z * P * Zᴴ).trace := by
    have e1 : P * (Zᴴ * Z) = P * Zᴴ * Z := (Matrix.mul_assoc P Zᴴ Z).symm
    have e2 : Z * P * Zᴴ = Z * (P * Zᴴ) := Matrix.mul_assoc Z P Zᴴ
    rw [e1, e2]
    exact Matrix.trace_mul_comm (P * Zᴴ) Z
  rw [h]
  exact (hP.mul_mul_conjTranspose_same Z).trace_nonneg

omit [DecidableEq n] in
/-- A positive semidefinite weight `N` gives a positive semidefinite quadratic form in `(Y, X)`. -/
lemma quad_form {N X : Matrix n n ℂ} (Y : Matrix n n ℂ) (hN : N.PosSemidef) (hX : X.IsHermitian)
    (c d : ℝ) :
    0 ≤ c * c * (N * Y * Yᴴ).trace.re
        - c * d * ((N * Y * X).trace.re + (N * X * Yᴴ).trace.re)
        + d * d * (N * X * X).trace.re := by
  have hZ : ((c : ℂ) • Y - (d : ℂ) • X)ᴴ = (c : ℂ) • Yᴴ - (d : ℂ) • X := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, hX.eq]
    simp
  have h0 : 0 ≤ (N * ((c : ℂ) • Y - (d : ℂ) • X) * ((c : ℂ) • Y - (d : ℂ) • X)ᴴ).trace := by
    rw [Matrix.trace_mul_cycle]
    exact (hN.conjTranspose_mul_mul_same ((c : ℂ) • Y - (d : ℂ) • X)).trace_nonneg
  have hexp : (N * ((c : ℂ) • Y - (d : ℂ) • X) * ((c : ℂ) • Y - (d : ℂ) • X)ᴴ).trace
      = ((c * c : ℝ) : ℂ) * (N * Y * Yᴴ).trace
        - ((c * d : ℝ) : ℂ) * ((N * Y * X).trace + (N * X * Yᴴ).trace)
        + ((d * d : ℝ) : ℂ) * (N * X * X).trace := by
    rw [hZ]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
      smul_smul, trace_sub, trace_smul, smul_eq_mul]
    push_cast
    ring
  rw [hexp] at h0
  have h1 := (Complex.nonneg_iff.mp h0).1
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at h1
  linarith

/-- Linearity in the weight: `ρ - b`. -/
lemma re_trace_sub_smul (ρ W₁ W₂ : Matrix n n ℂ) (b : ℝ) :
    ((ρ - (b : ℂ) • (1 : Matrix n n ℂ)) * W₁ * W₂).trace.re
      = (ρ * W₁ * W₂).trace.re - b * (W₁ * W₂).trace.re := by
  have h : (ρ - (b : ℂ) • (1 : Matrix n n ℂ)) * W₁ * W₂ = ρ * W₁ * W₂ - (b : ℂ) • (W₁ * W₂) := by
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [h, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]

/-- Linearity in the weight: `a - ρ`. -/
lemma re_trace_smul_sub (ρ W₁ W₂ : Matrix n n ℂ) (a : ℝ) :
    (((a : ℂ) • (1 : Matrix n n ℂ) - ρ) * W₁ * W₂).trace.re
      = a * (W₁ * W₂).trace.re - (ρ * W₁ * W₂).trace.re := by
  have h : ((a : ℂ) • (1 : Matrix n n ℂ) - ρ) * W₁ * W₂ = (a : ℂ) • (W₁ * W₂) - ρ * W₁ * W₂ := by
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [h, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]

/-- The unweighted step: `Tr(X²) ≤ Tr(Y X)` in symmetrised form, for `X = C A C`, `Y = C² A`. -/
lemma commutator_step {A C : Matrix n n ℂ} (hA : A.IsHermitian) (hC : C.PosSemidef) :
    0 ≤ (C * C * A * (C * A * C)).trace.re + (C * A * C * (A * C * C)).trace.re
        - 2 * (C * A * C * (C * A * C)).trace.re := by
  have hCh : Cᴴ = C := hC.isHermitian.eq
  have hMH : (C * A - A * C)ᴴ = A * C - C * A := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.eq, hCh]
  have h0 : 0 ≤ (C * ((C * A - A * C) * C * (C * A - A * C)ᴴ)).trace :=
    trace_mul_nonneg hC (hC.mul_mul_conjTranspose_same (C * A - A * C))
  have hexp : C * ((C * A - A * C) * C * (C * A - A * C)ᴴ)
      = C * C * A * (C * A * C) - C * (C * (A * (C * (C * A)))) - C * A * C * (C * A * C)
        + C * (A * (C * (C * (C * A)))) := by
    rw [hMH]
    noncomm_ring
  have e2 : (C * (C * (A * (C * (C * A))))).trace = (C * A * C * (C * A * C)).trace := by
    rw [Matrix.trace_mul_comm C (C * (A * (C * (C * A))))]
    simp only [Matrix.mul_assoc]
  have e4 : (C * (A * (C * (C * (C * A))))).trace = (C * A * C * (A * C * C)).trace := by
    rw [Matrix.trace_mul_comm C (A * (C * (C * (C * A)))),
      Matrix.trace_mul_comm (C * A * C) (A * C * C)]
    simp only [Matrix.mul_assoc]
  rw [hexp, trace_add, trace_sub, trace_sub, e2, e4] at h0
  have h1 := (Complex.nonneg_iff.mp h0).1
  simp only [Complex.add_re, Complex.sub_re] at h1
  linarith

/-- **Core inequality.** If `b ≤ ρ ≤ a` in the Loewner order with `0 < b ≤ a`, `A` is Hermitian and
`C` is positive semidefinite, then `4ab·Tr(ρ (CAC)²) ≤ (a+b)²·Tr(ρ C²A·AC²)`. -/
theorem core {ρ A C : Matrix n n ℂ} {a b : ℝ} (hA : A.IsHermitian) (hC : C.PosSemidef)
    (hb : 0 < b) (hab : b ≤ a)
    (hlo : (ρ - (b : ℂ) • (1 : Matrix n n ℂ)).PosSemidef)
    (hhi : ((a : ℂ) • (1 : Matrix n n ℂ) - ρ).PosSemidef) :
    4 * a * b * (ρ * (C * A * C) * (C * A * C)).trace.re
      ≤ (a + b) ^ 2 * (ρ * (C * C * A) * (A * C * C)).trace.re := by
  have hX : (C * A * C).IsHermitian := by
    have := isHermitian_conjTranspose_mul_mul C hA
    rwa [hC.isHermitian.eq] at this
  have hYH : (C * C * A)ᴴ = A * C * C := by
    rw [conjTranspose_mul, conjTranspose_mul, hA.eq, hC.isHermitian.eq, Matrix.mul_assoc]
  have ha : 0 < a := lt_of_lt_of_le hb hab
  have F3 := commutator_step hA hC
  -- the six real quantities
  set X := C * A * C with hXdef
  set Y := C * C * A with hYdef
  have q1 := fun c d : ℝ => quad_form Y hlo hX c d
  have q2 := fun c d : ℝ => quad_form Y hhi hX c d
  have q0 := quad_form Y (PosSemidef.one : (1 : Matrix n n ℂ).PosSemidef) hX 1 1
  simp only [re_trace_sub_smul, hYH] at q1
  simp only [re_trace_smul_sub, hYH] at q2
  simp only [hYH, Matrix.one_mul] at q0
  rcases eq_or_lt_of_le hab with hEq | hLt
  · -- a = b: ρ is the scalar b
    subst hEq
    have r1 := q1 1 0
    have r2 := q2 1 0
    have p1 := q1 0 1
    have p2 := q2 0 1
    have hR : (ρ * Y * (A * C * C)).trace.re = b * (Y * (A * C * C)).trace.re := by linarith
    have hP : (ρ * X * X).trace.re = b * (X * X).trace.re := by linarith
    have hm : (X * X).trace.re ≤ (Y * (A * C * C)).trace.re := by linarith
    rw [hR, hP]
    nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ b * b * b)]
  · have f1 := q1 (a + b) (2 * b)
    have f2 := q2 (a + b) (2 * a)
    have hpos : 0 < a - b := sub_pos.mpr hLt
    have hcoef : 0 ≤ 2 * a * b * (a + b) * (a - b) := mul_nonneg (by positivity) hpos.le
    have key : (a - b) * (4 * a * b * (ρ * X * X).trace.re)
        ≤ (a - b) * ((a + b) ^ 2 * (ρ * Y * (A * C * C)).trace.re) := by
      nlinarith [mul_nonneg ha.le f1, mul_nonneg hb.le f2, mul_nonneg hcoef F3]
    exact le_of_mul_le_mul_left key hpos


/-! ### From eigenvalue bounds to Loewner bounds -/

/-- If every eigenvalue of the Hermitian matrix `ρ` is at least `b`, then `ρ - b ≥ 0`. -/
lemma loewner_lower {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) {b : ℝ}
    (h : ∀ i, b ≤ hρ.eigenvalues i) :
    (ρ - (b : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  set U : Matrix n n ℂ := (hρ.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hs : ρ = U * diagonal (RCLike.ofReal ∘ hρ.eigenvalues) * star U := hρ.spectral_theorem
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hρ.eigenvectorUnitary
  have e : diagonal (RCLike.ofReal ∘ hρ.eigenvalues) - (b : ℂ) • (1 : Matrix n n ℂ)
      = diagonal (fun i => (RCLike.ofReal ∘ hρ.eigenvalues) i - (b : ℂ)) := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub]
    congr 1
    ext i
    simp
  have hD : (diagonal (RCLike.ofReal ∘ hρ.eigenvalues) - (b : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
    rw [e]
    refine posSemidef_diagonal_iff.mpr (fun i => ?_)
    have hi : (b : ℂ) ≤ ((hρ.eigenvalues i : ℝ) : ℂ) := Complex.real_le_real.mpr (h i)
    exact sub_nonneg.mpr hi
  have key : ρ - (b : ℂ) • (1 : Matrix n n ℂ)
      = U * (diagonal (RCLike.ofReal ∘ hρ.eigenvalues) - (b : ℂ) • (1 : Matrix n n ℂ)) * Uᴴ := by
    have h1 : U * (diagonal (RCLike.ofReal ∘ hρ.eigenvalues) - (b : ℂ) • (1 : Matrix n n ℂ)) * star U
        = U * diagonal (RCLike.ofReal ∘ hρ.eigenvalues) * star U - (b : ℂ) • (U * star U) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [← star_eq_conjTranspose, h1, hU, ← hs]
  rw [key]
  exact hD.mul_mul_conjTranspose_same U

/-- If every eigenvalue of the Hermitian matrix `ρ` is at most `a`, then `a - ρ ≥ 0`. -/
lemma loewner_upper {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) {a : ℝ}
    (h : ∀ i, hρ.eigenvalues i ≤ a) :
    ((a : ℂ) • (1 : Matrix n n ℂ) - ρ).PosSemidef := by
  set U : Matrix n n ℂ := (hρ.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hs : ρ = U * diagonal (RCLike.ofReal ∘ hρ.eigenvalues) * star U := hρ.spectral_theorem
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hρ.eigenvectorUnitary
  have e : (a : ℂ) • (1 : Matrix n n ℂ) - diagonal (RCLike.ofReal ∘ hρ.eigenvalues)
      = diagonal (fun i => (a : ℂ) - (RCLike.ofReal ∘ hρ.eigenvalues) i) := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub]
    congr 1
    ext i
    simp
  have hD : ((a : ℂ) • (1 : Matrix n n ℂ) - diagonal (RCLike.ofReal ∘ hρ.eigenvalues)).PosSemidef := by
    rw [e]
    refine posSemidef_diagonal_iff.mpr (fun i => ?_)
    have hi : ((hρ.eigenvalues i : ℝ) : ℂ) ≤ (a : ℂ) := Complex.real_le_real.mpr (h i)
    exact sub_nonneg.mpr hi
  have key : (a : ℂ) • (1 : Matrix n n ℂ) - ρ
      = U * ((a : ℂ) • (1 : Matrix n n ℂ) - diagonal (RCLike.ofReal ∘ hρ.eigenvalues)) * Uᴴ := by
    have h1 : U * ((a : ℂ) • (1 : Matrix n n ℂ) - diagonal (RCLike.ofReal ∘ hρ.eigenvalues)) * star U
        = (a : ℂ) • (U * star U) - U * diagonal (RCLike.ofReal ∘ hρ.eigenvalues) * star U := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [← star_eq_conjTranspose, h1, hU, ← hs]
  rw [key]
  exact hD.mul_mul_conjTranspose_same U

/-! ### The statement of the paper -/

/-- **Weighted Araki–Lieb–Thirring inequality with the Kantorovich constant** (the upper half of the
item 7 clause of Conjecture 11.1 of arXiv:2610.34388v1), with the square root of `B` given as any
positive semidefinite `S` with `S * S = B`.  Here `a` and `b` are the largest and the smallest
eigenvalue of the positive definite `ρ`. -/
theorem weighted_ALT_of_sq {ρ A B S : Matrix n n ℂ} (hρ : ρ.PosDef) (hA : A.PosSemidef)
    (hS : S.PosSemidef) (hSB : S * S = B) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) :
    (ρ * (S * A * S) ^ 2).trace.re
      ≤ (a + b) ^ 2 / (4 * a * b) * (ρ * (B * A ^ 2 * B)).trace.re := by
  subst hSB
  obtain ⟨⟨i0, hi0⟩, hbmin⟩ := hb
  have hbpos : 0 < b := hi0 ▸ hρ.eigenvalues_pos i0
  have hab : b ≤ a := hbmin ha.1
  have hapos : 0 < a := lt_of_lt_of_le hbpos hab
  have hlo := loewner_lower hρ.isHermitian (fun i => hbmin (Set.mem_range_self i))
  have hhi := loewner_upper hρ.isHermitian (fun i => ha.2 (Set.mem_range_self i))
  have hc := core hA.isHermitian hS hbpos hab hlo hhi
  have e1 : ρ * (S * A * S) ^ 2 = ρ * (S * A * S) * (S * A * S) := by
    rw [pow_two]
    simp only [Matrix.mul_assoc]
  have e2 : ρ * (S * S * A ^ 2 * (S * S)) = ρ * (S * S * A) * (A * S * S) := by
    rw [pow_two]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The same statement with Mathlib's positive square root `CFC.sqrt B` in the place of `B^{1/2}`. -/
theorem weighted_ALT {ρ A B : Matrix n n ℂ} (hρ : ρ.PosDef) (hA : A.PosSemidef)
    (hB : B.PosSemidef) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) :
    (ρ * (CFC.sqrt B * A * CFC.sqrt B) ^ 2).trace.re
      ≤ (a + b) ^ 2 / (4 * a * b) * (ρ * (B * A ^ 2 * B)).trace.re :=
  weighted_ALT_of_sq hρ hA (CFC.sqrt_nonneg B).posSemidef (CFC.sqrt_mul_sqrt_self B hB.nonneg) ha hb

/-- Both traces are real and nonnegative, so comparing real parts loses nothing: left side. -/
theorem trace_left_nonneg {ρ A S : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hA : A.IsHermitian)
    (hS : S.IsHermitian) : 0 ≤ (ρ * (S * A * S) ^ 2).trace := by
  have hX : (S * A * S)ᴴ = S * A * S := by
    have := isHermitian_conjTranspose_mul_mul S hA
    rw [hS.eq] at this
    exact this.eq
  have hP : ((S * A * S) ^ 2).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (S * A * S)
    rw [hX] at this
    rwa [pow_two]
  exact trace_mul_nonneg hρ hP

/-- Both traces are real and nonnegative: right side. -/
theorem trace_right_nonneg {ρ A B : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : 0 ≤ (ρ * (B * A ^ 2 * B)).trace := by
  have hP : (B * A ^ 2 * B).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (A * B)
    rw [conjTranspose_mul, hA.eq, hB.eq] at this
    have e : B * A ^ 2 * B = B * A * (A * B) := by
      rw [pow_two]
      simp only [Matrix.mul_assoc]
    rwa [e]
  exact trace_mul_nonneg hρ hP

/-- The violation quotient of item 7: `L / R - 1 ≤ G² - 1` whenever the denominator is nonzero,
where `G² = (a + b)² / (4ab)`. -/
theorem violation_le {ρ A B : Matrix n n ℂ} (hρ : ρ.PosDef) (hA : A.PosSemidef)
    (hB : B.PosSemidef) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b)
    (hR : (ρ * (B * A ^ 2 * B)).trace.re ≠ 0) :
    (ρ * (CFC.sqrt B * A * CFC.sqrt B) ^ 2).trace.re / (ρ * (B * A ^ 2 * B)).trace.re - 1
      ≤ (a + b) ^ 2 / (4 * a * b) - 1 := by
  have h := weighted_ALT hρ hA hB ha hb
  have h0 : 0 ≤ (ρ * (B * A ^ 2 * B)).trace.re :=
    (Complex.nonneg_iff.mp (trace_right_nonneg hρ.posSemidef hA.isHermitian hB.isHermitian)).1
  have hpos : 0 < (ρ * (B * A ^ 2 * B)).trace.re := lt_of_le_of_ne h0 (Ne.symm hR)
  have h2 : (ρ * (CFC.sqrt B * A * CFC.sqrt B) ^ 2).trace.re / (ρ * (B * A ^ 2 * B)).trace.re
      ≤ (a + b) ^ 2 / (4 * a * b) := by
    rw [div_le_iff₀ hpos]
    exact h
  linarith

/-- The constant in the paper's notation: `G² = 1 / (1 - δ²)` with `δ = (a - b) / (a + b)`. -/
theorem kantorovich_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ 2 / (4 * a * b) = 1 / (1 - ((a - b) / (a + b)) ^ 2) := by
  have hab : a + b ≠ 0 := by positivity
  have h4 : (4 : ℝ) * a * b ≠ 0 := by positivity
  have hden : 1 - ((a - b) / (a + b)) ^ 2 = 4 * a * b / (a + b) ^ 2 := by
    field_simp
    ring
  rw [hden, one_div, inv_div]

end WeightedALT

/-! ### The same statement in other words -/

namespace WeightedALT

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The order in which `CFC.sqrt B` is nonnegative is the Loewner order. -/
theorem order_is_loewner (M : Matrix n n ℂ) : 0 ≤ M ↔ M.PosSemidef := Matrix.nonneg_iff_posSemidef

/-- `CFC.sqrt B` is the positive semidefinite square root: any positive semidefinite `S` with
`S * S = B` equals it, so `weighted_ALT` and `weighted_ALT_of_sq` say the same thing. -/
theorem sqrt_eq_of_sq {B S : Matrix n n ℂ} (hS : S.PosSemidef) (hSB : S * S = B) :
    CFC.sqrt B = S := CFC.sqrt_unique hSB hS.nonneg

/-- The hypotheses are satisfiable: every positive definite `ρ` (with `n` nonempty) has a largest
and a smallest eigenvalue. -/
theorem extremes_exist [Nonempty n] {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    ∃ a b : ℝ, IsGreatest (Set.range hρ.isHermitian.eigenvalues) a ∧
      IsLeast (Set.range hρ.isHermitian.eigenvalues) b := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ hρ.isHermitian.eigenvalues
    Finset.univ_nonempty
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ hρ.isHermitian.eigenvalues
    Finset.univ_nonempty
  refine ⟨_, _, ⟨⟨i, rfl⟩, ?_⟩, ⟨⟨j, rfl⟩, ?_⟩⟩
  · rintro _ ⟨k, rfl⟩
    exact hi k (Finset.mem_univ k)
  · rintro _ ⟨k, rfl⟩
    exact hj k (Finset.mem_univ k)

/-- **The inequality with `a`, `b` the largest and smallest points of the real spectrum of `ρ`**
(no reference to Mathlib's `eigenvalues` function), in product form:
`4ab · Tr(ρ (B^{1/2}AB^{1/2})²) ≤ (a + b)² · Tr(ρ BA²B)`. -/
theorem weighted_ALT_spectrum {ρ A B : Matrix n n ℂ} (hρ : ρ.PosDef) (hA : A.PosSemidef)
    (hB : B.PosSemidef) {a b : ℝ}
    (ha : IsGreatest (spectrum ℝ ρ) a) (hb : IsLeast (spectrum ℝ ρ) b) :
    4 * a * b * (Matrix.trace (ρ * ((CFC.sqrt B * A * CFC.sqrt B) * (CFC.sqrt B * A * CFC.sqrt B)))).re
      ≤ (a + b) ^ 2 * (Matrix.trace (ρ * (B * (A * A) * B))).re := by
  rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at ha hb
  have h := WeightedALT.weighted_ALT hρ hA hB ha hb
  have hbpos : 0 < b := by
    obtain ⟨⟨i0, hi0⟩, -⟩ := hb
    exact hi0 ▸ hρ.eigenvalues_pos i0
  have hapos : 0 < a := lt_of_lt_of_le hbpos (hb.2 ha.1)
  rw [pow_two (CFC.sqrt B * A * CFC.sqrt B), pow_two A, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at h
  linarith

/-- Both sides are real: their imaginary parts vanish. -/
theorem sides_real {ρ A B : Matrix n n ℂ} (hρ : ρ.PosDef) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (ρ * (CFC.sqrt B * A * CFC.sqrt B) ^ 2).trace.im = 0 ∧ (ρ * (B * A ^ 2 * B)).trace.im = 0 :=
  ⟨(Complex.nonneg_iff.mp (WeightedALT.trace_left_nonneg hρ.posSemidef hA.isHermitian
      (CFC.sqrt_nonneg B).posSemidef.isHermitian)).2.symm,
   (Complex.nonneg_iff.mp (WeightedALT.trace_right_nonneg hρ.posSemidef hA.isHermitian
      hB.isHermitian)).2.symm⟩

end WeightedALT
