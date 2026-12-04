import GaussianThermometry.Core

/-!
# The N′-mode bound holds

From the paper's Lagrangian form to the real form of `Core.lean`: P = A_q and Q = A_p are the
position and momentum columns of A, so A V Aᵀ = P N Pᵀ + Q N Qᵀ and A Ω Aᵀ = P Qᵀ − Q Pᵀ. The
covariance C = A V Aᵀ is invertible because xᵀCx ≥ |Aᵀx|² = |x|² (V ≥ 1 and A Aᵀ = 1), so the
inverse in F = ½ Tr[(C⁻¹∂C)²] is a true inverse. With Z = C⁻¹ ∂C C⁻¹, both Tr(∂C Z) and
Tr(CZCZ) equal T = Tr[(C⁻¹∂C)²] = 2F, and the core lemma gives T² ≤ 2k S T with
S = Σᵢ μᵢ²/Γ(νᵢ) ≥ 0, hence T ≤ 2kS and F ≤ kS.
-/

open Matrix

namespace GaussianThermometry

variable {n : ℕ}

/-- The position columns A_q of A. -/
def qcols (A : Matrix (Fin n) (Fin 2 × Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a k => A a (0, k)

/-- The momentum columns A_p of A. -/
def pcols (A : Matrix (Fin n) (Fin 2 × Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a k => A a (1, k)

lemma blockScalar_eq (x : Fin n → ℝ) :
    blockScalar x = diagonal fun p : Fin 2 × Fin n => x p.2 := by
  ext ⟨r, i⟩ ⟨s, j⟩
  simp only [blockScalar, blockDiagonal_apply, diagonal_apply, Prod.mk.injEq]
  by_cases h : i = j <;> by_cases h' : r = s <;> simp [h, h']

lemma blockScalar_transpose (x : Fin n → ℝ) : (blockScalar x)ᵀ = blockScalar x := by
  rw [blockScalar_eq, diagonal_transpose]

lemma mul_diag_eq {m k : Type*} [Fintype k] [DecidableEq k] (A : Matrix m k ℝ) (d : k → ℝ) :
    A * diagonal d = Matrix.of fun i j => A i j * d j := by
  ext i j; simp [mul_diagonal]

/-- A V Bᵀ = A_q N B_qᵀ + A_p N B_pᵀ for V = ⊕ᵢ xᵢ I₂ and N = diag x. -/
lemma cov_eq (A B : Matrix (Fin n) (Fin 2 × Fin n) ℝ) (x : Fin n → ℝ) :
    A * blockScalar x * Bᵀ
      = qcols A * diagonal x * (qcols B)ᵀ + pcols A * diagonal x * (pcols B)ᵀ := by
  simp only [blockScalar_eq, mul_diag_eq]
  ext a b
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, qcols, pcols]

lemma mul_Ω (A : Matrix (Fin n) (Fin 2 × Fin n) ℝ) :
    A * Ω n = Matrix.of fun a (p : Fin 2 × Fin n) =>
      if p.1 = 0 then -A a (1, p.2) else A a (0, p.2) := by
  ext a ⟨r, k⟩
  simp only [Matrix.mul_apply, Ω, blockDiagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.of_apply]
  fin_cases r <;> simp [J]

/-- The isotropy A Ω Aᵀ = 0 says A_q A_pᵀ = A_p A_qᵀ. -/
lemma iso_of (A : Matrix (Fin n) (Fin 2 × Fin n) ℝ) (h : A * Ω n * Aᵀ = 0) :
    qcols A * (pcols A)ᵀ = pcols A * (qcols A)ᵀ := by
  ext a b
  have h' := congrFun (congrFun h a) b
  rw [mul_Ω] at h'
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.zero_apply, qcols, pcols] at h' ⊢
  simp [Finset.sum_neg_distrib] at h'
  linarith

/-- The covariance C = A V Aᵀ is invertible: xᵀCx ≥ |Aᵀx|² = |x|². -/
theorem cov_isUnit (A : Matrix (Fin n) (Fin 2 × Fin n) ℝ) (hA : A * Aᵀ = 1) (ν : Fin n → ℝ)
    (hν : ∀ i, 1 ≤ ν i) : IsUnit (A * blockScalar ν * Aᵀ).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hCv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have quad : ∀ M : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ,
      v ⬝ᵥ ((A * M * Aᵀ) *ᵥ v) = (Aᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Aᵀ *ᵥ v)) := by
    intro M
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have h1 := quad (blockScalar ν)
  have h2 := quad 1
  rw [hCv, dotProduct_zero, blockScalar_eq] at h1
  rw [Matrix.mul_one, hA, one_mulVec, one_mulVec] at h2
  simp only [dotProduct, mulVec_diagonal] at h1 h2
  have hle : ∑ p, (Aᵀ *ᵥ v) p * (Aᵀ *ᵥ v) p ≤ ∑ p, (Aᵀ *ᵥ v) p * (ν p.2 * (Aᵀ *ᵥ v) p) :=
    Finset.sum_le_sum fun p _ => by nlinarith [hν p.2, mul_self_nonneg ((Aᵀ *ᵥ v) p)]
  have hvv : ∑ i, v i * v i = 0 := by
    have : 0 ≤ ∑ i, v i * v i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  apply hv
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)).1 hvv
  funext i
  simpa using this i (Finset.mem_univ i)

/-- The main theorem, for every number of modes n (ancillas are modes with ν = 1 and μ = 0):
F ≤ (4 − 2√2) Σᵢ μᵢ²/Γ(νᵢ). -/
theorem fisher_le (ν μ : Fin n → ℝ) (hν : ∀ i, 1 ≤ ν i) (A : Matrix (Fin n) (Fin 2 × Fin n) ℝ)
    (hA : A * Aᵀ = 1) (hΩ : A * Ω n * Aᵀ = 0) :
    fisher A ν μ ≤ (4 - 2 * Real.sqrt 2) * ∑ i, μ i ^ 2 / Γ (ν i) := by
  have hunit := cov_isUnit A hA ν hν
  obtain ⟨C, hCdef⟩ : ∃ C, C = A * blockScalar ν * Aᵀ := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = A * blockScalar μ * Aᵀ := ⟨_, rfl⟩
  rw [← hCdef] at hunit
  have hCPQ : C = qcols A * diagonal ν * (qcols A)ᵀ + pcols A * diagonal ν * (pcols A)ᵀ := by
    rw [hCdef]; exact cov_eq A A ν
  have hDPQ : D = qcols A * diagonal μ * (qcols A)ᵀ + pcols A * diagonal μ * (pcols A)ᵀ := by
    rw [hDdef]; exact cov_eq A A μ
  have hCT : Cᵀ = C := by
    rw [hCdef, transpose_mul, transpose_mul, transpose_transpose, blockScalar_transpose,
      Matrix.mul_assoc]
  have hDT : Dᵀ = D := by
    rw [hDdef, transpose_mul, transpose_mul, transpose_transpose, blockScalar_transpose,
      Matrix.mul_assoc]
  have hZ : (C⁻¹ * D * C⁻¹)ᵀ = C⁻¹ * D * C⁻¹ := by
    rw [transpose_mul, transpose_mul, transpose_nonsing_inv, hCT, hDT, Matrix.mul_assoc]
  have hcore := core (qcols A) (pcols A) (C⁻¹ * D * C⁻¹) ν μ hν (iso_of A hΩ) hZ
  rw [← hCPQ, ← hDPQ] at hcore
  have hCC : C * C⁻¹ = 1 := mul_nonsing_inv C hunit
  have cancel : ∀ B, C * (C⁻¹ * B) = B := fun B => by
    rw [← Matrix.mul_assoc, hCC, Matrix.one_mul]
  have e1 : C * (C⁻¹ * D * C⁻¹) * C * (C⁻¹ * D * C⁻¹) = D * (C⁻¹ * D * C⁻¹) := by
    simp only [Matrix.mul_assoc, cancel]
  rw [e1] at hcore
  have htr : trace ((C⁻¹ * D) ^ 2) = trace (D * (C⁻¹ * D * C⁻¹)) := by
    rw [sq]; simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm C⁻¹]
    simp only [Matrix.mul_assoc]
  have hS : 0 ≤ ∑ i, μ i ^ 2 / Γ (ν i) :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (Γ_pos (hν i)).le
  have hK : 0 ≤ 2 * (4 - 2 * Real.sqrt 2) * ∑ i, μ i ^ 2 / Γ (ν i) :=
    mul_nonneg (mul_nonneg (by norm_num) k_pos.le) hS
  have hT : trace (D * (C⁻¹ * D * C⁻¹)) ≤ 2 * (4 - 2 * Real.sqrt 2) * ∑ i, μ i ^ 2 / Γ (ν i) := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    have hpos : 0 < trace (D * (C⁻¹ * D * C⁻¹)) := lt_of_le_of_lt hK hlt
    have := mul_lt_mul_of_pos_right hlt hpos
    nlinarith
  unfold fisher
  rw [← hCdef, ← hDdef, htr]
  linarith

/-- The statement left open in arXiv:2610.02625v1 holds. -/
theorem multimodeBound : MultimodeBound :=
  fun _ _ ν μ hν A hA hΩ => fisher_le ν μ hν A hA hΩ

/-- The hypotheses can be met for every n: one homodyne on the position quadrature of each mode
(A = [I | 0]) has orthonormal isotropic rows. -/
def homodyne (n : ℕ) : Matrix (Fin n) (Fin 2 × Fin n) ℝ :=
  Matrix.of fun a p => if p.1 = 0 ∧ p.2 = a then 1 else 0

theorem homodyne_lagrangian :
    homodyne n * (homodyne n)ᵀ = 1 ∧ homodyne n * Ω n * (homodyne n)ᵀ = 0 := by
  have hq : qcols (homodyne n) = 1 := by
    ext a k
    by_cases h : a = k
    · subst h; simp [qcols, homodyne]
    · simp [qcols, homodyne, h, Ne.symm h]
  have hp : pcols (homodyne n) = 0 := by
    ext a k; simp [pcols, homodyne]
  have h1 : blockScalar (fun _ : Fin n => (1 : ℝ)) = 1 := by
    rw [blockScalar_eq]; exact diagonal_one
  constructor
  · have := cov_eq (homodyne n) (homodyne n) (fun _ => 1)
    rw [h1, Matrix.mul_one, hq, hp] at this
    rw [this]; simp
  · ext a b
    rw [mul_Ω]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.zero_apply, homodyne]
    simp
end GaussianThermometry
