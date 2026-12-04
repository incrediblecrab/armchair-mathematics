import GaussianThermometry.Scalar

/-!
# The core inequality, in real form

Split A into its position and momentum columns, P = A_q and Q = A_p (square n × n). Then
C = P N Pᵀ + Q N Qᵀ and ∂C = P M Pᵀ + Q M Qᵀ with N = diag ν and M = diag μ, A Aᵀ = 1 reads
P Pᵀ + Q Qᵀ = 1, and A Ω Aᵀ = 0 reads P Qᵀ = Q Pᵀ. (These are the real and imaginary parts of
U U† = 1 for U = P + iQ.) For a real symmetric Z put X = PᵀZP, Y = QᵀZQ, W = PᵀZQ. Then

* Tr(∂C Z) = Σᵢ μᵢ hᵢ with hᵢ = Xᵢᵢ + Yᵢᵢ (the diagonal of H = U†ZU);
* Tr(CZCZ) = Σᵢⱼ νᵢνⱼ (Xᵢⱼ² + Yᵢⱼ² + Wᵢⱼ² + Wⱼᵢ²), which is ½ Σᵢⱼ νᵢνⱼ(|Hᵢⱼ|² + |Sᵢⱼ|²)
  with S = U†ZŪ;
* XY = WW (from P Qᵀ = Q Pᵀ), which says that S and H have the same row norms (S S† = H²).

From these, Σᵢ Γ(νᵢ) hᵢ² ≤ 2k Tr(CZCZ), and Cauchy–Schwarz gives
(Tr ∂C Z)² ≤ 2k (Σᵢ μᵢ²/Γ(νᵢ)) Tr(CZCZ) for every real symmetric Z.
-/

open Matrix

namespace GaussianThermometry

variable {n : ℕ}

/-- |Hᵢⱼ|², written with X = PᵀZP, Y = QᵀZQ, W = PᵀZQ. -/
noncomputable def hsq (X Y W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  (X i j + Y i j) ^ 2 + (W i j - W j i) ^ 2

/-- |Sᵢⱼ|², written with X = PᵀZP, Y = QᵀZQ, W = PᵀZQ. -/
noncomputable def ssq (X Y W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  (X i j - Y i j) ^ 2 + (W i j + W j i) ^ 2

/-- The weighted sum bound, with no matrices left: if X and Y are symmetric and
Σⱼ XᵢⱼYⱼᵢ = Σⱼ WᵢⱼWⱼᵢ for every i, and dᵢ + dⱼ ≤ 2νᵢνⱼ, then
Σᵢ (νᵢ² + dᵢ)(Xᵢᵢ + Yᵢᵢ)² ≤ 2 Σᵢⱼ νᵢνⱼ (Xᵢⱼ² + Yᵢⱼ² + Wᵢⱼ² + Wⱼᵢ²). -/
theorem sum_bound (ν d : Fin n → ℝ) (X Y W : Matrix (Fin n) (Fin n) ℝ)
    (hν : ∀ i, 0 ≤ ν i) (hd : ∀ i, 0 ≤ d i) (hdν : ∀ i j, d i + d j ≤ 2 * ν i * ν j)
    (hX : ∀ i j, X i j = X j i) (hY : ∀ i j, Y i j = Y j i)
    (hkey : ∀ i, ∑ j, X i j * Y j i = ∑ j, W i j * W j i) :
    ∑ i, (ν i ^ 2 + d i) * (X i i + Y i i) ^ 2 ≤
      2 * ∑ i, ∑ j, ν i * ν j * (X i j ^ 2 + Y i j ^ 2 + W i j ^ 2 + W j i ^ 2) := by
  have hsplit : ∀ i j, 2 * (X i j ^ 2 + Y i j ^ 2 + W i j ^ 2 + W j i ^ 2)
      = hsq X Y W i j + ssq X Y W i j := by
    intro i j; simp only [hsq, ssq]; ring
  have hss_symm : ∀ i j, ssq X Y W i j = ssq X Y W j i := by
    intro i j; simp only [ssq]; rw [hX i j, hY i j]; ring
  have hrow : ∀ i, ∑ j, ssq X Y W i j = ∑ j, hsq X Y W i j := by
    intro i
    have e : ∀ j, ssq X Y W i j - hsq X Y W i j = 4 * (W i j * W j i) - 4 * (X i j * Y j i) := by
      intro j; simp only [ssq, hsq]; rw [hY i j]; ring
    have h0 : ∑ j, (ssq X Y W i j - hsq X Y W i j) = 0 := by
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hkey i, sub_self]
    rw [Finset.sum_sub_distrib] at h0
    linarith
  have hhs_nn : ∀ i j, 0 ≤ hsq X Y W i j := fun i j => by unfold hsq; positivity
  have hss_nn : ∀ i j, 0 ≤ ssq X Y W i j := fun i j => by unfold ssq; positivity
  have hdiag : ∀ i, hsq X Y W i i = (X i i + Y i i) ^ 2 := by intro i; simp [hsq]
  -- the H part: keep the diagonal terms
  have p1 : ∑ i, ν i ^ 2 * (X i i + Y i i) ^ 2 ≤ ∑ i, ∑ j, ν i * ν j * hsq X Y W i j := by
    apply Finset.sum_le_sum
    intro i _
    calc ν i ^ 2 * (X i i + Y i i) ^ 2 = ν i * ν i * hsq X Y W i i := by rw [hdiag]; ring
      _ ≤ ∑ j, ν i * ν j * hsq X Y W i j :=
        Finset.single_le_sum (f := fun j => ν i * ν j * hsq X Y W i j)
          (fun j _ => mul_nonneg (mul_nonneg (hν i) (hν j)) (hhs_nn i j)) (Finset.mem_univ i)
  -- the S part: νᵢνⱼ ≥ (dᵢ + dⱼ)/2, symmetry of |Sᵢⱼ|, and equal row norms
  have hswap : ∑ i, ∑ j, d j * ssq X Y W i j = ∑ i, ∑ j, d i * ssq X Y W i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hss_symm j i]
  have hhalf : ∑ i, ∑ j, (d i + d j) / 2 * ssq X Y W i j
      = (∑ i, ∑ j, d i * ssq X Y W i j + ∑ i, ∑ j, d j * ssq X Y W i j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hrow' : ∑ i, ∑ j, d i * ssq X Y W i j = ∑ i, d i * ∑ j, hsq X Y W i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hrow i]
  have p2a : ∑ i, d i * (X i i + Y i i) ^ 2 ≤ ∑ i, d i * ∑ j, hsq X Y W i j := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hd i)
    rw [← hdiag i]
    exact Finset.single_le_sum (f := fun j => hsq X Y W i j) (fun j _ => hhs_nn i j)
      (Finset.mem_univ i)
  have p2b : ∑ i, ∑ j, (d i + d j) / 2 * ssq X Y W i j ≤ ∑ i, ∑ j, ν i * ν j * ssq X Y W i j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (by linarith [hdν i j]) (hss_nn i j)
  have e2 : 2 * ∑ i, ∑ j, ν i * ν j * (X i j ^ 2 + Y i j ^ 2 + W i j ^ 2 + W j i ^ 2)
      = ∑ i, ∑ j, ν i * ν j * hsq X Y W i j + ∑ i, ∑ j, ν i * ν j * ssq X Y W i j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add, ← hsplit i j]; ring
  have e3 : ∑ i, (ν i ^ 2 + d i) * (X i i + Y i i) ^ 2
      = ∑ i, ν i ^ 2 * (X i i + Y i i) ^ 2 + ∑ i, d i * (X i i + Y i i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e3, e2]
  linarith [hswap, hhalf, hrow']

/-- Weighted Cauchy–Schwarz: (Σ μᵢhᵢ)² ≤ (Σ μᵢ²/gᵢ)(Σ gᵢhᵢ²) for gᵢ > 0. -/
theorem weighted_cauchy_schwarz (μ g h : Fin n → ℝ) (hg : ∀ i, 0 < g i) :
    (∑ i, μ i * h i) ^ 2 ≤ (∑ i, μ i ^ 2 / g i) * (∑ i, g i * h i ^ 2) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => μ i / Real.sqrt (g i))
    (fun i => Real.sqrt (g i) * h i)
  have e1 : ∀ i, μ i / Real.sqrt (g i) * (Real.sqrt (g i) * h i) = μ i * h i := by
    intro i
    have : Real.sqrt (g i) ≠ 0 := (Real.sqrt_pos.2 (hg i)).ne'
    field_simp
  have e2 : ∀ i, (μ i / Real.sqrt (g i)) ^ 2 = μ i ^ 2 / g i := by
    intro i; rw [div_pow, Real.sq_sqrt (hg i).le]
  have e3 : ∀ i, (Real.sqrt (g i) * h i) ^ 2 = g i * h i ^ 2 := by
    intro i; rw [mul_pow, Real.sq_sqrt (hg i).le]
  simpa only [e1, e2, e3] using this

/-- Tr(diag(ν) A diag(ν) B) = Σᵢⱼ νᵢνⱼ Aᵢⱼ Bⱼᵢ. -/
lemma trace_diag_mul (ν : Fin n → ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    trace (diagonal ν * A * diagonal ν * B) = ∑ i, ∑ j, ν i * ν j * (A i j * B j i) := by
  have h : diagonal ν * A * diagonal ν = Matrix.of fun i j => ν i * A i j * ν j := by
    ext i j; simp [mul_diagonal, diagonal_mul]
  rw [h]
  simp only [trace, diag, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Tr(diag(μ) A) = Σᵢ μᵢ Aᵢᵢ. -/
lemma trace_diag_mul' (μ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    trace (diagonal μ * A) = ∑ i, μ i * A i i := by
  simp [trace, diagonal_mul]

lemma symm_entries (P Z : Matrix (Fin n) (Fin n) ℝ) (hZ : Zᵀ = Z) (i j : Fin n) :
    (Pᵀ * Z * P) i j = (Pᵀ * Z * P) j i := by
  have h : (Pᵀ * Z * P)ᵀ = Pᵀ * Z * P := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hZ, Matrix.mul_assoc]
  have h' := congrFun (congrFun h j) i
  rw [Matrix.transpose_apply] at h'
  exact h'

lemma transpose_entries (P Q Z : Matrix (Fin n) (Fin n) ℝ) (hZ : Zᵀ = Z) (i j : Fin n) :
    (Qᵀ * Z * P) i j = (Pᵀ * Z * Q) j i := by
  have h : (Pᵀ * Z * Q)ᵀ = Qᵀ * Z * P := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hZ, Matrix.mul_assoc]
  rw [← h, Matrix.transpose_apply]

/-- Tr(∂C Z) = Σᵢ μᵢ (Xᵢᵢ + Yᵢᵢ). -/
theorem trace_response (P Q Z : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) :
    trace ((P * diagonal μ * Pᵀ + Q * diagonal μ * Qᵀ) * Z)
      = ∑ i, μ i * ((Pᵀ * Z * P) i i + (Qᵀ * Z * Q) i i) := by
  have t1 : trace (P * diagonal μ * Pᵀ * Z) = trace (diagonal μ * (Pᵀ * Z * P)) := by
    simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm P]; simp only [Matrix.mul_assoc]
  have t2 : trace (Q * diagonal μ * Qᵀ * Z) = trace (diagonal μ * (Qᵀ * Z * Q)) := by
    simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm Q]; simp only [Matrix.mul_assoc]
  rw [add_mul, trace_add, t1, t2, trace_diag_mul', trace_diag_mul', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Tr(CZCZ) = Σᵢⱼ νᵢνⱼ (Xᵢⱼ² + Yᵢⱼ² + Wᵢⱼ² + Wⱼᵢ²) for real symmetric Z. -/
theorem trace_quadratic (P Q Z : Matrix (Fin n) (Fin n) ℝ) (ν : Fin n → ℝ) (hZ : Zᵀ = Z) :
    trace ((P * diagonal ν * Pᵀ + Q * diagonal ν * Qᵀ) * Z *
        (P * diagonal ν * Pᵀ + Q * diagonal ν * Qᵀ) * Z)
      = ∑ i, ∑ j, ν i * ν j * ((Pᵀ * Z * P) i j ^ 2 + (Qᵀ * Z * Q) i j ^ 2
          + (Pᵀ * Z * Q) i j ^ 2 + (Pᵀ * Z * Q) j i ^ 2) := by
  have hexp : (P * (diagonal ν) * Pᵀ + Q * (diagonal ν) * Qᵀ) * Z * (P * (diagonal ν) * Pᵀ + Q * (diagonal ν) * Qᵀ) * Z
      = P * (diagonal ν) * Pᵀ * Z * (P * (diagonal ν) * Pᵀ) * Z + P * (diagonal ν) * Pᵀ * Z * (Q * (diagonal ν) * Qᵀ) * Z
        + (Q * (diagonal ν) * Qᵀ * Z * (P * (diagonal ν) * Pᵀ) * Z + Q * (diagonal ν) * Qᵀ * Z * (Q * (diagonal ν) * Qᵀ) * Z) := by
    simp only [add_mul, mul_add]
    abel
  have t1 : trace (P * (diagonal ν) * Pᵀ * Z * (P * (diagonal ν) * Pᵀ) * Z)
      = trace ((diagonal ν) * (Pᵀ * Z * P) * (diagonal ν) * (Pᵀ * Z * P)) := by
    simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm P]; simp only [Matrix.mul_assoc]
  have t2 : trace (P * (diagonal ν) * Pᵀ * Z * (Q * (diagonal ν) * Qᵀ) * Z)
      = trace ((diagonal ν) * (Pᵀ * Z * Q) * (diagonal ν) * (Qᵀ * Z * P)) := by
    simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm P]; simp only [Matrix.mul_assoc]
  have t3 : trace (Q * (diagonal ν) * Qᵀ * Z * (P * (diagonal ν) * Pᵀ) * Z)
      = trace ((diagonal ν) * (Qᵀ * Z * P) * (diagonal ν) * (Pᵀ * Z * Q)) := by
    simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm Q]; simp only [Matrix.mul_assoc]
  have t4 : trace (Q * (diagonal ν) * Qᵀ * Z * (Q * (diagonal ν) * Qᵀ) * Z)
      = trace ((diagonal ν) * (Qᵀ * Z * Q) * (diagonal ν) * (Qᵀ * Z * Q)) := by
    simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm Q]; simp only [Matrix.mul_assoc]
  rw [hexp, trace_add, trace_add, trace_add, t1, t2, t3, t4, trace_diag_mul, trace_diag_mul,
    trace_diag_mul, trace_diag_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [symm_entries P Z hZ j i, symm_entries Q Z hZ j i, transpose_entries P Q Z hZ j i,
    transpose_entries P Q Z hZ i j]
  ring

/-- The core lemma: for P Qᵀ = Q Pᵀ, widths νᵢ ≥ 1 and every real symmetric Z,
(Tr ∂C Z)² ≤ 2k (Σᵢ μᵢ²/Γ(νᵢ)) Tr(CZCZ). -/
theorem core (P Q Z : Matrix (Fin n) (Fin n) ℝ) (ν μ : Fin n → ℝ) (hν : ∀ i, 1 ≤ ν i)
    (hiso : P * Qᵀ = Q * Pᵀ) (hZ : Zᵀ = Z) :
    trace ((P * diagonal μ * Pᵀ + Q * diagonal μ * Qᵀ) * Z) ^ 2 ≤
      2 * (4 - 2 * Real.sqrt 2) * (∑ i, μ i ^ 2 / Γ (ν i)) *
        trace ((P * diagonal ν * Pᵀ + Q * diagonal ν * Qᵀ) * Z *
          (P * diagonal ν * Pᵀ + Q * diagonal ν * Qᵀ) * Z) := by
  rw [trace_response, trace_quadratic P Q Z ν hZ]
  set X := Pᵀ * Z * P with hXdef
  set Y := Qᵀ * Z * Q with hYdef
  set W := Pᵀ * Z * Q with hWdef
  have hXY : X * Y = W * W := by
    calc X * Y = Pᵀ * Z * (P * Qᵀ) * Z * Q := by simp only [X, Y, Matrix.mul_assoc]
      _ = Pᵀ * Z * (Q * Pᵀ) * Z * Q := by rw [hiso]
      _ = W * W := by simp only [W, Matrix.mul_assoc]
  have hkey : ∀ i, ∑ j, X i j * Y j i = ∑ j, W i j * W j i := by
    intro i
    have := congrFun (congrFun hXY i) i
    simpa [Matrix.mul_apply] using this
  have hS := sum_bound ν (fun i => dd (ν i)) X Y W (fun i => by linarith [hν i])
    (fun i => dd_nonneg _) (fun i j => dd_add_le (hν i) (hν j))
    (symm_entries P Z hZ) (symm_entries Q Z hZ) hkey
  beta_reduce at hS
  set T := ∑ i, ∑ j, ν i * ν j * (X i j ^ 2 + Y i j ^ 2 + W i j ^ 2 + W j i ^ 2)
  have hk := k_pos
  have hΓ : ∑ i, Γ (ν i) * (X i i + Y i i) ^ 2
      ≤ (4 - 2 * Real.sqrt 2) * ∑ i, (ν i ^ 2 + dd (ν i)) * (X i i + Y i i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Γ_le_k_mul (ν i)) (sq_nonneg _)
  have hcs := weighted_cauchy_schwarz μ (fun i => Γ (ν i)) (fun i => X i i + Y i i)
    (fun i => Γ_pos (hν i))
  have hSnn : 0 ≤ ∑ i, μ i ^ 2 / Γ (ν i) :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (Γ_pos (hν i)).le
  have h2 : ∑ i, Γ (ν i) * (X i i + Y i i) ^ 2 ≤ 2 * (4 - 2 * Real.sqrt 2) * T := by
    have := mul_le_mul_of_nonneg_left hS hk.le
    linarith
  calc (∑ i, μ i * (X i i + Y i i)) ^ 2
      ≤ (∑ i, μ i ^ 2 / Γ (ν i)) * ∑ i, Γ (ν i) * (X i i + Y i i) ^ 2 := hcs
    _ ≤ (∑ i, μ i ^ 2 / Γ (ν i)) * (2 * (4 - 2 * Real.sqrt 2) * T) :=
        mul_le_mul_of_nonneg_left h2 hSnn
    _ = 2 * (4 - 2 * Real.sqrt 2) * (∑ i, μ i ^ 2 / Γ (ν i)) * T := by ring

end GaussianThermometry
