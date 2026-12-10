import Mathlib

/-!
# A Kantorovich upper bound for the subadditivity constant of the square root

Source: arXiv:2610.34388v1, Section 5.10 and Section 11.2(4).  For a positive definite `ρ` in
`M_n(ℂ)` the paper puts `φ = Tr(ρ ·)` and
`c_p^T(ρ) = sup_{A, B ≥ 0} φ((A + B)^p) / (φ(A^p) + φ(B^p))`,
and proves `t_p(κ) ≤ c_p^T(ρ) ≤ (1 + κ) / 2` (Theorem 5.40(c)), `κ = λ_max(ρ) / λ_min(ρ)`.

This file proves, for `p = 1/2` and every `n`, the sharper upper bound
`c_{1/2}^T(ρ) ≤ (κ + 1) / (2 √κ)`  (the Kantorovich constant `G(κ)` of the paper)  (`cT_le`,
from `subadd_sqrt`). `constant_one_fails` shows that the constant 1 fails at `ρ = diag(9, 1)`,
and `kantorovich_le` that the new constant is at most the paper's `(1 + κ) / 2`.
The conjectured value `t_{1/2}(κ)` (Section 11.2(4)) is not proved here.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace WeightedALT.Subadditivity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Helpers -/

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
/-- The trace of a product of two Hermitian matrices is real, so the real parts used below are the
traces themselves. -/
lemma trace_mul_im_eq_zero {P Q : Matrix n n ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (P * Q).trace.im = 0 := by
  have h : star (P * Q).trace = (P * Q).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hP.eq, hQ.eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp ((starRingEnd_apply _).trans h)

/-- If `a ≤ b + ε r` for every `ε > 0`, then `a ≤ b`. -/
lemma le_of_forall_eps {a b r : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε * r) : a ≤ b := by
  by_contra hcon
  rw [not_le] at hcon
  have hr : (0 : ℝ) < 2 * (|r| + 1) := by positivity
  have hne : (2 : ℝ) * (|r| + 1) ≠ 0 := hr.ne'
  obtain ⟨ε, hε, hεeq⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (2 * (|r| + 1)) = a - b :=
    ⟨(a - b) / (2 * (|r| + 1)), div_pos (by linarith) hr, by field_simp⟩
  have h1 := h ε hε
  have h2 : ε * r ≤ ε * (|r| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self r]) hε.le
  nlinarith

/-! ### The three trace inequalities -/

/-- **Parallel-sum step.** If `N` is a two-sided inverse of `S + T'` with `S, T' ≥ 0`, then
`Tr(S N S) ≤ Tr S`.  Indeed `S - S N S = S N T' N S + T' N S N T'`. -/
lemma trace_mul_inv_mul_le {S T' N : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T'.PosSemidef)
    (hN : N.IsHermitian) (hNL : N * (S + T') = 1) (hLN : (S + T') * N = 1) :
    (S * N * S).trace.re ≤ S.trace.re := by
  have h1 : S * N * T' = S - S * N * S := by
    have e : S * N * T' = S * (N * (S + T')) - S * N * S := by noncomm_ring
    rw [e, hNL, Matrix.mul_one]
  have h2 : T' * N * S = S - S * N * S := by
    have e : T' * N * S = (S + T') * N * S - S * N * S := by noncomm_ring
    rw [e, hLN, Matrix.one_mul]
  have hid : S * N * T' * (N * S) + T' * N * S * (N * T') = S - S * N * S := by
    rw [h1, h2, ← Matrix.mul_add, ← Matrix.mul_add, hNL, Matrix.mul_one]
  have p1 : ((N * S)ᴴ * T' * (N * S)).PosSemidef := hT.conjTranspose_mul_mul_same (N * S)
  have p2 : ((N * T')ᴴ * S * (N * T')).PosSemidef := hS.conjTranspose_mul_mul_same (N * T')
  rw [conjTranspose_mul, hN.eq, hS.isHermitian.eq] at p1
  rw [conjTranspose_mul, hN.eq, hT.isHermitian.eq] at p2
  have t1 := (Complex.nonneg_iff.mp p1.trace_nonneg).1
  have t2 := (Complex.nonneg_iff.mp p2.trace_nonneg).1
  have ht := congrArg (fun W : Matrix n n ℂ => W.trace.re) hid
  simp only [trace_add, trace_sub, Complex.add_re, Complex.sub_re] at ht
  linarith

/-- **Completing the square.** For Hermitian `K`, `X`, positive semidefinite `L` with Hermitian
two-sided inverse `N`, and real `s`:
`0 ≤ Tr((K - s X N) L (K - s X N)ᴴ) = Tr(K L K) - 2 s Tr(K X) + s² Tr(N X²)`. -/
lemma quad {K X L N : Matrix n n ℂ} (hK : K.IsHermitian) (hX : X.IsHermitian) (hL : L.PosSemidef)
    (hN : N.IsHermitian) (hNL : N * L = 1) (hLN : L * N = 1) (s : ℝ) :
    2 * s * (K * X).trace.re ≤ (K * L * K).trace.re + s * s * (N * (X * X)).trace.re := by
  have hZH : (K - (s : ℂ) • (X * N))ᴴ = K - (s : ℂ) • (N * X) := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, hK.eq, hX.eq, hN.eq]
    simp
  have h0 : 0 ≤ ((K - (s : ℂ) • (X * N)) * L * (K - (s : ℂ) • (X * N))ᴴ).trace :=
    (hL.mul_mul_conjTranspose_same _).trace_nonneg
  have a1 : K * L * (N * X) = K * X := by
    rw [Matrix.mul_assoc K L, ← Matrix.mul_assoc L N X, hLN, Matrix.one_mul]
  have a2 : X * N * L * K = X * K := by
    rw [Matrix.mul_assoc X N L, hNL, Matrix.mul_one]
  have a3 : X * N * L * (N * X) = X * N * X := by
    rw [Matrix.mul_assoc X N L, hNL, Matrix.mul_one, ← Matrix.mul_assoc X N X]
  have hexp : ((K - (s : ℂ) • (X * N)) * L * (K - (s : ℂ) • (X * N))ᴴ).trace
      = (K * L * K).trace - (s : ℂ) * (K * X).trace - (s : ℂ) * (X * K).trace
        + ((s * s : ℝ) : ℂ) * (X * N * X).trace := by
    rw [hZH]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      smul_smul, a1, a2, a3, trace_sub, trace_smul, smul_eq_mul]
    push_cast
    ring
  rw [hexp] at h0
  have h1 := (Complex.nonneg_iff.mp h0).1
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at h1
  have c1 : (X * K).trace = (K * X).trace := Matrix.trace_mul_comm X K
  have c2 : (X * N * X).trace = (N * (X * X)).trace := by
    rw [Matrix.mul_assoc X N X, Matrix.trace_mul_comm X (N * X), Matrix.mul_assoc N X X]
  rw [c1, c2] at h1
  linarith

/-- **Kantorovich step in trace form.** If `(m + M) ρ - ρ² - m M ≥ 0` (that is,
`(ρ - m)(M - ρ) ≥ 0`) and `S ≥ 0`, then `Tr(ρ S ρ) ≤ (m + M) Tr(ρ S) - m M Tr S`. -/
lemma kant_trace {ρ S : Matrix n n ℂ} {m M : ℝ}
    (hk : (((m + M : ℝ) : ℂ) • ρ - ρ * ρ - ((m * M : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef)
    (hS : S.PosSemidef) :
    (ρ * S * ρ).trace.re ≤ (m + M) * (ρ * S).trace.re - m * M * S.trace.re := by
  have h0 := trace_mul_nonneg hk hS
  have c : (ρ * ρ * S).trace = (ρ * S * ρ).trace := by
    rw [Matrix.mul_assoc ρ ρ S, Matrix.trace_mul_comm ρ (ρ * S)]
  have hexp : ((((m + M : ℝ) : ℂ) • ρ - ρ * ρ - ((m * M : ℝ) : ℂ) • (1 : Matrix n n ℂ)) * S).trace
      = ((m + M : ℝ) : ℂ) * (ρ * S).trace - (ρ * S * ρ).trace - ((m * M : ℝ) : ℂ) * S.trace := by
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
      smul_eq_mul, c]
  rw [hexp] at h0
  have h1 := (Complex.nonneg_iff.mp h0).1
  simp only [Complex.sub_re, Complex.re_ofReal_mul] at h1
  linarith

/-- If every eigenvalue of the Hermitian matrix `ρ` lies in `[m, M]`, then
`(m + M) ρ - ρ² - m M = (ρ - m)(M - ρ)` is positive semidefinite. -/
lemma kant_psd {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) {m M : ℝ}
    (h : ∀ i, m ≤ hρ.eigenvalues i ∧ hρ.eigenvalues i ≤ M) :
    (((m + M : ℝ) : ℂ) • ρ - ρ * ρ - ((m * M : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  set U : Matrix n n ℂ := (hρ.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set d : n → ℂ := RCLike.ofReal ∘ hρ.eigenvalues with hd
  have hs : ρ = U * diagonal d * star U := hρ.spectral_theorem
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hρ.eigenvectorUnitary
  have hU' : star U * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have hD : diagonal (fun i => ((m + M : ℝ) : ℂ) * d i - d i * d i - ((m * M : ℝ) : ℂ))
      = ((m + M : ℝ) : ℂ) • diagonal d - diagonal d * diagonal d
        - ((m * M : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_sub,
      diagonal_sub]
    congr 1
    ext i
    simp
  have h2 : (U * diagonal d * star U) * (U * diagonal d * star U)
      = U * (diagonal d * diagonal d) * star U := by
    calc (U * diagonal d * star U) * (U * diagonal d * star U)
        = U * diagonal d * (star U * U) * diagonal d * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal d * diagonal d) * star U := by
          rw [hU', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have h1 : U * (((m + M : ℝ) : ℂ) • diagonal d - diagonal d * diagonal d
        - ((m * M : ℝ) : ℂ) • (1 : Matrix n n ℂ)) * star U
      = ((m + M : ℝ) : ℂ) • (U * diagonal d * star U)
        - (U * diagonal d * star U) * (U * diagonal d * star U)
        - ((m * M : ℝ) : ℂ) • (U * star U) := by
    rw [h2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have key : ((m + M : ℝ) : ℂ) • ρ - ρ * ρ - ((m * M : ℝ) : ℂ) • (1 : Matrix n n ℂ)
      = U * diagonal (fun i => ((m + M : ℝ) : ℂ) * d i - d i * d i - ((m * M : ℝ) : ℂ)) * Uᴴ := by
    rw [hD, ← star_eq_conjTranspose, h1, hU, ← hs]
  rw [key]
  refine (posSemidef_diagonal_iff.mpr (fun i => ?_)).mul_mul_conjTranspose_same U
  have hcast : ((m + M : ℝ) : ℂ) * ((hρ.eigenvalues i : ℝ) : ℂ)
        - ((hρ.eigenvalues i : ℝ) : ℂ) * ((hρ.eigenvalues i : ℝ) : ℂ) - ((m * M : ℝ) : ℂ)
      = (((hρ.eigenvalues i - m) * (M - hρ.eigenvalues i) : ℝ) : ℂ) := by
    push_cast
    ring
  have hi : (0 : ℂ) ≤ ((m + M : ℝ) : ℂ) * ((hρ.eigenvalues i : ℝ) : ℂ)
        - ((hρ.eigenvalues i : ℝ) : ℂ) * ((hρ.eigenvalues i : ℝ) : ℂ) - ((m * M : ℝ) : ℂ) := by
    rw [hcast]
    exact Complex.zero_le_real.mpr
      (mul_nonneg (sub_nonneg.mpr (h i).1) (sub_nonneg.mpr (h i).2))
  exact hi

/-! ### The core inequality -/

/-- **Core inequality.** Let `ρ` be Hermitian with `(ρ - m)(M - ρ) ≥ 0`, `0 < m`, `0 < M`; let
`S, T` be positive semidefinite and `X` Hermitian with `X² = S² + T²`.  Then
`Tr(ρ X) ≤ (m + M) / (2 √(m M)) · (Tr(ρ S) + Tr(ρ T))`. -/
theorem core {ρ S T X : Matrix n n ℂ} {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (hρ : ρ.IsHermitian)
    (hk : (((m + M : ℝ) : ℂ) • ρ - ρ * ρ - ((m * M : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef)
    (hS : S.PosSemidef) (hT : T.PosSemidef) (hX : X.IsHermitian)
    (hXX : X * X = S * S + T * T) :
    (ρ * X).trace.re
      ≤ (m + M) / (2 * Real.sqrt (m * M)) * ((ρ * S).trace.re + (ρ * T).trace.re) := by
  have hmM : 0 < m * M := mul_pos hm hM
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (m * M) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hmM
  have hss : s * s = m * M := by rw [hs]; exact Real.mul_self_sqrt hmM.le
  have kS := kant_trace hk hS
  have kT := kant_trace hk hT
  -- the inequality with `S + T` regularised to `S + T + ε`
  have hreg : ∀ ε : ℝ, 0 < ε → 2 * s * (ρ * X).trace.re
      ≤ (m + M) * ((ρ * S).trace.re + (ρ * T).trace.re) + ε * (ρ * ρ).trace.re := by
    intro ε hε
    have hε1 : ((ε : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
      Matrix.PosDef.one.smul (by exact_mod_cast hε)
    have hTε : (T + (ε : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := hT.add hε1.posSemidef
    have hSε : (S + (ε : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := hS.add hε1.posSemidef
    have hLpd0 : (S + (T + (ε : ℂ) • (1 : Matrix n n ℂ))).PosDef :=
      (hε1.posSemidef_add hT).posSemidef_add hS
    obtain ⟨L, hLdef⟩ : ∃ L : Matrix n n ℂ, L = S + (T + (ε : ℂ) • (1 : Matrix n n ℂ)) :=
      ⟨_, rfl⟩
    have hL : L.PosDef := by rw [hLdef]; exact hLpd0
    have hL2 : L = T + (S + (ε : ℂ) • (1 : Matrix n n ℂ)) := by rw [hLdef]; abel
    have hu : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL.isUnit
    have hNL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hu
    have hLN : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hu
    have hN : (L⁻¹).IsHermitian := hL.inv.isHermitian
    have q := quad hρ hX hL.posSemidef hN hNL hLN s
    have b1 : (S * L⁻¹ * S).trace.re ≤ S.trace.re :=
      trace_mul_inv_mul_le hS hTε hN (by rw [← hLdef]; exact hNL) (by rw [← hLdef]; exact hLN)
    have b2 : (T * L⁻¹ * T).trace.re ≤ T.trace.re :=
      trace_mul_inv_mul_le hT hSε hN (by rw [← hL2]; exact hNL) (by rw [← hL2]; exact hLN)
    have c : ∀ W : Matrix n n ℂ, (L⁻¹ * (W * W)).trace = (W * L⁻¹ * W).trace := by
      intro W
      rw [← Matrix.mul_assoc L⁻¹ W W, Matrix.trace_mul_comm (L⁻¹ * W) W,
        ← Matrix.mul_assoc W L⁻¹ W]
    have e1 : (L⁻¹ * (X * X)).trace = (S * L⁻¹ * S).trace + (T * L⁻¹ * T).trace := by
      rw [hXX, Matrix.mul_add, trace_add, c S, c T]
    have e2 : (ρ * L * ρ).trace
        = (ρ * S * ρ).trace + (ρ * T * ρ).trace + (ε : ℂ) * (ρ * ρ).trace := by
      rw [hLdef]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, trace_add, trace_smul, smul_eq_mul]
      ring
    rw [e1, e2, hss] at q
    simp only [Complex.add_re, Complex.re_ofReal_mul] at q
    have b3 : m * M * ((S * L⁻¹ * S).trace.re + (T * L⁻¹ * T).trace.re)
        ≤ m * M * (S.trace.re + T.trace.re) :=
      mul_le_mul_of_nonneg_left (add_le_add b1 b2) hmM.le
    linarith
  have hfin : 2 * s * (ρ * X).trace.re
      ≤ (m + M) * ((ρ * S).trace.re + (ρ * T).trace.re) := le_of_forall_eps hreg
  rw [← hs, div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * s)]
  linarith

/-! ### The statement in the paper's terms -/

/-- The constant: `(κ + 1) / (2 √κ)` with `κ = a / b` equals `(b + a) / (2 √(b a))`. -/
lemma kappa_const {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b + 1) / (2 * Real.sqrt (a / b)) = (b + a) / (2 * Real.sqrt (b * a)) := by
  have hu : 0 < Real.sqrt (b * a) := Real.sqrt_pos.mpr (mul_pos hb ha)
  have hune : Real.sqrt (b * a) ≠ 0 := hu.ne'
  have hbne : b ≠ 0 := hb.ne'
  have h1 : a / b = (Real.sqrt (b * a) / b) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mul_pos hb ha).le]
    field_simp
  have h2 : 0 ≤ Real.sqrt (b * a) / b := by positivity
  have hsq : Real.sqrt (a / b) = Real.sqrt (b * a) / b :=
    calc Real.sqrt (a / b) = Real.sqrt ((Real.sqrt (b * a) / b) ^ 2) := congrArg Real.sqrt h1
      _ = Real.sqrt (b * a) / b := Real.sqrt_sq h2
  rw [hsq]
  field_simp
  ring

/-- **Upper bound, square roots given as positive semidefinite solutions.**  `ρ` positive
definite with largest eigenvalue `a` and smallest eigenvalue `b`, `κ = a / b`; `S`, `T`, `X` the
positive semidefinite square roots of `A`, `B`, `A + B`.  Then
`Tr(ρ (A+B)^{1/2}) ≤ (κ + 1) / (2 √κ) · (Tr(ρ A^{1/2}) + Tr(ρ B^{1/2}))`. -/
theorem subadd_of_sq {ρ A B S T X : Matrix n n ℂ} (hρ : ρ.PosDef)
    (hS : S.PosSemidef) (hSA : S * S = A) (hT : T.PosSemidef) (hTB : T * T = B)
    (hX : X.PosSemidef) (hXAB : X * X = A + B) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) :
    (ρ * X).trace.re
      ≤ (a / b + 1) / (2 * Real.sqrt (a / b)) * ((ρ * S).trace.re + (ρ * T).trace.re) := by
  obtain ⟨⟨i0, hi0⟩, hbmin⟩ := hb
  have hbpos : 0 < b := hi0 ▸ hρ.eigenvalues_pos i0
  have hab : b ≤ a := hbmin ha.1
  have hapos : 0 < a := lt_of_lt_of_le hbpos hab
  have hk := kant_psd hρ.isHermitian (m := b) (M := a)
    (fun i => ⟨hbmin (Set.mem_range_self i), ha.2 (Set.mem_range_self i)⟩)
  have hc := core hbpos hapos hρ.isHermitian hk hS hT hX.isHermitian
    (by rw [hXAB, hSA, hTB])
  rw [kappa_const hapos hbpos]
  exact hc

/-- **Upper bound in the paper's terms** (arXiv:2610.34388v1, Section 5.10, `p = 1/2`), with
Mathlib's positive square root `CFC.sqrt`. -/
theorem subadd_sqrt {ρ A B : Matrix n n ℂ} (hρ : ρ.PosDef) (hA : A.PosSemidef)
    (hB : B.PosSemidef) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) :
    (ρ * CFC.sqrt (A + B)).trace.re
      ≤ (a / b + 1) / (2 * Real.sqrt (a / b))
        * ((ρ * CFC.sqrt A).trace.re + (ρ * CFC.sqrt B).trace.re) :=
  subadd_of_sq hρ (CFC.sqrt_nonneg A).posSemidef (CFC.sqrt_mul_sqrt_self A hA.nonneg)
    (CFC.sqrt_nonneg B).posSemidef (CFC.sqrt_mul_sqrt_self B hB.nonneg)
    (CFC.sqrt_nonneg (A + B)).posSemidef
    (CFC.sqrt_mul_sqrt_self (A + B) (hA.add hB).nonneg) ha hb

/-- The quotients whose supremum is the paper's `c_{1/2}^T(ρ)` on `M_n(ℂ)`: all
`φ((A+B)^{1/2}) / (φ(A^{1/2}) + φ(B^{1/2}))` with `A, B ≥ 0` and nonzero denominator,
`φ = Tr(ρ ·)`. -/
def quotients (ρ : Matrix n n ℂ) : Set ℝ :=
  {r | ∃ A B : Matrix n n ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      (ρ * CFC.sqrt A).trace.re + (ρ * CFC.sqrt B).trace.re ≠ 0 ∧
      r = (ρ * CFC.sqrt (A + B)).trace.re
        / ((ρ * CFC.sqrt A).trace.re + (ρ * CFC.sqrt B).trace.re)}

/-- The paper's constant `c_{1/2}^T(ρ)` on `M_n(ℂ)`. -/
noncomputable def cT (ρ : Matrix n n ℂ) : ℝ := sSup (quotients ρ)

/-- Every quotient is at most `(κ + 1) / (2 √κ)`. -/
theorem quotient_le {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) {r : ℝ} (hr : r ∈ quotients ρ) :
    r ≤ (a / b + 1) / (2 * Real.sqrt (a / b)) := by
  obtain ⟨A, B, hA, hB, hne, rfl⟩ := hr
  have h := subadd_sqrt hρ hA hB ha hb
  have h0A : 0 ≤ (ρ * CFC.sqrt A).trace.re :=
    (Complex.nonneg_iff.mp (trace_mul_nonneg hρ.posSemidef (CFC.sqrt_nonneg A).posSemidef)).1
  have h0B : 0 ≤ (ρ * CFC.sqrt B).trace.re :=
    (Complex.nonneg_iff.mp (trace_mul_nonneg hρ.posSemidef (CFC.sqrt_nonneg B).posSemidef)).1
  have hpos : 0 < (ρ * CFC.sqrt A).trace.re + (ρ * CFC.sqrt B).trace.re :=
    lt_of_le_of_ne (add_nonneg h0A h0B) (Ne.symm hne)
  rw [div_le_iff₀ hpos]
  exact h

/-- The set of quotients is bounded above, so its supremum is a genuine supremum. -/
theorem bddAbove_quotients {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) : BddAbove (quotients ρ) :=
  ⟨_, fun _ hr => quotient_le hρ ha hb hr⟩

/-- **Main theorem.** `c_{1/2}^T(ρ) ≤ (κ + 1) / (2 √κ)` for every positive definite `ρ` in
`M_n(ℂ)`, where `κ = a / b` is the ratio of the largest to the smallest eigenvalue of `ρ`. -/
theorem cT_le {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) :
    cT ρ ≤ (a / b + 1) / (2 * Real.sqrt (a / b)) := by
  have hbpos : 0 < b := by
    obtain ⟨⟨i0, hi0⟩, -⟩ := hb
    exact hi0 ▸ hρ.eigenvalues_pos i0
  have hapos : 0 < a := lt_of_lt_of_le hbpos (hb.2 ha.1)
  have hκ : 0 < a / b := div_pos hapos hbpos
  exact Real.sSup_le (fun _ hr => quotient_le hρ ha hb hr) (by positivity)

/-- The set of quotients is not empty: `A = 1`, `B = 0` gives the quotient `1`. -/
theorem one_mem_quotients [Nonempty n] {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    (1 : ℝ) ∈ quotients ρ := by
  have hpos : 0 < ρ.trace.re := by
    have h2 := (Complex.lt_def.mp hρ.trace_pos).1
    simpa using h2
  refine ⟨1, 0, PosSemidef.one, PosSemidef.zero, ?_, ?_⟩
  · simp only [CFC.sqrt_one, CFC.sqrt_zero, Matrix.mul_one, Matrix.mul_zero, trace_zero,
      Complex.zero_re, add_zero]
    exact hpos.ne'
  · simp only [add_zero, CFC.sqrt_one, CFC.sqrt_zero, Matrix.mul_one, Matrix.mul_zero, trace_zero,
      Complex.zero_re]
    exact (div_self hpos.ne').symm

/-- Hence `1 ≤ c_{1/2}^T(ρ)`: the supremum is not the junk value of an empty or unbounded set. -/
theorem one_le_cT [Nonempty n] {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) : 1 ≤ cT ρ :=
  le_csSup (bddAbove_quotients hρ ha hb) (one_mem_quotients hρ)


/-! ### The constant 1 fails (the paper's lower bound, Theorem 5.40(c))

Witness in `M_2(ℂ)`: `ρ = diag(9, 1)`, `S = (1, 7)ᵀ(1, 7)`, `T = (1, -7)ᵀ(1, -7)`, `X = diag(10, 70)`;
`X² = S² + T²`, `Tr(ρ X) = 160 > 116 = Tr(ρ S) + Tr(ρ T)`. -/

/-- With constant `1` in place of `(κ + 1) / (2 √κ)` the inequality is false. -/
theorem constant_one_fails :
    ∃ ρ S T X : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosDef ∧ S.PosSemidef ∧ T.PosSemidef ∧ X.PosSemidef ∧
      X * X = S * S + T * T ∧ (ρ * S).trace.re + (ρ * T).trace.re < (ρ * X).trace.re := by
  have h7 : (starRingEnd ℂ) (7 : ℂ) = 7 := by
    first | exact map_ofNat _ 7 | simpa using Complex.conj_ofReal 7
  refine ⟨diagonal ![9, 1], (!![1, 7] : Matrix (Fin 1) (Fin 2) ℂ)ᴴ * !![1, 7],
    (!![1, -7] : Matrix (Fin 1) (Fin 2) ℂ)ᴴ * !![1, -7], diagonal ![10, 70], ?_,
    posSemidef_conjTranspose_mul_self _, posSemidef_conjTranspose_mul_self _, ?_, ?_, ?_⟩
  · refine posDef_diagonal_iff.mpr (fun i => ?_)
    fin_cases i <;> simp
  · refine posSemidef_diagonal_iff.mpr (fun i => ?_)
    fin_cases i <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, diagonal, h7] <;> norm_num
  · simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, diagonal, h7]
    norm_num

/-! ### The reading of the hypotheses, and comparison with the paper's bound -/

/-- The eigenvalue range in the hypotheses is the real spectrum of `ρ`. -/
theorem spectrum_eq_range {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    spectrum ℝ ρ = Set.range hρ.eigenvalues :=
  hρ.spectrum_real_eq_range_eigenvalues

/-- The hypotheses `IsGreatest`/`IsLeast` are satisfiable for every Hermitian matrix of
nonzero size. -/
theorem exists_extremes [Nonempty n] {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    ∃ a b : ℝ, IsGreatest (Set.range hρ.eigenvalues) a ∧ IsLeast (Set.range hρ.eigenvalues) b := by
  obtain ⟨i, hi⟩ := Finite.exists_max hρ.eigenvalues
  obtain ⟨j, hj⟩ := Finite.exists_min hρ.eigenvalues
  exact ⟨hρ.eigenvalues i, hρ.eigenvalues j,
    ⟨⟨i, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hi k⟩, ⟨⟨j, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hj k⟩⟩

/-- Unconditional form of the main theorem: no hypothesis beyond `ρ` positive definite. -/
theorem cT_bounds [Nonempty n] {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    ∃ a b : ℝ, IsGreatest (Set.range hρ.isHermitian.eigenvalues) a ∧
      IsLeast (Set.range hρ.isHermitian.eigenvalues) b ∧ 0 < b ∧ b ≤ a ∧
      1 ≤ cT ρ ∧ cT ρ ≤ (a / b + 1) / (2 * Real.sqrt (a / b)) := by
  obtain ⟨a, b, ha, hb⟩ := exists_extremes hρ.isHermitian
  have hbpos : 0 < b := by
    obtain ⟨⟨i0, hi0⟩, -⟩ := hb
    exact hi0 ▸ hρ.eigenvalues_pos i0
  exact ⟨a, b, ha, hb, hbpos, hb.2 ha.1, one_le_cT hρ ha hb, cT_le hρ ha hb⟩

/-- The set `quotients ρ` contains the quotient of every genuine configuration: any positive
semidefinite `S`, `T`, `X` with `X² = S² + T²` (so `CFC.sqrt` really returns the positive root). -/
theorem mem_quotients_of_sq {ρ S T X : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hX : X.PosSemidef) (hXX : X * X = S * S + T * T)
    (hne : (ρ * S).trace.re + (ρ * T).trace.re ≠ 0) :
    (ρ * X).trace.re / ((ρ * S).trace.re + (ρ * T).trace.re) ∈ quotients ρ := by
  have eS : CFC.sqrt (S * S) = S := CFC.sqrt_mul_self S hS.nonneg
  have eT : CFC.sqrt (T * T) = T := CFC.sqrt_mul_self T hT.nonneg
  have eX : CFC.sqrt (S * S + T * T) = X := by
    rw [← hXX]; exact CFC.sqrt_mul_self X hX.nonneg
  have pS : (S * S).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self S
    rwa [hS.isHermitian.eq] at h
  have pT : (T * T).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self T
    rwa [hT.isHermitian.eq] at h
  refine ⟨S * S, T * T, pS, pT, ?_, ?_⟩
  · rw [eS, eT]; exact hne
  · rw [eX, eS, eT]

/-- Hence any configuration that beats constant 1 forces `1 < cT ρ`. -/
theorem one_lt_cT [Nonempty n] {ρ S T X : Matrix n n ℂ} (hρ : ρ.PosDef) (hS : S.PosSemidef)
    (hT : T.PosSemidef) (hX : X.PosSemidef) (hXX : X * X = S * S + T * T)
    (hden : 0 < (ρ * S).trace.re + (ρ * T).trace.re)
    (hlt : (ρ * S).trace.re + (ρ * T).trace.re < (ρ * X).trace.re) :
    1 < cT ρ := by
  obtain ⟨a, b, ha, hb⟩ := exists_extremes hρ.isHermitian
  have hmem := mem_quotients_of_sq (ρ := ρ) hS hT hX hXX hden.ne'
  have h1 : 1 < (ρ * X).trace.re / ((ρ * S).trace.re + (ρ * T).trace.re) := by
    rw [lt_div_iff₀ hden]; linarith
  exact lt_of_lt_of_le h1 (le_csSup (bddAbove_quotients hρ ha hb) hmem)

/-- The new constant is at most the paper's `(1 + κ) / 2` for `κ ≥ 1`. -/
theorem kantorovich_le {κ : ℝ} (h : 1 ≤ κ) : (κ + 1) / (2 * Real.sqrt κ) ≤ (1 + κ) / 2 := by
  have hs : 1 ≤ Real.sqrt κ := by
    have := Real.sqrt_le_sqrt h
    simpa using this
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + κ) (by linarith : (0 : ℝ) ≤ Real.sqrt κ - 1)]

/-- The constant is symmetric under `κ ↦ 1/κ`, so the orientation `a / b` is harmless. -/
theorem const_symm {κ : ℝ} (h : 0 < κ) :
    (κ⁻¹ + 1) / (2 * Real.sqrt κ⁻¹) = (κ + 1) / (2 * Real.sqrt κ) := by
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr h
  have hk : κ = Real.sqrt κ * Real.sqrt κ := (Real.mul_self_sqrt h.le).symm
  rw [Real.sqrt_inv]
  field_simp
  nlinarith [hk]

end WeightedALT.Subadditivity
