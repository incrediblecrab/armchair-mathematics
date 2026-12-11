import WeightedALT.Subadditivity

/-!
# The subadditivity constant of the square root on `M_2(ℂ)` equals `t_{1/2}(κ)`

Source: arXiv:2610.34388v1, Section 5.10 (definitions of `c_p^T` and `t_p`, Theorem 5.40),
page 31 ("Items 12 and 13": the conjecture `c_p^T = t_p(κ_Z)` for `p = 1/2`) and
Section 11.2(4).  For a positive definite `ρ ∈ M_n(ℂ)` the paper puts `φ = Tr(ρ ·)`,
`c_p^T(ρ) = sup_{A, B ≥ 0} φ((A + B)^p) / (φ(A^p) + φ(B^p))` and
`t_p(κ) = max_{0 ≤ x ≤ 1} 2^{p-1} (κ x^p + (1 - x)^p) / (κ x + 1 - x)`, and proves
`t_p(κ(ρ)) ≤ c_p^T(ρ) ≤ (1 + κ)/2`.

Main theorem `WeightedALT.SubadditivityM2.cT_eq_t`: for every positive definite `ρ ∈ M_2(ℂ)` with largest eigenvalue
`a` and smallest eigenvalue `b`, `c_{1/2}^T(ρ) = t_{1/2}(a / b)`.  That is the conjecture for
`p = 1/2` restricted to `M_2(ℂ)`; nothing is claimed for `n ≥ 3`.

Proof outline.
* Part 1 (real variables): the defining inequality of `t` at `x = (1 - √(1 - s²))/2` gives the
  symmetric-pair inequality (S) for every `s ∈ [0, 1]`; from (S), a three-parameter inequality (I)
  for two rank-one matrices, in two cases (`v ≤ 1`: convexity in `ε = 1 - ab`; `v ≥ 1`: (S) at an
  effective angle `s_e ≤ m`).
* Part 2 (rank-one case): Cayley–Hamilton in `M_2` turns `x₀ (c(S + T) - X)` into
  `Z = c x₀ (S + T) - σ S - τ T - d·1`; a 2 × 2 lemma (`key2`) shows `Tr(ρ Z) ≥ 0` from
  `Tr Z ≥ 0` and a bound on the discriminant of `Z`, which is (I).
* Part 3 (reduction): singular `X` forces `det S = det T = 0`; otherwise
  `C = X⁻¹ S² X⁻¹ = c₀ P₀ + c₁ P₁` (spectral decomposition, `0 ≤ cᵢ ≤ 1`), and three uses of the
  operator concavity of the square root (Mathlib's `CFC.concaveOn_sqrt`) reduce to the rank-one
  pair `(√(X P₀ X), √(X P₁ X))`.
* Part 4: `t_{1/2}` from the paper's `t_p` formula with `p = 1/2` (`tp`), the upper bound
  `cT_le_t`, and the lower bound `t_le_cT` from the paper's configuration (projections onto
  `(±√x, √(1 - x))` in the eigenbasis of `ρ`).

Reused code: the definitions `quotients` and `cT` of `c_{1/2}^T` (generic in the size `n`, used
here with `n = Fin 2`), `mem_quotients_of_sq` and `trace_mul_nonneg` are imported from
`WeightedALT/Subadditivity.lean`, so the theorem is about that module's `c_{1/2}^T`.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace WeightedALT.SubadditivityM2

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ


/-! ## Part 1: the real-variable core -/

lemma le_of_sq_le' {X Y : ℝ} (hY : 0 ≤ Y) (h : X ^ 2 ≤ Y ^ 2) : X ≤ Y := by
  by_contra h'
  push_neg at h'
  nlinarith

lemma eq_of_sq_eq' {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : X ^ 2 = Y ^ 2) : X = Y :=
  le_antisymm (le_of_sq_le' hY h.le) (le_of_sq_le' hX h.ge)

lemma sq_le_sq_of_le' {X Y : ℝ} (hX : 0 ≤ X) (h : X ≤ Y) : X ^ 2 ≤ Y ^ 2 := by
  nlinarith

/-- The defining inequality of `t_{1/2}(κ)`, in the form `f(x) ≤ c` multiplied out. -/
def Bound (κ c : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    κ * Real.sqrt x + Real.sqrt (1 - x) ≤ Real.sqrt 2 * c * (κ * x + 1 - x)

/-- The symmetric case (S): the bound at `x = (1 - r)/2` with `r = √(1 - s²)`. -/
lemma symm_of_bound {κ c : ℝ} (hc : Bound κ c)
    {s w r : ℝ} (hs0 : 0 ≤ s) (hw : 0 ≤ w) (hw2 : w ^ 2 = 2 + 2 * s)
    (hr : 0 ≤ r) (hr2 : r ^ 2 = 1 - s ^ 2) :
    (κ - 1) * r * (c * w - 1) ≤ (κ + 1) * (c * w - 1 - s) := by
  have hr1 : r ≤ 1 := by nlinarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 - r) / 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  have hx1 : x ≤ 1 := by rw [hx]; linarith
  have H := hc x hx0 hx1
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = Real.sqrt x := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = Real.sqrt (1 - x) := ⟨_, rfl⟩
  rw [← hα, ← hβ] at H
  have hα0 : 0 ≤ α := by rw [hα]; exact Real.sqrt_nonneg _
  have hβ0 : 0 ≤ β := by rw [hβ]; exact Real.sqrt_nonneg _
  have hα2 : α ^ 2 = x := by rw [hα]; exact Real.sq_sqrt hx0
  have hβ2 : β ^ 2 = 1 - x := by rw [hβ]; exact Real.sq_sqrt (by linarith)
  have hαβ : α * β = s / 2 := by
    have h1 : (α * β) ^ 2 = (s / 2) ^ 2 := by
      rw [mul_pow, hα2, hβ2, hx]
      linear_combination (-1 / 4 : ℝ) * hr2
    exact eq_of_sq_eq' (mul_nonneg hα0 hβ0) (by linarith) h1
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hw' : Real.sqrt 2 * (α + β) = w := by
    refine eq_of_sq_eq' (mul_nonneg h20 (add_nonneg hα0 hβ0)) hw ?_
    rw [hw2, mul_pow, h2]
    linear_combination 2 * hα2 + 4 * hαβ + 2 * hβ2
  have e1 : (α + β) * (κ * α + β) = ((κ + 1) - (κ - 1) * r + (κ + 1) * s) / 2 := by
    linear_combination κ * hα2 + (κ + 1) * hαβ + hβ2 + (κ - 1) * hx
  have e2 : (α + β) * (Real.sqrt 2 * c * (κ * x + 1 - x))
      = c * w * ((κ + 1) - (κ - 1) * r) / 2 := by
    linear_combination (c * (κ * x + 1 - x)) * hw' + (c * w * (κ - 1)) * hx
  have H2 := mul_le_mul_of_nonneg_left H (add_nonneg hα0 hβ0)
  rw [e1, e2] at H2
  nlinarith [H2]

/-- Hypothesis (S) for all admissible `s'`, as used below. -/
def SymmBound (κ c : ℝ) : Prop :=
  ∀ s' w r : ℝ, 0 ≤ s' → 0 ≤ w → w ^ 2 = 2 + 2 * s' → 0 ≤ r → r ^ 2 = 1 - s' ^ 2 →
    (κ - 1) * r * (c * w - 1) ≤ (κ + 1) * (c * w - 1 - s')

lemma symmBound_of_bound {κ c : ℝ} (hc : Bound κ c) : SymmBound κ c :=
  fun _ _ _ hs hw hw2 hr hr2 => symm_of_bound hc hs hw hw2 hr hr2

/-- Case `v ≤ 1` of (I): convexity in `ε = 1 - u` at fixed `x₀`, between the end points
`ε = 0` (the symmetric pair, hypothesis `hE0`) and `ε = m` (a parallel pair). -/
lemma case_small {κ u v m s : ℝ} (hkk : (κ - 1) ^ 2 ≤ (κ + 1) ^ 2) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hs0 : 0 ≤ s) (hm : m = 1 - u + u * s) (hsm : s ≤ m)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hE0 : (κ - 1) ^ 2 * (v ^ 2 * (1 - m ^ 2)) ≤ (κ + 1) ^ 2 * (v - m) ^ 2) :
    (κ - 1) ^ 2 * ((v - (1 - u)) ^ 2 - u * (v ^ 2 - (1 - u)) * s ^ 2)
      ≤ (κ + 1) ^ 2 * (v - m) ^ 2 := by
  have hm0 : 0 ≤ m := le_trans hs0 hsm
  rcases eq_or_lt_of_le hm0 with hm00 | hmpos
  · have hs00 : s = 0 := by linarith
    have hu1' : u = 1 := by rw [← hm00, hs00] at hm; linarith
    rw [hs00, hu1', ← hm00]
    have := mul_le_mul_of_nonneg_right hkk (sq_nonneg v)
    linarith
  · have h1 : 0 ≤ 1 - v ^ 2 := by
      have := mul_le_mul_of_nonneg_left hv1 hv0
      nlinarith
    have hid : (m - (1 - u)) * (v ^ 2 * (1 - m ^ 2)) + (1 - u) * (v - m) ^ 2
        - m * ((v - (1 - u)) ^ 2 - u * (v ^ 2 - (1 - u)) * s ^ 2)
        = (1 - v ^ 2) * m * u * s * (m - s) := by
      rw [hm]; ring
    have hp : 0 ≤ (1 - v ^ 2) * m * u * s * (m - s) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 hm0) hu0) hs0) (by linarith)
    have hchord : m * ((v - (1 - u)) ^ 2 - u * (v ^ 2 - (1 - u)) * s ^ 2)
        ≤ (m - (1 - u)) * (v ^ 2 * (1 - m ^ 2)) + (1 - u) * (v - m) ^ 2 := by linarith
    have hme : 0 ≤ m - (1 - u) := by rw [hm]; linarith [mul_nonneg hu0 hs0]
    have hε : 0 ≤ 1 - u := by linarith
    have t1 := mul_le_mul_of_nonneg_left hchord (sq_nonneg (κ - 1))
    have t2 := mul_le_mul_of_nonneg_left hE0 hme
    have t3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hkk (sq_nonneg (v - m))) hε
    have hfin : m * ((κ - 1) ^ 2 * ((v - (1 - u)) ^ 2 - u * (v ^ 2 - (1 - u)) * s ^ 2))
        ≤ m * ((κ + 1) ^ 2 * (v - m) ^ 2) := by linarith [t1, t2, t3]
    exact le_of_mul_le_mul_left hfin hmpos

/-- The effective angle is at most `m`: `g s ≤ m (v - ε)` with `g = √(u (v² - ε))`. -/
lemma eff_angle {u v m s g : ℝ} (hupos : 0 < u) (hu1 : u ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hm : m = 1 - u + u * s) (hv1 : 1 ≤ v) (hg0 : 0 ≤ g) (hg2 : g ^ 2 = u * (v ^ 2 - (1 - u)))
    (hguv : u * v ≤ g) :
    g * s ≤ m * (v - (1 - u)) := by
  have hu0 := hupos.le
  have hv0 : 0 ≤ v := by linarith
  have hW : 0 ≤ (g + u * v) * (v - (1 - u) - u * s) - s * u * (v ^ 2 - 1) := by
    have h1 : 0 ≤ v - (1 - u) - u * s := by
      have := mul_le_mul_of_nonneg_left hs1 hu0
      linarith
    have h2 : 2 * (u * v) * (v - (1 - u) - u * s) ≤ (g + u * v) * (v - (1 - u) - u * s) :=
      mul_le_mul_of_nonneg_right (by linarith) h1
    have h4 : s * (v ^ 2 - 1) ≤ 2 * v * (v - 1) + 2 * u * v * (1 - s) := by
      have a1 : 0 ≤ (1 - s) * (v ^ 2 - 1) :=
        mul_nonneg (by linarith) (by nlinarith)
      have a2 : 0 ≤ u * v * (1 - s) := mul_nonneg (mul_nonneg hu0 hv0) (by linarith)
      nlinarith [sq_nonneg (v - 1)]
    have h3 : s * u * (v ^ 2 - 1) ≤ 2 * (u * v) * (v - (1 - u) - u * s) := by
      have := mul_le_mul_of_nonneg_left h4 hu0
      linarith
    linarith
  have hid : (g + u * v) * (m * (v - (1 - u)) - g * s)
      = (1 - u) * ((g + u * v) * (v - (1 - u) - u * s) - s * u * (v ^ 2 - 1)) := by
    rw [hm]; linear_combination (-s) * hg2
  have hpos : 0 < g + u * v := by
    have := mul_pos hupos (by linarith : (0:ℝ) < v)
    linarith
  have h5 : 0 ≤ (g + u * v) * (m * (v - (1 - u)) - g * s) := by
    rw [hid]; exact mul_nonneg (by linarith) hW
  by_contra hneg
  push_neg at hneg
  have : (g + u * v) * (m * (v - (1 - u)) - g * s) < 0 :=
    mul_neg_of_pos_of_neg hpos (by linarith)
  linarith

/-- Case `v ≥ 1` of (I): comparison with the symmetric pair at the effective angle `s_e`. -/
lemma case_large {κ c u v m s x₀ : ℝ} (hS : SymmBound κ c) (hk0 : 0 ≤ κ - 1) (hc1 : 1 ≤ c)
    (hupos : 0 < u) (hu1 : u ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hm : m = 1 - u + u * s)
    (hsm : s ≤ m) (hm1 : m ≤ 1) (hv1 : 1 ≤ v) (hx0 : 0 ≤ x₀) (hx2' : x₀ ^ 2 = 2 + 2 * m)
    (hv : v = c * x₀ - 1) (hvm : m ≤ v) :
    (κ - 1) ^ 2 * ((v - (1 - u)) ^ 2 - u * (v ^ 2 - (1 - u)) * s ^ 2)
      ≤ (κ + 1) ^ 2 * (v - m) ^ 2 := by
  have hu0 := hupos.le
  have hv0 : 0 ≤ v := by linarith
  have hvε : 0 < v - (1 - u) := by linarith
  have hv2 : 1 ≤ v ^ 2 := by nlinarith
  have hq0 : 0 ≤ u * (v ^ 2 - (1 - u)) := mul_nonneg hu0 (by linarith)
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.sqrt (u * (v ^ 2 - (1 - u))) := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; exact Real.sqrt_nonneg _
  have hg2 : g ^ 2 = u * (v ^ 2 - (1 - u)) := by rw [hg]; exact Real.sq_sqrt hq0
  have hguv : u * v ≤ g := by
    refine le_of_sq_le' hg0 ?_
    rw [hg2]
    have := mul_nonneg (mul_nonneg hu0 (by linarith : (0:ℝ) ≤ 1 - u)) (by linarith : (0:ℝ) ≤ v ^ 2 - 1)
    nlinarith
  have hgs := eff_angle hupos hu1 hs0 hs1 hm hv1 hg0 hg2 hguv
  obtain ⟨se, hse⟩ : ∃ se : ℝ, se = g * s / (v - (1 - u)) := ⟨_, rfl⟩
  have hse0 : 0 ≤ se := by rw [hse]; exact div_nonneg (mul_nonneg hg0 hs0) hvε.le
  have hsem : se ≤ m := by rw [hse, div_le_iff₀ hvε]; linarith
  have hsev : se * (v - (1 - u)) = g * s := by rw [hse, div_mul_cancel₀ _ hvε.ne']
  obtain ⟨we, hwe⟩ : ∃ we : ℝ, we = Real.sqrt (2 + 2 * se) := ⟨_, rfl⟩
  have hwe0 : 0 ≤ we := by rw [hwe]; exact Real.sqrt_nonneg _
  have hwe2 : we ^ 2 = 2 + 2 * se := by rw [hwe]; exact Real.sq_sqrt (by linarith)
  obtain ⟨re, hre⟩ : ∃ re : ℝ, re = Real.sqrt (1 - se ^ 2) := ⟨_, rfl⟩
  have hre0 : 0 ≤ re := by rw [hre]; exact Real.sqrt_nonneg _
  have hse1 : se ^ 2 ≤ 1 := by nlinarith
  have hre2 : re ^ 2 = 1 - se ^ 2 := by rw [hre]; exact Real.sq_sqrt (by linarith)
  have h := hS se we re hse0 hwe0 hwe2 hre0 hre2
  have hwe1 : 1 < we := by nlinarith
  have hVe0 : 0 < c * we - 1 := by
    have := mul_le_mul_of_nonneg_right hc1 hwe0
    linarith
  have hwex : we ≤ x₀ := le_of_sq_le' hx0 (by rw [hwe2, hx2']; linarith)
  have hVev : c * we - 1 ≤ v := by
    have := mul_le_mul_of_nonneg_left hwex (by linarith : (0:ℝ) ≤ c)
    rw [hv]; linarith
  have hgVe : u * (c * we - 1) ≤ g := by
    refine le_of_sq_le' hg0 ?_
    have h1 : (c * we - 1) ^ 2 ≤ v ^ 2 := sq_le_sq_of_le' hVe0.le hVev
    have h2 : (u * v) ^ 2 ≤ g ^ 2 := sq_le_sq_of_le' (mul_nonneg hu0 hv0) hguv
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
    have e1 : (u * (c * we - 1)) ^ 2 = u ^ 2 * (c * we - 1) ^ 2 := by ring
    have e2 : (u * v) ^ 2 = u ^ 2 * v ^ 2 := by ring
    linarith
  have hmain : (κ - 1) * ((v - (1 - u)) * re) * (c * we - 1)
      ≤ (κ + 1) * (v - m) * (c * we - 1) := by
    have h1 := mul_le_mul_of_nonneg_left h hvε.le
    have h2 : (κ + 1) * (u * (c * we - 1) * s) ≤ (κ + 1) * (g * s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgVe hs0) (by linarith)
    have hsev' : (κ + 1) * ((v - (1 - u)) * se) = (κ + 1) * (g * s) := by
      rw [mul_comm (v - (1 - u)) se, hsev]
    rw [hm]
    linarith [h1, h2, hsev']
  have hmain' : (κ - 1) * ((v - (1 - u)) * re) ≤ (κ + 1) * (v - m) :=
    le_of_mul_le_mul_right hmain hVe0
  have hsq := sq_le_sq_of_le' (mul_nonneg hk0 (mul_nonneg hvε.le hre0)) hmain'
  have hR : ((v - (1 - u)) * re) ^ 2
      = (v - (1 - u)) ^ 2 - u * (v ^ 2 - (1 - u)) * s ^ 2 := by
    have e1 : ((v - (1 - u)) * re) ^ 2 = (v - (1 - u)) ^ 2 * re ^ 2 := by ring
    have e2 : (se * (v - (1 - u))) ^ 2 = (g * s) ^ 2 := by rw [hsev]
    rw [e1, hre2, ← hg2]
    linear_combination (-1 : ℝ) * e2
  calc (κ - 1) ^ 2 * ((v - (1 - u)) ^ 2 - u * (v ^ 2 - (1 - u)) * s ^ 2)
      = ((κ - 1) * ((v - (1 - u)) * re)) ^ 2 := by rw [← hR]; ring
    _ ≤ ((κ + 1) * (v - m)) ^ 2 := hsq
    _ = (κ + 1) ^ 2 * (v - m) ^ 2 := by ring

/-- The three-parameter inequality (I), normalised by `a + b = 2`. -/
theorem core_norm {κ c a b s x₀ : ℝ} (hκ : 1 ≤ κ) (hc1 : 1 ≤ c) (hS : SymmBound κ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hx0 : 0 ≤ x₀) (hx2 : x₀ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * s) :
    0 ≤ a * (c * x₀ - a) + b * (c * x₀ - b) - 2 * a * b * s ∧
    (κ - 1) ^ 2 * ((a * (c * x₀ - a) + b * (c * x₀ - b)) ^ 2
        - 4 * (a * (c * x₀ - a)) * (b * (c * x₀ - b)) * s ^ 2)
      ≤ (κ + 1) ^ 2 * (a * (c * x₀ - a) + b * (c * x₀ - b) - 2 * a * b * s) ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = a * b := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = c * x₀ - 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 1 - u + u * s := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg ha hb
  have hsq : a ^ 2 + b ^ 2 = 4 - 2 * (a * b) := by
    have : b = 2 - a := by linarith
    rw [this]; ring
  have hu1 : u ≤ 1 := by rw [hu]; nlinarith [sq_nonneg (a - b)]
  have hx2' : x₀ ^ 2 = 2 + 2 * m := by
    rw [hx2, hm, hu]; linear_combination hsq
  have hm1 : m ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hs1 hu0
    rw [hm]; linarith
  have hsm : s ≤ m := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - u) (by linarith : (0:ℝ) ≤ 1 - s)
    rw [hm]; linarith
  have hm0 : 0 ≤ m := le_trans hs0 hsm
  have hxle : x₀ ≤ 2 := le_of_sq_le' (by norm_num) (by rw [hx2']; linarith)
  have hxge : 1 ≤ x₀ := le_of_sq_le' hx0 (by rw [hx2']; linarith)
  have hcx : x₀ ≤ c * x₀ := by
    have := mul_le_mul_of_nonneg_right hc1 hx0
    linarith
  have hv0 : 0 ≤ v := by rw [hv]; linarith
  have hvm : m ≤ v := by
    have e : v - m = x₀ * (c - x₀ / 2) := by
      rw [hv]; linear_combination (1 / 2 : ℝ) * hx2'
    have := mul_nonneg hx0 (by linarith : 0 ≤ c - x₀ / 2)
    linarith
  have hsum : a * (c * x₀ - a) + b * (c * x₀ - b) = 2 * (v - (1 - u)) := by
    rw [hv, hu]
    linear_combination (c * x₀) * hab - hsq
  have hprod : (a * (c * x₀ - a)) * (b * (c * x₀ - b)) = u * (v ^ 2 - (1 - u)) := by
    rw [hv, hu]
    linear_combination (-(a * b) * c * x₀) * hab
  have hI : a * (c * x₀ - a) + b * (c * x₀ - b) - 2 * a * b * s = 2 * (v - m) := by
    rw [hsum, hm, hu]; ring
  refine ⟨by rw [hI]; linarith, ?_⟩
  suffices key : (κ - 1) ^ 2 * ((v - (1 - u)) ^ 2 - u * (v ^ 2 - (1 - u)) * s ^ 2)
      ≤ (κ + 1) ^ 2 * (v - m) ^ 2 by
    have eL : (κ - 1) ^ 2 * ((a * (c * x₀ - a) + b * (c * x₀ - b)) ^ 2
        - 4 * (a * (c * x₀ - a)) * (b * (c * x₀ - b)) * s ^ 2)
        = 4 * ((κ - 1) ^ 2 * ((v - (1 - u)) ^ 2 - u * (v ^ 2 - (1 - u)) * s ^ 2)) := by
      rw [hsum]; linear_combination (-4 * (κ - 1) ^ 2 * s ^ 2) * hprod
    have eR : (κ + 1) ^ 2 * (a * (c * x₀ - a) + b * (c * x₀ - b) - 2 * a * b * s) ^ 2
        = 4 * ((κ + 1) ^ 2 * (v - m) ^ 2) := by
      rw [hI]; ring
    rw [eL, eR]; linarith [key]
  have hk0 : 0 ≤ κ - 1 := by linarith
  have hkk : (κ - 1) ^ 2 ≤ (κ + 1) ^ 2 := by nlinarith
  -- (S) at s' = m: the end point ε = 0
  have hE0 : (κ - 1) ^ 2 * (v ^ 2 * (1 - m ^ 2)) ≤ (κ + 1) ^ 2 * (v - m) ^ 2 := by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (1 - m ^ 2) := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
    have hm2 : m ^ 2 ≤ 1 := by nlinarith
    have hr2 : r ^ 2 = 1 - m ^ 2 := by rw [hr]; exact Real.sq_sqrt (by linarith)
    have h := hS m x₀ r hm0 hx0 hx2' hr0 hr2
    rw [← hv] at h
    have h0 : 0 ≤ (κ - 1) * r * v := mul_nonneg (mul_nonneg hk0 hr0) hv0
    have h2 := sq_le_sq_of_le' h0 h
    have e : ((κ - 1) * r * v) ^ 2 = (κ - 1) ^ 2 * (v ^ 2 * (1 - m ^ 2)) := by
      linear_combination ((κ - 1) ^ 2 * v ^ 2) * hr2
    have e' : ((κ + 1) * (v - m)) ^ 2 = (κ + 1) ^ 2 * (v - m) ^ 2 := by ring
    rw [e, e'] at h2
    exact h2
  rcases eq_or_lt_of_le hu0 with hu00 | hupos
  · -- u = 0: one of the two matrices vanishes
    have hm' : m = 1 := by rw [hm, ← hu00]; ring
    rw [← hu00, hm']
    have := mul_le_mul_of_nonneg_right hkk (sq_nonneg (v - 1))
    have e : (v - (1 - 0)) ^ 2 - 0 * (v ^ 2 - (1 - 0)) * s ^ 2 = (v - 1) ^ 2 := by ring
    rw [e]; exact this
  rcases le_total v 1 with hv1 | hv1
  · exact case_small hkk hu0 hu1 hs0 hm hsm hv0 hv1 hE0
  · exact case_large hS hk0 hc1 hupos hu1 hs0 hs1 hm hsm hm1 hv1 hx0 hx2' hv hvm

/-- The homogeneous form of `core_norm`. -/
theorem core_hom {κ c σ τ s x₀ : ℝ} (hκ : 1 ≤ κ) (hc1 : 1 ≤ c) (hS : SymmBound κ c)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hστ : 0 < σ + τ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hx0 : 0 ≤ x₀) (hx2 : x₀ ^ 2 = σ ^ 2 + τ ^ 2 + 2 * σ * τ * s) :
    0 ≤ σ * (c * x₀ - σ) + τ * (c * x₀ - τ) - 2 * σ * τ * s ∧
    (κ - 1) ^ 2 * ((σ * (c * x₀ - σ) + τ * (c * x₀ - τ)) ^ 2
        - 4 * (σ * (c * x₀ - σ)) * (τ * (c * x₀ - τ)) * s ^ 2)
      ≤ (κ + 1) ^ 2 * (σ * (c * x₀ - σ) + τ * (c * x₀ - τ) - 2 * σ * τ * s) ^ 2 := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (σ + τ) / 2 := ⟨_, rfl⟩
  have hpos : 0 < h := by rw [hh]; linarith
  have hne : h ≠ 0 := hpos.ne'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = σ / h := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = τ / h := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = x₀ / h := ⟨_, rfl⟩
  have hσa : σ = a * h := by rw [ha, div_mul_cancel₀ σ hne]
  have hτb : τ = b * h := by rw [hb, div_mul_cancel₀ τ hne]
  have hxx : x₀ = x * h := by rw [hx, div_mul_cancel₀ x₀ hne]
  subst hσa hτb hxx
  have hab : a + b = 2 := by
    have e : (a + b) * h = 2 * h := by linarith [hh]
    exact mul_right_cancel₀ hne e
  have ha0 : 0 ≤ a := by
    by_contra hn; push_neg at hn; nlinarith [mul_neg_of_neg_of_pos hn hpos]
  have hb0 : 0 ≤ b := by
    by_contra hn; push_neg at hn; nlinarith [mul_neg_of_neg_of_pos hn hpos]
  have hx00 : 0 ≤ x := by
    by_contra hn; push_neg at hn; nlinarith [mul_neg_of_neg_of_pos hn hpos]
  have hx2' : x ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * s := by
    have h2pos : 0 < h ^ 2 := by positivity
    have e : h ^ 2 * x ^ 2 = h ^ 2 * (a ^ 2 + b ^ 2 + 2 * a * b * s) := by
      linear_combination hx2
    exact mul_left_cancel₀ h2pos.ne' e
  obtain ⟨H1, H2⟩ := core_norm hκ hc1 hS ha0 hb0 hab hs0 hs1 hx00 hx2'
  refine ⟨?_, ?_⟩
  · have := mul_nonneg (by positivity : (0:ℝ) ≤ h ^ 2) H1
    convert this using 1; ring
  · have := mul_le_mul_of_nonneg_left H2 (by positivity : (0:ℝ) ≤ h ^ 4)
    convert this using 1 <;> ring

/-- The real inequality in the variables that the matrix computation produces:
`σ = Tr S`, `τ = Tr T`, `D = det(S + T)`, `d = det X`, `x₀ = Tr X`. -/
theorem real_main {κ c σ τ D d x₀ : ℝ} (hκ : 1 ≤ κ) (hc1 : 1 ≤ c) (hS : SymmBound κ c)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hD0 : 0 ≤ D) (hD1 : D ≤ σ * τ) (hd0 : 0 ≤ d)
    (hd2 : d ^ 2 = σ * τ * D) (hx0 : 0 ≤ x₀) (hx2 : x₀ ^ 2 = σ ^ 2 + τ ^ 2 + 2 * d) :
    0 ≤ σ * (c * x₀ - σ) + τ * (c * x₀ - τ) - 2 * d ∧
    (κ - 1) ^ 2 * ((σ * (c * x₀ - σ) + τ * (c * x₀ - τ)) ^ 2
        - 4 * ((c * x₀ - σ) * (c * x₀ - τ)) * D)
      ≤ (κ + 1) ^ 2 * (σ * (c * x₀ - σ) + τ * (c * x₀ - τ) - 2 * d) ^ 2 := by
  have hxσ : σ ≤ x₀ := le_of_sq_le' hx0 (by nlinarith)
  have hxτ : τ ≤ x₀ := le_of_sq_le' hx0 (by nlinarith)
  have hcx : x₀ ≤ c * x₀ := by nlinarith [mul_le_mul_of_nonneg_right hc1 hx0]
  have hα : 0 ≤ c * x₀ - σ := by linarith
  have hβ : 0 ≤ c * x₀ - τ := by linarith
  have hkk : (κ - 1) ^ 2 ≤ (κ + 1) ^ 2 := by nlinarith
  rcases eq_or_lt_of_le (mul_nonneg hσ hτ) with h0 | hpos
  · -- σ τ = 0
    have hd : d = 0 := by
      have : d ^ 2 = 0 := by rw [hd2, ← h0]; ring
      exact (pow_eq_zero_iff two_ne_zero).mp this
    subst hd
    refine ⟨by nlinarith [mul_nonneg hσ hα, mul_nonneg hτ hβ], ?_⟩
    have h1 : 0 ≤ (c * x₀ - σ) * (c * x₀ - τ) * D := mul_nonneg (mul_nonneg hα hβ) hD0
    nlinarith [mul_le_mul_of_nonneg_right hkk
      (sq_nonneg (σ * (c * x₀ - σ) + τ * (c * x₀ - τ))), mul_nonneg (sq_nonneg (κ - 1)) h1]
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, s = d / (σ * τ) := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg hd0 hpos.le
    have hne : σ * τ ≠ 0 := hpos.ne'
    have hds : d = σ * τ * s := by rw [hs, mul_div_assoc', eq_div_iff hne]; ring
    have hDs : D = σ * τ * s ^ 2 := by
      have : (σ * τ) * D = (σ * τ) * (σ * τ * s ^ 2) := by rw [← hd2, hds]; ring
      exact mul_left_cancel₀ hpos.ne' this
    have hs1 : s ≤ 1 := by
      have : σ * τ * s ^ 2 ≤ σ * τ * 1 := by rw [← hDs]; linarith
      have := le_of_mul_le_mul_left this hpos
      nlinarith
    have hστ : 0 < σ + τ := by
      rcases eq_or_lt_of_le hσ with h | h
      · rw [← h] at hpos; simp at hpos
      · linarith
    have H := core_hom hκ hc1 hS hσ hτ hστ hs0 hs1 hx0 (by rw [hx2, hds]; ring)
    rw [hds, hDs]
    obtain ⟨H1, H2⟩ := H
    refine ⟨by linarith [H1], ?_⟩
    have : 4 * ((c * x₀ - σ) * (c * x₀ - τ)) * (σ * τ * s ^ 2)
        = 4 * (σ * (c * x₀ - σ)) * (τ * (c * x₀ - τ)) * s ^ 2 := by ring
    rw [this]
    linarith [H2]


/-! ## Part 2: 2 × 2 matrix facts, the key lemma and the rank-one case -/

lemma re_nonneg_of_nonneg {z : ℂ} (h : 0 ≤ z) : 0 ≤ z.re := (Complex.nonneg_iff.mp h).1

lemma ofReal_re_of_nonneg {z : ℂ} (h : 0 ≤ z) : ((z.re : ℝ) : ℂ) = z := by
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp h).2


/-- Cayley–Hamilton in `M_2`. -/
lemma cayley_hamilton (A : M2) : A * A = A.trace • A - A.det • (1 : M2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

lemma trace_mul_self (A : M2) : (A * A).trace = A.trace ^ 2 - 2 * A.det := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]; ring

lemma det_add (A B : M2) : (A + B).det = A.det + B.det + A.trace * B.trace - (A * B).trace := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]; ring

lemma det_lin (A B : M2) (α β δ : ℂ) :
    (α • A + β • B - δ • (1 : M2)).det
      = α ^ 2 * A.det + β ^ 2 * B.det + α * β * ((A + B).det - A.det - B.det)
        - δ * (α * A.trace + β * B.trace) + δ ^ 2 := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.one_apply]; ring

lemma trace_lin (A B : M2) (α β δ : ℂ) :
    (α • A + β • B - δ • (1 : M2)).trace = α * A.trace + β * B.trace - 2 * δ := by
  simp [Matrix.trace_fin_two, Matrix.one_apply]; ring

/-- The scalar heart of the key lemma. -/
lemma real_key {m M l0 l1 z0 z1 : ℝ} (hm : 0 < m) (h0 : m ≤ l0 ∧ l0 ≤ M)
    (h1 : m ≤ l1 ∧ l1 ≤ M) (ht : 0 ≤ z0 + z1)
    (hq : (M - m) ^ 2 * (z0 - z1) ^ 2 ≤ (M + m) ^ 2 * (z0 + z1) ^ 2) :
    0 ≤ l0 * z0 + l1 * z1 := by
  have hMm : 0 ≤ M + m := by linarith [h0.1, h0.2]
  have hA : (M - m) * (z0 - z1) ≤ (M + m) * (z0 + z1) :=
    le_of_sq_le' (mul_nonneg hMm ht) (by rw [mul_pow, mul_pow]; exact hq)
  have hB : (M - m) * (z1 - z0) ≤ (M + m) * (z0 + z1) :=
    le_of_sq_le' (mul_nonneg hMm ht) (by rw [mul_pow, mul_pow]; nlinarith [hq])
  rcases le_total 0 z0 with hz0 | hz0 <;> rcases le_total 0 z1 with hz1 | hz1
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ l0) hz0, mul_nonneg (by linarith : (0:ℝ) ≤ l1) hz1]
  · nlinarith [mul_le_mul_of_nonneg_right h0.1 hz0, mul_le_mul_of_nonpos_right h1.2 hz1]
  · nlinarith [mul_le_mul_of_nonpos_right h0.2 hz0, mul_le_mul_of_nonneg_right h1.1 hz1]
  · nlinarith

/-- **Key lemma in `M_2`.** If `Z` is Hermitian with `Tr Z ≥ 0` and
`(M - m)² ((Tr Z)² - 4 det Z) ≤ (M + m)² (Tr Z)²`, then `Tr(ρ Z) ≥ 0` for every Hermitian `ρ`
whose eigenvalues lie in `[m, M]`, `m > 0`. -/
theorem key2 {Z ρ : M2} (hZ : Z.IsHermitian) (hρ : ρ.IsHermitian) {m M : ℝ} (hm : 0 < m)
    (hev : ∀ i, m ≤ hρ.eigenvalues i ∧ hρ.eigenvalues i ≤ M) (htr : 0 ≤ Z.trace.re)
    (hdisc : (M - m) ^ 2 * (Z.trace.re ^ 2 - 4 * Z.det.re) ≤ (M + m) ^ 2 * Z.trace.re ^ 2) :
    0 ≤ (ρ * Z).trace.re := by
  set U : M2 := (hρ.eigenvectorUnitary : M2) with hUdef
  set d : Fin 2 → ℂ := RCLike.ofReal ∘ hρ.eigenvalues with hd
  have hs : ρ = U * diagonal d * star U := hρ.spectral_theorem
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hρ.eigenvectorUnitary
  have hU' : star U * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  set W : M2 := star U * Z * U with hW
  have hWh : W.IsHermitian := by
    have := isHermitian_conjTranspose_mul_mul U hZ
    rwa [← star_eq_conjTranspose] at this
  have htrW : W.trace = Z.trace := by
    rw [hW, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hdetW : W.det = Z.det := by
    rw [hW, Matrix.det_mul, Matrix.det_mul]
    have : (star U).det * U.det = 1 := by rw [← Matrix.det_mul, hU', Matrix.det_one]
    calc (star U).det * Z.det * U.det = Z.det * ((star U).det * U.det) := by ring
      _ = Z.det := by rw [this, mul_one]
  have htrρ : (ρ * Z).trace = (diagonal d * W).trace := by
    rw [hs, hW]
    calc (U * diagonal d * star U * Z).trace = (U * (diagonal d * star U * Z)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (diagonal d * star U * Z * U).trace := by rw [Matrix.trace_mul_comm]
      _ = (diagonal d * (star U * Z * U)).trace := by simp only [Matrix.mul_assoc]
  -- entries of W
  have hW00 : (W 0 0).im = 0 := by
    have h := hWh.apply 0 0
    exact Complex.conj_eq_iff_im.mp ((starRingEnd_apply _).trans h)
  have hW11 : (W 1 1).im = 0 := by
    have h := hWh.apply 1 1
    exact Complex.conj_eq_iff_im.mp ((starRingEnd_apply _).trans h)
  have hW10 : W 1 0 = star (W 0 1) := (hWh.apply 1 0).symm
  have htrre : Z.trace.re = (W 0 0).re + (W 1 1).re := by
    rw [← htrW, Matrix.trace_fin_two, Complex.add_re]
  have hdetre : Z.det.re = (W 0 0).re * (W 1 1).re - ((W 0 1).re ^ 2 + (W 0 1).im ^ 2) := by
    rw [← hdetW, Matrix.det_fin_two, hW10]
    simp only [Complex.sub_re, Complex.mul_re, hW00, hW11, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hval : (ρ * Z).trace.re
      = hρ.eigenvalues 0 * (W 0 0).re + hρ.eigenvalues 1 * (W 1 1).re := by
    rw [htrρ, Matrix.trace_fin_two]
    simp [hd, Matrix.diagonal_mul, Complex.re_ofReal_mul]
  rw [hval]
  refine real_key hm (hev 0) (hev 1) (by rw [← htrre]; exact htr) ?_
  rw [htrre, hdetre] at hdisc
  nlinarith [hdisc, mul_nonneg (sq_nonneg (M - m)) (add_nonneg (sq_nonneg (W 0 1).re) (sq_nonneg (W 0 1).im))]

set_option maxHeartbeats 1000000 in
/-- **The rank-one case.** `S`, `T` positive semidefinite of determinant zero, `X ≥ 0` with
`X² = S² + T²`, `ρ` positive definite with eigenvalues in `[m, M]`, and `c` satisfying the
symmetric-case bound for `κ = M/m`: then `Tr(ρ X) ≤ c Tr(ρ (S + T))`. -/
theorem rank_one {ρ S T X : M2} {m M c : ℝ} (hρ : ρ.PosDef) (hm : 0 < m) (hmM : m ≤ M)
    (hev : ∀ i, m ≤ hρ.isHermitian.eigenvalues i ∧ hρ.isHermitian.eigenvalues i ≤ M)
    (hc1 : 1 ≤ c) (hS : SymmBound (M / m) c)
    (hSp : S.PosSemidef) (hTp : T.PosSemidef) (hXp : X.PosSemidef)
    (hdS : S.det = 0) (hdT : T.det = 0) (hXX : X * X = S * S + T * T) :
    (ρ * X).trace.re ≤ c * (ρ * (S + T)).trace.re := by
  -- real data
  set σ := S.trace.re with hσdef
  set τ := T.trace.re with hτdef
  set x₀ := X.trace.re with hxdef
  set d := X.det.re with hddef
  set D := (S + T).det.re with hDdef
  have eσ : (σ : ℂ) = S.trace := ofReal_re_of_nonneg hSp.trace_nonneg
  have eτ : (τ : ℂ) = T.trace := ofReal_re_of_nonneg hTp.trace_nonneg
  have ex : (x₀ : ℂ) = X.trace := ofReal_re_of_nonneg hXp.trace_nonneg
  have ed : (d : ℂ) = X.det := ofReal_re_of_nonneg hXp.det_nonneg
  have eD : (D : ℂ) = (S + T).det := ofReal_re_of_nonneg (hSp.add hTp).det_nonneg
  have hσ0 : 0 ≤ σ := re_nonneg_of_nonneg hSp.trace_nonneg
  have hτ0 : 0 ≤ τ := re_nonneg_of_nonneg hTp.trace_nonneg
  have hx0 : 0 ≤ x₀ := re_nonneg_of_nonneg hXp.trace_nonneg
  have hd0 : 0 ≤ d := re_nonneg_of_nonneg hXp.det_nonneg
  have hD0 : 0 ≤ D := re_nonneg_of_nonneg (hSp.add hTp).det_nonneg
  -- S² = σ S, T² = τ T
  have hS2 : S * S = (σ : ℂ) • S := by
    rw [cayley_hamilton, hdS, eσ, zero_smul, sub_zero]
  have hT2 : T * T = (τ : ℂ) • T := by
    rw [cayley_hamilton, hdT, eτ, zero_smul, sub_zero]
  have hK : X * X = (σ : ℂ) • S + (τ : ℂ) • T := by rw [hXX, hS2, hT2]
  -- D ≤ σ τ
  have hD1 : D ≤ σ * τ := by
    have h := det_add S T
    rw [hdS, hdT] at h
    have hST : 0 ≤ (S * T).trace.re := re_nonneg_of_nonneg (Subadditivity.trace_mul_nonneg hSp hTp)
    have : D = σ * τ - (S * T).trace.re := by
      rw [hDdef, h, ← eσ, ← eτ]; simp
    linarith
  -- d² = σ τ D
  have hd2 : d ^ 2 = σ * τ * D := by
    have h1 : (X * X).det = X.det ^ 2 := by rw [Matrix.det_mul]; ring
    have h2 := det_lin S T (σ : ℂ) (τ : ℂ) 0
    rw [zero_smul, sub_zero, hdS, hdT] at h2
    rw [hK, h2, ← ed, ← eD] at h1
    have h3 : ((d ^ 2 : ℝ) : ℂ) = ((σ * τ * D : ℝ) : ℂ) := by
      push_cast; rw [← h1]; ring
    exact_mod_cast h3
  -- x₀² = σ² + τ² + 2 d
  have hx2 : x₀ ^ 2 = σ ^ 2 + τ ^ 2 + 2 * d := by
    have h1 := trace_mul_self X
    rw [hK, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ← eσ, ← eτ, ← ex, ← ed,
      smul_eq_mul, smul_eq_mul] at h1
    have h3 : ((x₀ ^ 2 : ℝ) : ℂ) = ((σ ^ 2 + τ ^ 2 + 2 * d : ℝ) : ℂ) := by
      push_cast; linear_combination -h1
    exact_mod_cast h3
  have hκ : 1 ≤ M / m := by rw [le_div_iff₀ hm]; linarith
  obtain ⟨Hi, Hii⟩ := real_main hκ hc1 hS hσ0 hτ0 hD0 hD1 hd0 hd2 hx0 hx2
  -- x₀ X = σ S + τ T + d
  have hXlin : (x₀ : ℂ) • X = (σ : ℂ) • S + (τ : ℂ) • T + (d : ℂ) • (1 : M2) := by
    have h := cayley_hamilton X
    rw [← ex, ← ed, hK] at h
    rw [h]; abel
  -- the matrix Z
  set Z : M2 := (x₀ : ℂ) • ((c : ℂ) • (S + T) - X) with hZdef
  have hZ' : Z = ((c * x₀ - σ : ℝ) : ℂ) • S + ((c * x₀ - τ : ℝ) : ℂ) • T - (d : ℂ) • (1 : M2) := by
    rw [hZdef, smul_sub, hXlin, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hZh : Z.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hZdef, conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_add,
      hSp.isHermitian.eq, hTp.isHermitian.eq, hXp.isHermitian.eq]
    simp only [Complex.star_def, Complex.conj_ofReal]
  have htrZ : Z.trace = ((σ * (c * x₀ - σ) + τ * (c * x₀ - τ) - 2 * d : ℝ) : ℂ) := by
    rw [hZ', trace_lin, ← eσ, ← eτ]; push_cast; ring
  have hdetZ : Z.det = (((c * x₀ - σ) * (c * x₀ - τ) * D
      - d * (σ * (c * x₀ - σ) + τ * (c * x₀ - τ)) + d ^ 2 : ℝ) : ℂ) := by
    rw [hZ', det_lin, ← eD, hdS, hdT, ← eσ, ← eτ]; push_cast; ring
  have hkey := key2 hZh hρ.isHermitian hm hev
    (by rw [htrZ, Complex.ofReal_re]; exact Hi)
    (by
      rw [htrZ, hdetZ, Complex.ofReal_re, Complex.ofReal_re]
      have e1 : M - m = m * (M / m - 1) := by
        rw [mul_sub, mul_one, mul_comm m (M / m), div_mul_cancel₀ M hm.ne']
      have e2 : M + m = m * (M / m + 1) := by
        rw [mul_add, mul_one, mul_comm m (M / m), div_mul_cancel₀ M hm.ne']
      rw [e1, e2]
      have := mul_le_mul_of_nonneg_left Hii (sq_nonneg m)
      linarith [this])
  have hlin : (ρ * Z).trace.re = x₀ * (c * (ρ * (S + T)).trace.re - (ρ * X).trace.re) := by
    rw [hZdef, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, trace_smul, trace_sub,
      trace_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.sub_re,
      Complex.re_ofReal_mul]
  rw [hlin] at hkey
  rcases eq_or_lt_of_le hx0 with hx00 | hxpos
  · -- x₀ = 0 forces X = 0
    have hsum0 : σ ^ 2 + τ ^ 2 + 2 * d = 0 := by rw [← hx2, ← hx00]; ring
    have h1 := sq_nonneg σ
    have h2 := sq_nonneg τ
    have hσ00 : σ = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have hτ00 : τ = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have hX0 : X = 0 := by
      have h : Xᴴ * X = 0 := by
        rw [hXp.isHermitian.eq, hK, hσ00, hτ00]; simp
      exact Matrix.conjTranspose_mul_self_eq_zero.mp h
    have hnn : 0 ≤ (ρ * (S + T)).trace.re :=
      re_nonneg_of_nonneg (Subadditivity.trace_mul_nonneg hρ.posSemidef (hSp.add hTp))
    rw [hX0, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    exact mul_nonneg (by linarith) hnn
  · have := nonneg_of_mul_nonneg_right hkey hxpos
    linarith


/-! ## Part 3: reduction of general `S`, `T` to the rank-one case -/

/-- `A ↦ Tr(ρ A^{1/2})`. -/
noncomputable def F (ρ A : M2) : ℝ := (ρ * CFC.sqrt A).trace.re

/-- Operator concavity of the square root (Mathlib's `CFC.concaveOn_sqrt`, for matrices with the
operator norm), tested against `ρ ≥ 0`. -/
lemma F_concave {ρ A B : M2} (hρ : ρ.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * F ρ A + (1 - t) * F ρ B ≤ F ρ (t • A + (1 - t) • B) := by
  have hle : t • CFC.sqrt A + (1 - t) • CFC.sqrt B ≤ CFC.sqrt (t • A + (1 - t) • B) := by
    open scoped Matrix.Norms.L2Operator in
    exact CFC.concaveOn_sqrt.2 hA.nonneg hB.nonneg ht0 (by linarith) (by ring)
  have hpsd := Matrix.le_iff.mp hle
  have h0 := re_nonneg_of_nonneg (Subadditivity.trace_mul_nonneg hρ hpsd)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_add, Matrix.trace_add,
    Complex.add_re, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul] at h0
  unfold F
  linarith

lemma F_zero (ρ : M2) : F ρ 0 = 0 := by
  simp [F, CFC.sqrt_zero]

lemma psd_smul {A : M2} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) : (r • A).PosSemidef := by
  have : r • A = (r : ℂ) • A := by
    ext i j; simp [Complex.real_smul]
  rw [this]
  exact hA.smul (by exact_mod_cast hr)

/-- Three applications of concavity: for `G₀, G₁ ≥ 0` and `a₀, a₁ ∈ [0, 1]`. -/
lemma F_comb {ρ G0 G1 : M2} (hρ : ρ.PosSemidef) (h0 : G0.PosSemidef) (h1 : G1.PosSemidef)
    {a0 a1 : ℝ} (ha0 : 0 ≤ a0) (ha0' : a0 ≤ 1) (ha1 : 0 ≤ a1) (ha1' : a1 ≤ 1) :
    a0 * a1 * F ρ (G0 + G1) + a0 * (1 - a1) * F ρ G0 + (1 - a0) * a1 * F ρ G1
      ≤ F ρ (a0 • G0 + a1 • G1) := by
  have e1 : a0 • G0 + a1 • G1 = a0 • (G0 + a1 • G1) + (1 - a0) • (a1 • G1) := by
    ext i j; simp [Complex.real_smul]; ring
  have e2 : G0 + a1 • G1 = a1 • (G0 + G1) + (1 - a1) • G0 := by
    ext i j; simp [Complex.real_smul]; ring
  have e3 : a1 • G1 = a1 • G1 + (1 - a1) • (0 : M2) := by simp
  have p1 : (G0 + a1 • G1).PosSemidef := h0.add (psd_smul h1 ha1)
  have p2 : (a1 • G1).PosSemidef := psd_smul h1 ha1
  have c1 := F_concave hρ p1 p2 ha0 ha0'
  have c2 := F_concave hρ (h0.add h1) h0 ha1 ha1'
  have c3 := F_concave hρ h1 PosSemidef.zero ha1 ha1'
  rw [← e1] at c1
  rw [← e2] at c2
  rw [← e3, F_zero] at c3
  have d2 := mul_le_mul_of_nonneg_left c2 ha0
  have d3 := mul_le_mul_of_nonneg_left c3 (by linarith : (0:ℝ) ≤ 1 - a0)
  nlinarith [c1, d2, d3]

lemma sqrt_det_zero {G : M2} (hG : G.PosSemidef) (h : G.det = 0) : (CFC.sqrt G).det = 0 := by
  have e := CFC.sqrt_mul_sqrt_self G hG.nonneg
  have : (CFC.sqrt G).det * (CFC.sqrt G).det = 0 := by rw [← Matrix.det_mul, e, h]
  exact mul_self_eq_zero.mp this

lemma det_zero_of_sq {S T X : M2} (hSp : S.PosSemidef) (hTp : T.PosSemidef)
    (hXX : X * X = S * S + T * T) (hdet : X.det = 0) : S.det = 0 := by
  obtain ⟨v, hv0, hXv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hSS : (S * S).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self S; rwa [hSp.isHermitian.eq] at this
  have hTT : (T * T).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self T; rwa [hTp.isHermitian.eq] at this
  have hsum : (S * S + T * T) *ᵥ v = 0 := by
    rw [← hXX, ← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_zero]
  have hdot : star v ⬝ᵥ (S * S) *ᵥ v + star v ⬝ᵥ (T * T) *ᵥ v = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hsum, dotProduct_zero]
  have hs0 := hSS.dotProduct_mulVec_nonneg v
  have ht0 := hTT.dotProduct_mulVec_nonneg v
  have hsz : star v ⬝ᵥ (S * S) *ᵥ v = 0 := by
    apply le_antisymm _ hs0
    rw [eq_neg_of_add_eq_zero_left hdot]
    exact neg_nonpos.mpr ht0
  have hSv := hSS.dotProduct_mulVec_zero_iff.mp hsz
  have hdSS : (S * S).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hSv⟩
  rw [Matrix.det_mul] at hdSS
  exact mul_self_eq_zero.mp hdSS

set_option maxHeartbeats 1000000 in
/-- **The inequality in `M_2(ℂ)`** for all positive semidefinite `S`, `T` (square roots of `A`,
`B`) and `X` with `X² = S² + T²`. -/
theorem main_ineq {ρ S T X : M2} {m M c : ℝ} (hρ : ρ.PosDef) (hm : 0 < m) (hmM : m ≤ M)
    (hev : ∀ i, m ≤ hρ.isHermitian.eigenvalues i ∧ hρ.isHermitian.eigenvalues i ≤ M)
    (hc1 : 1 ≤ c) (hS : SymmBound (M / m) c)
    (hSp : S.PosSemidef) (hTp : T.PosSemidef) (hXp : X.PosSemidef)
    (hXX : X * X = S * S + T * T) :
    (ρ * X).trace.re ≤ c * (ρ * (S + T)).trace.re := by
  by_cases hdet : X.det = 0
  · have hdS := det_zero_of_sq hSp hTp hXX hdet
    have hdT := det_zero_of_sq hTp hSp (by rw [hXX]; abel) hdet
    exact rank_one hρ hm hmM hev hc1 hS hSp hTp hXp hdS hdT hXX
  have hu : IsUnit X.det := isUnit_iff_ne_zero.mpr hdet
  set Xi : M2 := X⁻¹ with hXidef
  have hXiX : Xi * X = 1 := Matrix.nonsing_inv_mul X hu
  have hXXi : X * Xi = 1 := Matrix.mul_nonsing_inv X hu
  have hXih : Xi.IsHermitian := hXp.isHermitian.inv
  have hSS : (S * S).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self S; rwa [hSp.isHermitian.eq] at this
  have hTT : (T * T).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self T; rwa [hTp.isHermitian.eq] at this
  set C : M2 := Xi * (S * S) * Xi with hCdef
  have hCp : C.PosSemidef := by
    have := hSS.mul_mul_conjTranspose_same Xi; rwa [hXih.eq] at this
  have hC1p : (Xi * (T * T) * Xi).PosSemidef := by
    have := hTT.mul_mul_conjTranspose_same Xi; rwa [hXih.eq] at this
  have hCsum : Xi * (T * T) * Xi = 1 - C := by
    have h : C + Xi * (T * T) * Xi = 1 := by
      rw [hCdef, ← Matrix.add_mul, ← Matrix.mul_add, ← hXX, ← Matrix.mul_assoc, hXiX,
        Matrix.one_mul, hXXi]
    rw [← h]; abel
  -- spectral decomposition of C
  set U : M2 := (hCp.isHermitian.eigenvectorUnitary : M2) with hUdef
  set e : Fin 2 → ℝ := hCp.isHermitian.eigenvalues with hedef
  have hs : C = U * diagonal (RCLike.ofReal ∘ e) * star U := hCp.isHermitian.spectral_theorem
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hCp.isHermitian.eigenvectorUnitary
  have hU' : star U * U = 1 := Unitary.coe_star_mul_self hCp.isHermitian.eigenvectorUnitary
  have he0 : ∀ i, 0 ≤ e i := fun i => hCp.eigenvalues_nonneg i
  have he1 : ∀ i, e i ≤ 1 := by
    have hconj : star U * (1 - C) * U = diagonal (fun i => 1 - ((e i : ℝ) : ℂ)) := by
      have h1 : star U * C * U = diagonal (RCLike.ofReal ∘ e) := by
        rw [hs]
        calc star U * (U * diagonal (RCLike.ofReal ∘ e) * star U) * U
            = (star U * U) * diagonal (RCLike.ofReal ∘ e) * (star U * U) := by
              simp only [Matrix.mul_assoc]
          _ = diagonal (RCLike.ofReal ∘ e) := by rw [hU', Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU', h1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
    have hpsd : (star U * (1 - C) * U).PosSemidef := by
      have := hC1p.mul_mul_conjTranspose_same (star U)
      rwa [hCsum, star_eq_conjTranspose, conjTranspose_conjTranspose] at this
    rw [hconj] at hpsd
    intro i
    have h := posSemidef_diagonal_iff.mp hpsd i
    have := re_nonneg_of_nonneg h
    simpa using this
  -- the two eigenprojections
  set E0 : M2 := diagonal ![(1 : ℂ), 0] with hE0
  set E1 : M2 := diagonal ![(0 : ℂ), 1] with hE1
  set P0 : M2 := U * E0 * star U with hP0
  set P1 : M2 := U * E1 * star U with hP1
  have hE0p : E0.PosSemidef := posSemidef_diagonal_iff.mpr (fun i => by fin_cases i <;> simp)
  have hE1p : E1.PosSemidef := posSemidef_diagonal_iff.mpr (fun i => by fin_cases i <;> simp)
  have hP0p : P0.PosSemidef := by
    have := hE0p.mul_mul_conjTranspose_same U; rwa [← star_eq_conjTranspose] at this
  have hP1p : P1.PosSemidef := by
    have := hE1p.mul_mul_conjTranspose_same U; rwa [← star_eq_conjTranspose] at this
  have hdetU : U.det * (star U).det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
  have hP0d : P0.det = 0 := by
    rw [hP0, Matrix.det_mul, Matrix.det_mul, hE0, det_diagonal, Fin.prod_univ_two]; simp
  have hP1d : P1.det = 0 := by
    rw [hP1, Matrix.det_mul, Matrix.det_mul, hE1, det_diagonal, Fin.prod_univ_two]; simp
  have hPsum : P0 + P1 = 1 := by
    have : E0 + E1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hE0, hE1]
    rw [hP0, hP1, ← Matrix.add_mul, ← Matrix.mul_add, this, Matrix.mul_one, hU]
  have hCdec : C = e 0 • P0 + e 1 • P1 := by
    have hD : diagonal (RCLike.ofReal ∘ e) = e 0 • E0 + e 1 • E1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hE0, hE1, Complex.real_smul]
    rw [hs, hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  -- G_i = X P_i X
  set G0 : M2 := X * P0 * X with hG0
  set G1 : M2 := X * P1 * X with hG1
  have hG0p : G0.PosSemidef := by
    have := hP0p.mul_mul_conjTranspose_same X; rwa [hXp.isHermitian.eq] at this
  have hG1p : G1.PosSemidef := by
    have := hP1p.mul_mul_conjTranspose_same X; rwa [hXp.isHermitian.eq] at this
  have hG0d : G0.det = 0 := by rw [hG0, Matrix.det_mul, Matrix.det_mul, hP0d]; ring
  have hG1d : G1.det = 0 := by rw [hG1, Matrix.det_mul, Matrix.det_mul, hP1d]; ring
  have hGsum : G0 + G1 = X * X := by
    rw [hG0, hG1, ← Matrix.add_mul, ← Matrix.mul_add, hPsum, Matrix.mul_one]
  have hSdec : S * S = e 0 • G0 + e 1 • G1 := by
    have h1 : X * C * X = S * S := by
      rw [hCdef]
      calc X * (Xi * (S * S) * Xi) * X = (X * Xi) * (S * S) * (Xi * X) := by
            simp only [Matrix.mul_assoc]
        _ = S * S := by rw [hXXi, hXiX, Matrix.one_mul, Matrix.mul_one]
    rw [← h1, hCdec, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hTdec : T * T = (1 - e 0) • G0 + (1 - e 1) • G1 := by
    have h1 : T * T = X * X - S * S := by rw [hXX]; abel
    rw [h1, ← hGsum, hSdec, sub_smul, sub_smul, one_smul, one_smul]
    abel
  -- concavity
  have hρp := hρ.posSemidef
  have k1 := F_comb hρp hG0p hG1p (he0 0) (he1 0) (he0 1) (he1 1)
  have k2 := F_comb (a0 := 1 - e 0) (a1 := 1 - e 1) hρp hG0p hG1p (by linarith [he1 0]) (by linarith [he0 0])
    (by linarith [he1 1]) (by linarith [he0 1])
  rw [← hSdec] at k1
  rw [← hTdec] at k2
  have fS : F ρ (S * S) = (ρ * S).trace.re := by
    unfold F; rw [CFC.sqrt_mul_self S hSp.nonneg]
  have fT : F ρ (T * T) = (ρ * T).trace.re := by
    unfold F; rw [CFC.sqrt_mul_self T hTp.nonneg]
  have fX : F ρ (G0 + G1) = (ρ * X).trace.re := by
    unfold F; rw [hGsum, CFC.sqrt_mul_self X hXp.nonneg]
  rw [fS, fX] at k1
  rw [fT, fX] at k2
  -- the rank-one case for the pair (√G₀, √G₁)
  have hr := rank_one hρ hm hmM hev hc1 hS (CFC.sqrt_nonneg G0).posSemidef
    (CFC.sqrt_nonneg G1).posSemidef hXp (sqrt_det_zero hG0p hG0d) (sqrt_det_zero hG1p hG1d)
    (by rw [CFC.sqrt_mul_sqrt_self G0 hG0p.nonneg, CFC.sqrt_mul_sqrt_self G1 hG1p.nonneg, hGsum])
  have hr' : (ρ * X).trace.re ≤ c * (F ρ G0 + F ρ G1) := by
    unfold F; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at hr; exact hr
  have hX0 : 0 ≤ (ρ * X).trace.re := re_nonneg_of_nonneg (Subadditivity.trace_mul_nonneg hρp hXp)
  have hsplit : (ρ * (S + T)).trace.re = (ρ * S).trace.re + (ρ * T).trace.re := by
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  rw [hsplit]
  set A := (ρ * X).trace.re
  set B := F ρ G0 + F ρ G1
  set a0 := e 0
  set a1 := e 1
  have ha0 := he0 0
  have ha0' := he1 0
  have ha1 := he0 1
  have ha1' := he1 1
  have hw1 : 0 ≤ a0 * a1 + (1 - a0) * (1 - a1) := by
    have := mul_nonneg ha0 ha1
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - a0) (by linarith : (0:ℝ) ≤ 1 - a1)
    linarith
  have hw2 : 0 ≤ a0 * (1 - a1) + (1 - a0) * a1 := by
    have := mul_nonneg ha0 (by linarith : (0:ℝ) ≤ 1 - a1)
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - a0) ha1
    linarith
  have hsum : (a0 * a1 + (1 - a0) * (1 - a1)) * A + (a0 * (1 - a1) + (1 - a0) * a1) * B
      ≤ (ρ * S).trace.re + (ρ * T).trace.re := by
    have e : (1 - a0) * (1 - (1 - a1)) = (1 - a0) * a1 := by ring
    have e' : (1 - (1 - a0)) * (1 - a1) = a0 * (1 - a1) := by ring
    nlinarith [k1, k2]
  have hcA : A ≤ c * A := by nlinarith
  have hcB : A ≤ c * B := hr'
  have t1 := mul_le_mul_of_nonneg_left hcA hw1
  have t2 := mul_le_mul_of_nonneg_left hcB hw2
  have t3 := mul_le_mul_of_nonneg_left hsum (by linarith : (0:ℝ) ≤ c)
  nlinarith [t1, t2, t3]


/-! ## Part 4: the constants `t_{1/2}(κ)` and `c_{1/2}^T(ρ)` on `M_2(ℂ)` -/

/-- The paper's `t_p(κ) = max_{0 ≤ x ≤ 1} 2^{p-1} (κ x^p + (1 - x)^p) / (κ x + 1 - x)`
(Section 5.10), as a supremum over `[0, 1]`. -/
noncomputable def tp (p κ : ℝ) : ℝ :=
  sSup ((fun x : ℝ => (2 : ℝ) ^ (p - 1) * ((κ * x ^ p + (1 - x) ^ p) / (κ * x + 1 - x)))
    '' Set.Icc 0 1)

lemma tfun_eq (κ x : ℝ) :
    (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * ((κ * x ^ (1 / 2 : ℝ) + (1 - x) ^ (1 / 2 : ℝ)) / (κ * x + 1 - x))
      = (κ * Real.sqrt x + Real.sqrt (1 - x)) / (Real.sqrt 2 * (κ * x + 1 - x)) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have h : (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt 2)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]
  rw [h, inv_mul_eq_div, div_div, mul_comm (κ * x + 1 - x)]

lemma tfun_le {κ x : ℝ} (hκ : 1 ≤ κ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (κ * Real.sqrt x + Real.sqrt (1 - x)) / (Real.sqrt 2 * (κ * x + 1 - x)) ≤ κ + 1 := by
  have h2 : 1 ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2); rwa [Real.sqrt_one] at this
  have hD : 1 ≤ κ * x + 1 - x := by nlinarith
  have hs1 : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt hx1; rwa [Real.sqrt_one] at this
  have hs2 : Real.sqrt (1 - x) ≤ 1 := by
    have := Real.sqrt_le_sqrt (by linarith : 1 - x ≤ 1); rwa [Real.sqrt_one] at this
  have hpos : 0 < Real.sqrt 2 * (κ * x + 1 - x) := by positivity
  rw [div_le_iff₀ hpos]
  have h3 : 1 ≤ Real.sqrt 2 * (κ * x + 1 - x) := by nlinarith
  have h4 : κ * Real.sqrt x + Real.sqrt (1 - x) ≤ κ + 1 := by nlinarith
  nlinarith

lemma bddAbove_t {κ : ℝ} (hκ : 1 ≤ κ) :
    BddAbove ((fun x : ℝ => (2 : ℝ) ^ ((1 / 2 : ℝ) - 1)
      * ((κ * x ^ (1 / 2 : ℝ) + (1 - x) ^ (1 / 2 : ℝ)) / (κ * x + 1 - x))) '' Set.Icc 0 1) := by
  refine ⟨κ + 1, ?_⟩
  rintro y ⟨x, ⟨hx0, hx1⟩, rfl⟩
  simp only
  rw [tfun_eq]
  exact tfun_le hκ hx0 hx1

lemma le_t {κ x : ℝ} (hκ : 1 ≤ κ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (κ * Real.sqrt x + Real.sqrt (1 - x)) / (Real.sqrt 2 * (κ * x + 1 - x)) ≤ tp (1 / 2) κ := by
  rw [← tfun_eq]
  exact le_csSup (bddAbove_t hκ) ⟨x, ⟨hx0, hx1⟩, rfl⟩

/-- `t_{1/2}(κ)` satisfies the defining inequality, and `t_{1/2}(κ) ≥ 1`. -/
theorem bound_t {κ : ℝ} (hκ : 1 ≤ κ) : Bound κ (tp (1 / 2) κ) ∧ 1 ≤ tp (1 / 2) κ := by
  have h2pos : 0 < Real.sqrt 2 := by positivity
  refine ⟨fun x hx0 hx1 => ?_, ?_⟩
  · have h := le_t hκ hx0 hx1
    have hD : 0 < Real.sqrt 2 * (κ * x + 1 - x) := by
      have : 0 < κ * x + 1 - x := by nlinarith
      positivity
    rw [div_le_iff₀ hD] at h
    linarith
  · have h := le_t hκ (x := 1 / 2) (by norm_num) (by norm_num)
    have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [e] at h
    have h1 : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hval : (κ * Real.sqrt (1 / 2) + Real.sqrt (1 / 2))
        / (Real.sqrt 2 * (κ * (1 / 2) + 1 - 1 / 2)) = 1 := by
      have hD : Real.sqrt 2 * (κ * (1 / 2) + 1 - 1 / 2) ≠ 0 := by
        have : 0 < κ * (1 / 2) + 1 - 1 / 2 := by linarith
        positivity
      rw [div_eq_one_iff_eq hD]
      linear_combination ((κ + 1) * Real.sqrt 2 / 2) * h1 - ((κ + 1) * Real.sqrt (1 / 2) / 2) * h2
    linarith [hval]

lemma eig_bounds {ρ : M2} (hρ : ρ.PosDef) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) :
    0 < b ∧ b ≤ a ∧ ∀ i, b ≤ hρ.isHermitian.eigenvalues i ∧ hρ.isHermitian.eigenvalues i ≤ a := by
  obtain ⟨⟨i0, hi0⟩, hbmin⟩ := hb
  have hbpos : 0 < b := hi0 ▸ hρ.eigenvalues_pos i0
  exact ⟨hbpos, hbmin ha.1, fun i => ⟨hbmin (Set.mem_range_self i), ha.2 (Set.mem_range_self i)⟩⟩

/-- Every quotient is at most `t_{1/2}(κ)`. -/
theorem quotient_le_t {ρ : M2} (hρ : ρ.PosDef) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) {r : ℝ} (hr : r ∈ Subadditivity.quotients ρ) :
    r ≤ tp (1 / 2) (a / b) := by
  obtain ⟨hbpos, hab, hev⟩ := eig_bounds hρ ha hb
  have hκ : 1 ≤ a / b := by rw [le_div_iff₀ hbpos]; linarith
  obtain ⟨hB, h1⟩ := bound_t hκ
  obtain ⟨A, B, hA, hB', hne, rfl⟩ := hr
  have h := main_ineq hρ hbpos hab hev h1 (symmBound_of_bound hB)
    (CFC.sqrt_nonneg A).posSemidef (CFC.sqrt_nonneg B).posSemidef
    (CFC.sqrt_nonneg (A + B)).posSemidef
    (by rw [CFC.sqrt_mul_sqrt_self (A + B) (hA.add hB').nonneg,
      CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self B hB'.nonneg])
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at h
  have h0A : 0 ≤ (ρ * CFC.sqrt A).trace.re :=
    re_nonneg_of_nonneg (Subadditivity.trace_mul_nonneg hρ.posSemidef (CFC.sqrt_nonneg A).posSemidef)
  have h0B : 0 ≤ (ρ * CFC.sqrt B).trace.re :=
    re_nonneg_of_nonneg (Subadditivity.trace_mul_nonneg hρ.posSemidef (CFC.sqrt_nonneg B).posSemidef)
  have hpos : 0 < (ρ * CFC.sqrt A).trace.re + (ρ * CFC.sqrt B).trace.re :=
    lt_of_le_of_ne (add_nonneg h0A h0B) (Ne.symm hne)
  rw [div_le_iff₀ hpos]
  linarith

/-- **Upper bound.** `c_{1/2}^T(ρ) ≤ t_{1/2}(κ(ρ))` for every positive definite `ρ ∈ M_2(ℂ)`. -/
theorem cT_le_t {ρ : M2} (hρ : ρ.PosDef) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) :
    Subadditivity.cT ρ ≤ tp (1 / 2) (a / b) := by
  obtain ⟨hbpos, hab, -⟩ := eig_bounds hρ ha hb
  have hκ : 1 ≤ a / b := by rw [le_div_iff₀ hbpos]; linarith
  exact Real.sSup_le (fun _ hr => quotient_le_t hρ ha hb hr) (by linarith [(bound_t hκ).2])

/-- The paper's lower-bound configuration (proof of Theorem 5.40(c)), in the eigenbasis of `ρ`:
`S`, `T` the projections onto `(p, ±q)`, `X = diag(√2 p, √2 q)`. -/
theorem witness {ρ : M2} (hρ : ρ.PosDef) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p ^ 2 + q ^ 2 = 1) :
    (hρ.isHermitian.eigenvalues 0 * (Real.sqrt 2 * p) + hρ.isHermitian.eigenvalues 1 * (Real.sqrt 2 * q))
      / (2 * (hρ.isHermitian.eigenvalues 0 * p ^ 2 + hρ.isHermitian.eigenvalues 1 * q ^ 2))
      ∈ Subadditivity.quotients ρ := by
  set l := hρ.isHermitian.eigenvalues with hl
  set U : M2 := (hρ.isHermitian.eigenvectorUnitary : M2) with hUdef
  set d : Fin 2 → ℂ := RCLike.ofReal ∘ l with hd
  have hs : ρ = U * diagonal d * star U := hρ.isHermitian.spectral_theorem
  have hU' : star U * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hpqc : (p : ℂ) * p + (q : ℂ) * q = 1 := by
    have : ((p ^ 2 + q ^ 2 : ℝ) : ℂ) = 1 := by rw [hpq]; simp
    push_cast at this; linear_combination this
  have h2c : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    have : ((Real.sqrt 2 * Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [Real.mul_self_sqrt (by norm_num)]; simp
    push_cast at this; exact this
  -- the configuration in the eigenbasis
  set B1 : Matrix (Fin 1) (Fin 2) ℂ := !![(p : ℂ), (q : ℂ)] with hB1
  set B2 : Matrix (Fin 1) (Fin 2) ℂ := !![(p : ℂ), -(q : ℂ)] with hB2
  set S' : M2 := B1ᴴ * B1 with hS'
  set T' : M2 := B2ᴴ * B2 with hT'
  set X' : M2 := diagonal ![((Real.sqrt 2 * p : ℝ) : ℂ), ((Real.sqrt 2 * q : ℝ) : ℂ)] with hX'
  have hB1n : B1 * B1ᴴ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [hB1, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    linear_combination hpqc
  have hB2n : B2 * B2ᴴ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [hB2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    linear_combination hpqc
  have hSS' : S' * S' = S' := by
    rw [hS', Matrix.mul_assoc, ← Matrix.mul_assoc B1, hB1n, Matrix.one_mul]
  have hTT' : T' * T' = T' := by
    rw [hT', Matrix.mul_assoc, ← Matrix.mul_assoc B2, hB2n, Matrix.one_mul]
  have hXX' : X' * X' = S' + T' := by
    rw [hX', diagonal_mul_diagonal, hS', hT']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hB1, hB2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
      first | ring1 | linear_combination ((p : ℂ) * p) * h2c | linear_combination ((q : ℂ) * q) * h2c
  have hS'p : S'.PosSemidef := posSemidef_conjTranspose_mul_self B1
  have hT'p : T'.PosSemidef := posSemidef_conjTranspose_mul_self B2
  have hX'p : X'.PosSemidef := by
    refine posSemidef_diagonal_iff.mpr (fun i => ?_)
    fin_cases i
    · exact Complex.zero_le_real.mpr (mul_nonneg (Real.sqrt_nonneg 2) hp)
    · exact Complex.zero_le_real.mpr (mul_nonneg (Real.sqrt_nonneg 2) hq)
  -- conjugate into the original basis
  have conj_psd : ∀ Y : M2, Y.PosSemidef → (U * Y * star U).PosSemidef := fun Y hY => by
    have := hY.mul_mul_conjTranspose_same U; rwa [← star_eq_conjTranspose] at this
  have conj_mul : ∀ Y Z : M2, (U * Y * star U) * (U * Z * star U) = U * (Y * Z) * star U := by
    intro Y Z
    calc (U * Y * star U) * (U * Z * star U) = U * Y * (star U * U) * Z * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Y * Z) * star U := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have conj_tr : ∀ Y : M2, (ρ * (U * Y * star U)).trace = (diagonal d * Y).trace := by
    intro Y
    rw [hs]
    calc (U * diagonal d * star U * (U * Y * star U)).trace
        = (U * (diagonal d * (star U * U) * Y * star U)).trace := by simp only [Matrix.mul_assoc]
      _ = (diagonal d * (star U * U) * Y * star U * U).trace := by rw [Matrix.trace_mul_comm]
      _ = (diagonal d * Y).trace := by
          rw [hU', Matrix.mul_one, Matrix.mul_assoc, hU', Matrix.mul_one]
  have hXX : (U * X' * star U) * (U * X' * star U)
      = (U * S' * star U) * (U * S' * star U) + (U * T' * star U) * (U * T' * star U) := by
    rw [conj_mul, conj_mul, conj_mul, hSS', hTT', hXX', Matrix.mul_add, Matrix.add_mul]
  have vS : (ρ * (U * S' * star U)).trace.re = l 0 * p ^ 2 + l 1 * q ^ 2 := by
    rw [conj_tr, Matrix.trace_fin_two]
    simp [hd, hS', hB1, Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, Complex.star_def]
    try ring
  have vT : (ρ * (U * T' * star U)).trace.re = l 0 * p ^ 2 + l 1 * q ^ 2 := by
    rw [conj_tr, Matrix.trace_fin_two]
    simp [hd, hT', hB2, Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, Complex.star_def]
    try ring
  have vX : (ρ * (U * X' * star U)).trace.re
      = l 0 * (Real.sqrt 2 * p) + l 1 * (Real.sqrt 2 * q) := by
    rw [conj_tr, Matrix.trace_fin_two]
    simp [hd, hX', Matrix.diagonal_mul]
    try ring
  have hl0 : 0 < l 0 := hρ.eigenvalues_pos 0
  have hl1 : 0 < l 1 := hρ.eigenvalues_pos 1
  have hden : 0 < l 0 * p ^ 2 + l 1 * q ^ 2 := by
    rcases le_total (l 0) (l 1) with h | h
    · have := mul_le_mul_of_nonneg_right h (sq_nonneg q)
      nlinarith
    · have := mul_le_mul_of_nonneg_right h (sq_nonneg p)
      nlinarith
  have hmem := Subadditivity.mem_quotients_of_sq (ρ := ρ) (conj_psd S' hS'p) (conj_psd T' hT'p)
    (conj_psd X' hX'p) hXX (by rw [vS, vT]; linarith)
  rw [vX, vS, vT] at hmem
  have e : 2 * (l 0 * p ^ 2 + l 1 * q ^ 2)
      = (l 0 * p ^ 2 + l 1 * q ^ 2) + (l 0 * p ^ 2 + l 1 * q ^ 2) := by ring
  rw [e]; exact hmem

lemma f_eq {κ a b x : ℝ} (hb : 0 < b) (ha : a = κ * b) (hκ : 1 ≤ κ) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    (κ * Real.sqrt x + Real.sqrt (1 - x)) / (Real.sqrt 2 * (κ * x + 1 - x))
      = (a * (Real.sqrt 2 * Real.sqrt x) + b * (Real.sqrt 2 * Real.sqrt (1 - x)))
        / (2 * (a * x + b * (1 - x))) := by
  subst ha
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hD : 0 < κ * x + 1 - x := by nlinarith
  have hD1 : Real.sqrt 2 * (κ * x + 1 - x) ≠ 0 := by positivity
  have hD2 : 2 * (κ * b * x + b * (1 - x)) ≠ 0 := by
    have : 0 < κ * b * x + b * (1 - x) := by
      have := mul_pos hb hD
      nlinarith
    positivity
  rw [div_eq_div_iff hD1 hD2]
  linear_combination (-(b * (κ * Real.sqrt x + Real.sqrt (1 - x)) * (κ * x + 1 - x))) * h2

/-- **Lower bound** (the paper's Theorem 5.40(c), here proved in Lean for `M_2(ℂ)`):
`t_{1/2}(κ(ρ)) ≤ c_{1/2}^T(ρ)`. -/
theorem t_le_cT {ρ : M2} (hρ : ρ.PosDef) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) :
    tp (1 / 2) (a / b) ≤ Subadditivity.cT ρ := by
  obtain ⟨hbpos, hab, hev⟩ := eig_bounds hρ ha hb
  have hκ : 1 ≤ a / b := by rw [le_div_iff₀ hbpos]; linarith
  have hab' : a = a / b * b := (div_mul_cancel₀ a hbpos.ne').symm
  have hbdd : BddAbove (Subadditivity.quotients ρ) := ⟨_, fun _ hr => quotient_le_t hρ ha hb hr⟩
  set l := hρ.isHermitian.eigenvalues with hl
  have hcase : (l 0 = a ∧ l 1 = b) ∨ (l 0 = b ∧ l 1 = a) := by
    obtain ⟨⟨i, hi⟩, -⟩ := ha
    obtain ⟨⟨j, hj⟩, -⟩ := hb
    have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    have h0 := hev 0
    have h1 := hev 1
    rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
    · left; constructor <;> linarith
    · left; constructor <;> linarith
    · right; constructor <;> linarith
    · right; constructor <;> linarith
  refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num, by norm_num⟩) ?_
  rintro y ⟨x, ⟨hx0, hx1⟩, rfl⟩
  simp only
  rw [tfun_eq, f_eq hbpos hab' hκ hx0 hx1]
  have hs1 := Real.sq_sqrt hx0
  have hs2 := Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - x)
  rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hm := witness hρ (Real.sqrt_nonneg x) (Real.sqrt_nonneg (1 - x))
      (by rw [hs1, hs2]; ring)
    rw [← hl, h0, h1, hs1, hs2] at hm
    exact le_csSup hbdd hm
  · have hm := witness hρ (Real.sqrt_nonneg (1 - x)) (Real.sqrt_nonneg x)
      (by rw [hs1, hs2]; ring)
    rw [← hl, h0, h1, hs1, hs2] at hm
    have e1 : b * (Real.sqrt 2 * Real.sqrt (1 - x)) + a * (Real.sqrt 2 * Real.sqrt x)
        = a * (Real.sqrt 2 * Real.sqrt x) + b * (Real.sqrt 2 * Real.sqrt (1 - x)) := by ring
    have e2 : 2 * (b * (1 - x) + a * x) = 2 * (a * x + b * (1 - x)) := by ring
    rw [e1, e2] at hm
    exact le_csSup hbdd hm

/-- **Main theorem.** For every positive definite `ρ ∈ M_2(ℂ)`, with `a`, `b` its largest and
smallest eigenvalue and `κ = a / b`: `c_{1/2}^T(ρ) = t_{1/2}(κ)`. -/
theorem cT_eq_t {ρ : M2} (hρ : ρ.PosDef) {a b : ℝ}
    (ha : IsGreatest (Set.range hρ.isHermitian.eigenvalues) a)
    (hb : IsLeast (Set.range hρ.isHermitian.eigenvalues) b) :
    Subadditivity.cT ρ = tp (1 / 2) (a / b) :=
  le_antisymm (cT_le_t hρ ha hb) (t_le_cT hρ ha hb)



end WeightedALT.SubadditivityM2
