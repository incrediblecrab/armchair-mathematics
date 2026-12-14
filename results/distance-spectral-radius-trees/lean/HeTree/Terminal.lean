import HeTree.Theorem1
import HeTree.Referee

/-! # The terminal distance spectral radius (He, Section 5; Goubko, Conjecture 2): definitions and the terminal variational principle, used by Theorem 3 -/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Terminal distance spectral radius: definitions (He, Section 5; Goubko, Conjecture 2) -/

namespace HeTree

open Finset Matrix

section TermDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Goubko's terminal set `F`: the leaves, the vertices with exactly one neighbour. -/
noncomputable def leaves (G : SimpleGraph V) : Finset V :=
  univ.filter fun a => (G.neighborSet a).ncard = 1

/-- He's terminal distance matrix `C = D_FF`: indexed by the leaves, entries are distances in the
whole tree. -/
noncomputable def tdm (G : SimpleGraph V) : Matrix (leaves G) (leaves G) ℝ :=
  Matrix.of fun i j => (G.dist i.1 j.1 : ℝ)

/-- `r` is the terminal distance spectral radius of `G`: the largest eigenvalue of `C = D_FF`. -/
def IsTermSpectralRadius (G : SimpleGraph V) (r : ℝ) : Prop :=
  IsGreatest {μ : ℝ | IsEigenvalue (tdm G) μ} r

/-- The leaf part of a vector (He's `ι_F` composed with restriction): `y` on the leaves, `0`
elsewhere. -/
noncomputable def lw (G : SimpleGraph V) (y : V → ℝ) : V → ℝ :=
  fun a => if a ∈ leaves G then y a else 0

end TermDefs

end HeTree

/-! ## The terminal variational principle (He, Section 5) and its consequences — new

He's matrix `C = D_FF` is handled through vectors on all vertices supported on the leaves: an
eigenpair `C ξ = ρ ξ` corresponds to a vector `x` with `D (lw x) = ρ x` (then `x_F = ξ` and `x` is
He's extension (10), `x = D ι_F ξ / ρ`).  Route deviation (noted): He proves (11) from the
inertia of `Q` on the image of `D ι_F`; here, as in the merged `key_identity`, an exact identity
`Σ_F y² - ρ yᵀQy = (ρ/2) zᵀLz + Σ_F z²` with `z = y - s x`, `τ·z = 0`, gives (11) and its
equality case directly. -/

namespace HeTree

open Finset Matrix

section Terminal

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem lw_sub (G : SimpleGraph V) (y z : V → ℝ) : lw G (y - z) = lw G y - lw G z := by
  funext a
  simp only [lw, Pi.sub_apply]
  split_ifs <;> ring

theorem lw_smul (G : SimpleGraph V) (c : ℝ) (y : V → ℝ) : lw G (c • y) = c • lw G y := by
  funext a
  simp only [lw, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem dot_lw_comm (G : SimpleGraph V) (y z : V → ℝ) : y ⬝ᵥ lw G z = z ⬝ᵥ lw G y := by
  simp only [dotProduct, lw]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

theorem lw_term_nonneg (G : SimpleGraph V) (y : V → ℝ) (a : V) : 0 ≤ y a * lw G y a := by
  simp only [lw]
  split_ifs
  · exact mul_self_nonneg _
  · rw [mul_zero]

theorem lnorm_nonneg (G : SimpleGraph V) (y : V → ℝ) : 0 ≤ y ⬝ᵥ lw G y :=
  Finset.sum_nonneg fun a _ => lw_term_nonneg G y a

theorem lw_eq_zero (G : SimpleGraph V) {y : V → ℝ} (h : y ⬝ᵥ lw G y = 0) : lw G y = 0 := by
  have h' : ∑ a, y a * lw G y a = 0 := h
  funext a
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => lw_term_nonneg G y a)).mp h' a
    (Finset.mem_univ a)
  simp only [lw, Pi.zero_apply] at h2 ⊢
  by_cases ha : a ∈ leaves G
  · rw [if_pos ha] at h2 ⊢
    exact mul_self_eq_zero.mp h2
  · rw [if_neg ha]

theorem lnorm_pos (G : SimpleGraph V) {y : V → ℝ} (h : lw G y ≠ 0) : 0 < y ⬝ᵥ lw G y := by
  rcases (lnorm_nonneg G y).eq_or_lt with h0 | h0
  · exact absurd (lw_eq_zero G h0.symm) h
  · exact h0

/-- `Q x = ρ⁻¹ ι_F x_F` for the extension `x` of a terminal eigenvector (He, (10)). -/
theorem gl_lw (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ lw G x = rho • x) : gl G *ᵥ x = rho⁻¹ • lw G x := by
  have h := gl_mulVec_dm G hT hn (lw G x)
  rw [hx, Matrix.mulVec_smul] at h
  calc gl G *ᵥ x = rho⁻¹ • (rho • (gl G *ᵥ x)) := by
        rw [smul_smul, inv_mul_cancel₀ hrho.ne', one_smul]
    _ = rho⁻¹ • lw G x := by rw [h]

/-- A Laplacian form that vanishes forces `L z = 0`. -/
theorem lap_zero_of_form (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℝ}
    (h : z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) = 0) : G.lapMatrix ℝ *ᵥ z = 0 := by
  have h0 := SimpleGraph.lapMatrix_toLinearMap₂' ℝ G z
  rw [Matrix.toLinearMap₂'_apply'] at h0
  rw [h0] at h
  have hnn : ∀ i j : V, 0 ≤ (if G.Adj i j then (z i - z j) ^ 2 else 0) := fun i j => by
    split_ifs
    · exact sq_nonneg _
    · exact le_refl _
  have hS : ∑ i, ∑ j, (if G.Adj i j then (z i - z j) ^ 2 else 0) = 0 := by linarith
  have hadj : ∀ i j, G.Adj i j → z i = z j := by
    intro i j hij
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)).mp hS i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).mp h1 j (Finset.mem_univ j)
    rw [if_pos hij] at h2
    have h3 : z i - z j = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
    linarith
  funext a
  rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.zero_apply]
  have e : ∑ c ∈ G.neighborFinset a, z c = ∑ c ∈ G.neighborFinset a, z a :=
    Finset.sum_congr rfl fun c hc => (hadj a c (by simpa using hc)).symm
  rw [e, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  ring

/-- The exact defect in the terminal reciprocal Rayleigh bound. -/
theorem term_key (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ lw G x = rho • x) (hx0 : lw G x ≠ 0) (y : V → ℝ) :
    ∃ s : ℝ, tau G ⬝ᵥ (y - s • x) = 0 ∧ y ⬝ᵥ lw G y - rho * (y ⬝ᵥ (gl G *ᵥ y))
      = rho / 2 * ((y - s • x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (y - s • x)))
        + (y - s • x) ⬝ᵥ lw G (y - s • x) := by
  have hQx := gl_lw G hT hn hrho hx
  have hB : rho * (y ⬝ᵥ (gl G *ᵥ x)) = y ⬝ᵥ lw G x := by
    rw [hQx, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hrho.ne', one_mul]
  have hC : rho * (x ⬝ᵥ (gl G *ᵥ x)) = x ⬝ᵥ lw G x := by
    rw [hQx, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hrho.ne', one_mul]
  rw [gl_bilin] at hB hC
  have hCpos : 0 < x ⬝ᵥ lw G x := lnorm_pos G hx0
  have hLx := lap_form_nonneg G x
  have ht : tau G ⬝ᵥ x ≠ 0 := by
    intro h0
    rw [h0] at hC
    have : rho * (-(1 / 2 : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x))) ≤ 0 := by
      have := mul_nonneg hrho.le hLx
      nlinarith
    simp only [zero_div, zero_mul, add_zero] at hC
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, tau G ⬝ᵥ y = s * (tau G ⬝ᵥ x) :=
    ⟨(tau G ⬝ᵥ y) / (tau G ⬝ᵥ x), by rw [div_mul_cancel₀ _ ht]⟩
  refine ⟨s, ?_, ?_⟩
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hs]
    ring
  have F1 := gl_bilin G y y
  have H1 : (y - s • x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (y - s • x))
      = y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) - 2 * s * (y ⬝ᵥ (G.lapMatrix ℝ *ᵥ x))
        + s ^ 2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [lap_form_symm G x y]
    ring
  have H2 : (y - s • x) ⬝ᵥ lw G (y - s • x)
      = y ⬝ᵥ lw G y - 2 * s * (y ⬝ᵥ lw G x) + s ^ 2 * (x ⬝ᵥ lw G x) := by
    rw [lw_sub, lw_smul]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dot_lw_comm G x y]
    ring
  rw [F1, H1, H2]
  rw [hs] at hB ⊢
  linear_combination (-2 * s) * hB + s ^ 2 * hC

/-- He, equation (11), inequality: `ρ(C) · yᵀQy ≤ Σ_F y²` for every `y`. -/
theorem term_rayleigh (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ lw G x = rho • x) (hx0 : lw G x ≠ 0) (y : V → ℝ) :
    rho * (y ⬝ᵥ (gl G *ᵥ y)) ≤ y ⬝ᵥ lw G y := by
  obtain ⟨s, -, hs⟩ := term_key G hT hn hrho hx hx0 y
  have h1 := lap_form_nonneg G (y - s • x)
  have h2 := lnorm_nonneg G (y - s • x)
  have h3 : 0 ≤ rho / 2 * ((y - s • x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (y - s • x))) :=
    mul_nonneg (by positivity) h1
  linarith

/-- He, equation (11), equality case: a maximiser is stationary, `Q y = ρ⁻¹ ι_F y_F` (it is the
extension (10) of its leaf values). -/
theorem term_rayleigh_eq (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ lw G x = rho • x) (hx0 : lw G x ≠ 0) (y : V → ℝ)
    (heq : rho * (y ⬝ᵥ (gl G *ᵥ y)) = y ⬝ᵥ lw G y) : gl G *ᵥ y = rho⁻¹ • lw G y := by
  obtain ⟨s, hτ, hs⟩ := term_key G hT hn hrho hx hx0 y
  obtain ⟨z, hz⟩ : ∃ z : V → ℝ, z = y - s • x := ⟨_, rfl⟩
  rw [← hz] at hτ hs
  have h1 := lap_form_nonneg G z
  have h2 := lnorm_nonneg G z
  have h3 : 0 ≤ rho / 2 * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z)) := mul_nonneg (by positivity) h1
  have h4 : rho / 2 * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z)) = 0 := by linarith
  have hL0 : z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) = 0 := by
    rcases mul_eq_zero.mp h4 with h | h
    · linarith
    · exact h
  have hw0 : z ⬝ᵥ lw G z = 0 := by linarith
  have hLz := lap_zero_of_form G hL0
  have hQz : gl G *ᵥ z = 0 := by
    rw [gl_mulVec, hLz, hτ]
    simp
  have hlwz := lw_eq_zero G hw0
  have hlwy : lw G y = s • lw G x := by
    rw [hz, lw_sub, lw_smul] at hlwz
    exact sub_eq_zero.mp hlwz
  have hy : y = z + s • x := by rw [hz, sub_add_cancel]
  have hgy : gl G *ᵥ y = s • (gl G *ᵥ x) := by
    rw [hy, Matrix.mulVec_add, hQz, zero_add, Matrix.mulVec_smul]
  rw [hgy, gl_lw G hT hn hrho hx, hlwy, smul_comm]

/-- The test-vector principle for the terminal radius. -/
theorem term_test_vector (G' : SimpleGraph V) [DecidableRel G'.Adj] (hT' : G'.IsTree)
    (hn : 2 ≤ Fintype.card V) {x' y : V → ℝ} {rho rho' c : ℝ}
    (hrho : 0 < rho) (hrho' : 0 < rho') (hx' : dm G' *ᵥ lw G' x' = rho' • x')
    (hx'0 : lw G' x' ≠ 0) (hc : 0 < c) (hq : rho⁻¹ * c ≤ y ⬝ᵥ (gl G' *ᵥ y))
    (hnorm : y ⬝ᵥ lw G' y ≤ c) :
    rho' ≤ rho ∧ (rho' = rho → y ⬝ᵥ lw G' y = c ∧ gl G' *ᵥ y = rho⁻¹ • lw G' y) := by
  have h := term_rayleigh G' hT' hn hrho' hx' hx'0 y
  have hq' : c ≤ rho * (y ⬝ᵥ (gl G' *ᵥ y)) := by
    have h1 := mul_le_mul_of_nonneg_left hq hrho.le
    rwa [← mul_assoc, mul_inv_cancel₀ hrho.ne', one_mul] at h1
  have hqpos : 0 < y ⬝ᵥ (gl G' *ᵥ y) := by
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_nonneg hrho.le (neg_nonneg.mpr hneg)]
  have hle : rho' ≤ rho := by
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) hqpos]
  refine ⟨hle, fun heq => ?_⟩
  subst heq
  have hyc : y ⬝ᵥ lw G' y = c := le_antisymm hnorm (by linarith)
  exact ⟨hyc, term_rayleigh_eq G' hT' hn hrho' hx' hx'0 y (by linarith)⟩

/-- Two positive terminal eigenvalues coincide (so there is at most one). -/
theorem term_pos_le (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x x₂ : V → ℝ} {rho rho₂ : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ lw G x = rho • x) (hx0 : lw G x ≠ 0) (hrho₂ : 0 < rho₂)
    (hx₂ : dm G *ᵥ lw G x₂ = rho₂ • x₂) (hx₂0 : lw G x₂ ≠ 0) : rho ≤ rho₂ := by
  have h := term_rayleigh G hT hn hrho hx hx0 x₂
  rw [gl_lw G hT hn hrho₂ hx₂, dotProduct_smul, smul_eq_mul] at h
  have hpos : 0 < x₂ ⬝ᵥ lw G x₂ := lnorm_pos G hx₂0
  by_contra hlt
  push_neg at hlt
  have h1 : rho₂ * (rho₂⁻¹ * (x₂ ⬝ᵥ lw G x₂)) = x₂ ⬝ᵥ lw G x₂ := by
    rw [← mul_assoc, mul_inv_cancel₀ hrho₂.ne', one_mul]
  have h2 : 0 < rho₂⁻¹ * (x₂ ⬝ᵥ lw G x₂) := mul_pos (inv_pos.mpr hrho₂) hpos
  nlinarith [mul_pos (sub_pos.mpr hlt) h2]

/-- Row `i` of `C ξ`, for `ξ` the restriction of a vector `w` to the leaves. -/
theorem tdm_restrict (G : SimpleGraph V) (w : V → ℝ) (i : leaves G) :
    (tdm G *ᵥ fun j : leaves G => w j.1) i = (dm G *ᵥ lw G w) i.1 := by
  have e1 : (tdm G *ᵥ fun j : leaves G => w j.1) i
      = ∑ j : leaves G, (G.dist i.1 j.1 : ℝ) * w j.1 := rfl
  have e2 : (dm G *ᵥ lw G w) i.1 = ∑ a, (G.dist i.1 a : ℝ) * lw G w a := rfl
  have e3 : ∑ j : leaves G, (G.dist i.1 j.1 : ℝ) * w j.1
      = ∑ a ∈ leaves G, (G.dist i.1 a : ℝ) * w a :=
    Finset.sum_coe_sort (leaves G) (fun a => (G.dist i.1 a : ℝ) * w a)
  rw [e1, e2, e3]
  simp only [lw, mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The zero extension of a leaf vector. -/
noncomputable def lext (G : SimpleGraph V) (ξ : leaves G → ℝ) : V → ℝ :=
  fun a => if h : a ∈ leaves G then ξ ⟨a, h⟩ else 0

theorem lext_restrict (G : SimpleGraph V) (ξ : leaves G → ℝ) :
    (fun j : leaves G => lext G ξ j.1) = ξ := by
  funext j
  simp [lext]

theorem lw_lext (G : SimpleGraph V) (ξ : leaves G → ℝ) : lw G (lext G ξ) = lext G ξ := by
  funext a
  by_cases ha : a ∈ leaves G <;> simp [lw, lext, ha]

/-- From a positive eigenpair of `C` to its extension (He, (10)). -/
theorem pair_of_eig (G : SimpleGraph V) {μ : ℝ} (hμ : 0 < μ) (ξ : leaves G → ℝ)
    (hξ : tdm G *ᵥ ξ = μ • ξ) :
    lw G (μ⁻¹ • (dm G *ᵥ lext G ξ)) = lext G ξ ∧
      dm G *ᵥ lw G (μ⁻¹ • (dm G *ᵥ lext G ξ)) = μ • (μ⁻¹ • (dm G *ᵥ lext G ξ)) := by
  have h1 : lw G (μ⁻¹ • (dm G *ᵥ lext G ξ)) = lext G ξ := by
    funext a
    by_cases ha : a ∈ leaves G
    · have h2 : (μ • ξ) ⟨a, ha⟩ = (dm G *ᵥ lext G ξ) a := by
        have h3 := tdm_restrict G (lext G ξ) ⟨a, ha⟩
        rwa [lext_restrict, hξ, lw_lext] at h3
      have e1 : lw G (μ⁻¹ • (dm G *ᵥ lext G ξ)) a = μ⁻¹ * (dm G *ᵥ lext G ξ) a := by
        simp only [lw, if_pos ha, Pi.smul_apply, smul_eq_mul]
      have e2 : lext G ξ a = ξ ⟨a, ha⟩ := by simp only [lext, dif_pos ha]
      rw [e1, e2, ← h2, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
    · have e1 : lw G (μ⁻¹ • (dm G *ᵥ lext G ξ)) a = 0 := by simp only [lw, if_neg ha]
      have e2 : lext G ξ a = 0 := by simp only [lext, dif_neg ha]
      rw [e1, e2]
  refine ⟨h1, ?_⟩
  rw [h1, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]

theorem lext_ne_zero (G : SimpleGraph V) {ξ : leaves G → ℝ} (h : ξ ≠ 0) : lext G ξ ≠ 0 := by
  intro h0
  apply h
  funext j
  have h1 := congrFun h0 j.1
  simp only [lext, dif_pos j.2, Pi.zero_apply] at h1
  exact h1

/-- From an extension to an eigenpair of `C`. -/
theorem eig_of_pair (G : SimpleGraph V) {x : V → ℝ} {rho : ℝ}
    (hx : dm G *ᵥ lw G x = rho • x) (hx0 : lw G x ≠ 0) : IsEigenvalue (tdm G) rho := by
  refine ⟨fun i => x i.1, ?_, ?_⟩
  · intro h
    apply hx0
    funext a
    simp only [lw, Pi.zero_apply]
    by_cases ha : a ∈ leaves G
    · rw [if_pos ha]
      exact congrFun h ⟨a, ha⟩
    · rw [if_neg ha]
  · funext i
    rw [tdm_restrict G x i, hx]
    rfl

/-- A positive terminal eigenvalue with an extension is the terminal spectral radius. -/
theorem isTerm_of_pair (G : SimpleGraph V) (hT : G.IsTree) (hn : 2 ≤ Fintype.card V)
    {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho) (hx : dm G *ᵥ lw G x = rho • x)
    (hx0 : lw G x ≠ 0) : IsTermSpectralRadius G rho := by
  classical
  refine ⟨eig_of_pair G hx hx0, ?_⟩
  rintro μ ⟨ξ, hξ0, hξ⟩
  by_cases hμ : 0 < μ
  · obtain ⟨h1, h2⟩ := pair_of_eig G hμ ξ hξ
    have h0 : lw G (μ⁻¹ • (dm G *ᵥ lext G ξ)) ≠ 0 := by
      rw [h1]
      exact lext_ne_zero G hξ0
    exact term_pos_le G hT hn hμ h2 h0 hrho hx hx0
  · linarith [not_lt.mp hμ]

/-- Every vertex of a tree on at least two vertices has a neighbour. -/
theorem deg_pos (G : SimpleGraph V) (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) (a : V) :
    1 ≤ (G.neighborSet a).ncard := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨c, hc, _⟩ := closer_exists hT hb.symm
  have hfin : (G.neighborSet a).Finite := Set.toFinite _
  exact (Set.ncard_pos hfin).mpr ⟨c, hc⟩

theorem leaf_iff (G : SimpleGraph V) (a : V) : a ∈ leaves G ↔ (G.neighborSet a).ncard = 1 := by
  simp [leaves]

/-- A tree on at least two vertices has at least two leaves. -/
theorem two_le_leaves (G : SimpleGraph V) (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    2 ≤ (leaves G).card := by
  classical
  have hsum := sum_degree (G := G) hT
  have hle : ∀ a, (2 : ℝ) - (if a ∈ leaves G then 1 else 0) ≤ (G.degree a : ℝ) := by
    intro a
    have h1 := deg_pos G hT hn a
    rw [degree_eq_ncard]
    by_cases ha : a ∈ leaves G
    · rw [if_pos ha, (leaf_iff G a).mp ha]
      norm_num
    · rw [if_neg ha]
      have h2 : (G.neighborSet a).ncard ≠ 1 := fun h => ha ((leaf_iff G a).mpr h)
      have h3 : 2 ≤ (G.neighborSet a).ncard := by omega
      have h4 : (2 : ℝ) ≤ ((G.neighborSet a).ncard : ℝ) := by exact_mod_cast h3
      linarith
  have h2 : ∑ a, ((2 : ℝ) - (if a ∈ leaves G then 1 else 0)) ≤ ∑ a, (G.degree a : ℝ) :=
    Finset.sum_le_sum fun a _ => hle a
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, hsum] at h2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  have h3 : (2 : ℝ) ≤ ((leaves G).card : ℝ) := by linarith
  exact_mod_cast h3

/-- **Perron pair of `C`** (via the merged `perron_exists`): a tree on at least two vertices has a
positive terminal eigenvalue whose extension (10) is positive at every vertex. -/
theorem term_perron (G : SimpleGraph V) (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    ∃ (rho : ℝ) (x : V → ℝ), 0 < rho ∧ (∀ a, 0 < x a) ∧ lw G x ≠ 0 ∧
      dm G *ᵥ lw G x = rho • x := by
  have h2 := two_le_leaves G hT hn
  obtain ⟨i, j, hij⟩ : ∃ i j : leaves G, i ≠ j := by
    have h : 1 < Fintype.card (leaves G) := by rw [Fintype.card_coe]; omega
    exact Fintype.exists_pair_of_one_lt_card h
  have hs : ∀ a b : leaves G, tdm G a b = tdm G b a := fun a b => by
    show (G.dist a.1 b.1 : ℝ) = (G.dist b.1 a.1 : ℝ)
    rw [SimpleGraph.dist_comm]
  have hnn : ∀ a b : leaves G, 0 ≤ tdm G a b := fun a b => by
    show (0 : ℝ) ≤ (G.dist a.1 b.1 : ℝ)
    exact Nat.cast_nonneg _
  have hp : ∀ a b : leaves G, a ≠ b → 0 < tdm G a b := fun a b hab => by
    show (0 : ℝ) < (G.dist a.1 b.1 : ℝ)
    exact_mod_cast hT.connected.pos_dist_of_ne (fun h => hab (Subtype.ext h))
  obtain ⟨lam, ξ, hlam, hξ, hev⟩ := perron_exists (tdm G) hs hnn hp ⟨i, j, hij⟩
  obtain ⟨h1, h2'⟩ := pair_of_eig G hlam ξ hev
  have hξ0 : ξ ≠ 0 := fun h => by
    have := hξ i
    rw [h] at this
    exact lt_irrefl _ this
  refine ⟨lam, lam⁻¹ • (dm G *ᵥ lext G ξ), hlam, ?_, ?_, h2'⟩
  · intro a
    have hw0 : ∀ b, 0 ≤ lext G ξ b := fun b => by
      simp only [lext]
      split_ifs with hb
      · exact (hξ _).le
      · exact le_refl _
    obtain ⟨b, hba, hb⟩ : ∃ b : V, b ≠ a ∧ b ∈ leaves G := by
      by_cases hia : i.1 = a
      · refine ⟨j.1, fun h => hij (Subtype.ext (hia.trans h.symm)), j.2⟩
      · exact ⟨i.1, hia, i.2⟩
    have hwb : 0 < lext G ξ b := by
      simp only [lext, dif_pos hb]
      exact hξ _
    have hdist : (0 : ℝ) < (G.dist a b : ℝ) := by exact_mod_cast hT.connected.pos_dist_of_ne hba.symm
    have hsum : (G.dist a b : ℝ) * lext G ξ b ≤ ∑ c, (G.dist a c : ℝ) * lext G ξ c :=
      Finset.single_le_sum (f := fun c => (G.dist a c : ℝ) * lext G ξ c)
        (fun c _ => mul_nonneg (Nat.cast_nonneg _) (hw0 c)) (Finset.mem_univ b)
    have e : (lam⁻¹ • (dm G *ᵥ lext G ξ)) a = lam⁻¹ * ∑ c, (G.dist a c : ℝ) * lext G ξ c := rfl
    rw [e]
    exact mul_pos (inv_pos.mpr hlam) (lt_of_lt_of_le (mul_pos hdist hwb) hsum)
  · rw [h1]
    exact lext_ne_zero G hξ0

theorem exists_isTermSpectralRadius (G : SimpleGraph V) (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) : ∃ r : ℝ, 0 < r ∧ IsTermSpectralRadius G r := by
  obtain ⟨rho, x, hrho, _, hx0, hx⟩ := term_perron G hT hn
  exact ⟨rho, hrho, isTerm_of_pair G hT hn hrho hx hx0⟩

theorem dm_mulVec_apply (G : SimpleGraph V) (v : V → ℝ) (a : V) :
    (dm G *ᵥ v) a = ∑ b, (G.dist a b : ℝ) * v b := rfl

/-- **He, equation (12)**: with at least three leaves, every leaf carries less than half of the
total leaf weight of the positive Perron vector.  (With `w = ι_F ξ` and `w'` the same vector with
the `a`-entry removed, `w'ᵀ D w' = ρ (Σ w'² - w_a²)`, and `w'ᵀ D w' > 0` uses two further
leaves.) -/
theorem leaf_half (G : SimpleGraph V) (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) {x : V → ℝ}
    {rho : ℝ} (hrho : 0 < rho) (hpos : ∀ a, 0 < x a) (hx : dm G *ᵥ lw G x = rho • x)
    (h3 : 3 ≤ (leaves G).card) (a : V) (ha : a ∈ leaves G) : 2 * x a < ∑ b, lw G x b := by
  obtain ⟨w, hw⟩ : ∃ w : V → ℝ, w = lw G x := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : V → ℝ, ∀ b, w' b = if b = a then 0 else w b := ⟨_, fun _ => rfl⟩
  have hwa : w a = x a := by rw [hw]; simp only [lw, if_pos ha]
  have hw0 : ∀ b, 0 ≤ w b := fun b => by
    rw [hw]
    simp only [lw]
    split_ifs
    · exact (hpos b).le
    · exact le_refl _
  have hw'0 : ∀ b, 0 ≤ w' b := fun b => by
    rw [hw' b]
    split_ifs
    · exact le_refl _
    · exact hw0 b
  have hDw : ∀ b, (dm G *ᵥ w) b = rho * x b := fun b => by
    rw [hw, hx]
    rfl
  have hwx : ∀ b, w b * x b = w b * w b := fun b => by
    rw [hw]
    simp only [lw]
    split_ifs <;> ring
  -- `D w = D w' + w_a D e_a`
  have e1 : ∀ c, (dm G *ᵥ w) c = (dm G *ᵥ w') c + (G.dist c a : ℝ) * w a := fun c => by
    have h1 : ∀ b, (G.dist c b : ℝ) * w b
        = (G.dist c b : ℝ) * w' b + (if b = a then (G.dist c b : ℝ) * w a else 0) := fun b => by
      rw [hw' b]
      split_ifs with h
      · rw [h]; ring
      · ring
    rw [dm_mulVec_apply, dm_mulVec_apply, Finset.sum_congr rfl (fun b _ => h1 b),
      Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ a)]
  have e2 : (dm G *ᵥ w') a = rho * x a := by
    have h := e1 a
    rw [SimpleGraph.dist_self, hDw a] at h
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    exact h.symm
  -- `Σ w'_b (D w)_b = ρ Σ w'²`
  have e3 : ∑ b, w' b * (dm G *ᵥ w) b = rho * ∑ b, w' b * w' b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hDw b, hw' b]
    split_ifs
    · ring
    · rw [← hwx b]; ring
  have e4 : ∑ b, w' b * (dm G *ᵥ w) b
      = ∑ b, w' b * (dm G *ᵥ w') b + w a * (dm G *ᵥ w') a := by
    have h1 : ∀ b, w' b * (dm G *ᵥ w) b
        = w' b * (dm G *ᵥ w') b + w a * ((G.dist a b : ℝ) * w' b) := fun b => by
      rw [e1 b, SimpleGraph.dist_comm]
      ring
    rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_add_distrib, ← Finset.mul_sum,
      dm_mulVec_apply]
  have hkey : ∑ b, w' b * (dm G *ᵥ w') b = rho * (∑ b, w' b * w' b - w a * w a) := by
    have h := e4
    rw [e3, e2, ← hwa] at h
    linear_combination -h
  -- two further leaves `i ≠ j` make the left side positive
  obtain ⟨i, hi, hia⟩ : ∃ i ∈ leaves G, i ≠ a := by
    by_contra hcon
    push_neg at hcon
    have h1 : leaves G ⊆ {a} := fun b hb => Finset.mem_singleton.mpr (hcon b hb)
    have h2 := Finset.card_le_card h1
    rw [Finset.card_singleton] at h2
    omega
  obtain ⟨j, hj, hja, hji⟩ : ∃ j ∈ leaves G, j ≠ a ∧ j ≠ i := by
    by_contra hcon
    push_neg at hcon
    have h1 : leaves G ⊆ {a, i} := fun b hb => by
      by_cases hba : b = a
      · rw [hba]; exact Finset.mem_insert_self a {i}
      · rw [hcon b hb hba]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i)
    have h2 := Finset.card_le_card h1
    have h4 : ({a, i} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  have hw'i : 0 < w' i := by
    rw [hw' i, if_neg hia, hw]
    simp only [lw, if_pos hi]
    exact hpos i
  have hw'j : 0 < w' j := by
    rw [hw' j, if_neg hja, hw]
    simp only [lw, if_pos hj]
    exact hpos j
  have hpos' : 0 < ∑ b, w' b * (dm G *ᵥ w') b := by
    have hrow : ∀ b, 0 ≤ w' b * (dm G *ᵥ w') b := fun b => by
      rw [dm_mulVec_apply]
      exact mul_nonneg (hw'0 b) (Finset.sum_nonneg fun c _ =>
        mul_nonneg (Nat.cast_nonneg _) (hw'0 c))
    have hDi : (G.dist i j : ℝ) * w' j ≤ (dm G *ᵥ w') i := by
      rw [dm_mulVec_apply]
      exact Finset.single_le_sum (f := fun c => (G.dist i c : ℝ) * w' c)
        (fun c _ => mul_nonneg (Nat.cast_nonneg _) (hw'0 c)) (Finset.mem_univ j)
    have hdij : (0 : ℝ) < (G.dist i j : ℝ) := by
      exact_mod_cast hT.connected.pos_dist_of_ne (Ne.symm hji)
    have h1 : 0 < w' i * (dm G *ᵥ w') i :=
      mul_pos hw'i (lt_of_lt_of_le (mul_pos hdij hw'j) hDi)
    have h2 : w' i * (dm G *ᵥ w') i ≤ ∑ b, w' b * (dm G *ᵥ w') b :=
      Finset.single_le_sum (f := fun b => w' b * (dm G *ᵥ w') b) (fun b _ => hrow b)
        (Finset.mem_univ i)
    exact lt_of_lt_of_le h1 h2
  have hsq : w a * w a < ∑ b, w' b * w' b := by
    rw [hkey] at hpos'
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg hrho.le (sub_nonneg.mpr hc)]
  -- `(Σ w')² ≥ Σ w'²`, so `Σ w' > w_a`
  have hS : ∑ b, w' b * w' b ≤ (∑ b, w' b) * (∑ b, w' b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := w') (fun c _ => hw'0 c) (Finset.mem_univ b)) (hw'0 b)
  have hSpos : 0 ≤ ∑ b, w' b := Finset.sum_nonneg fun b _ => hw'0 b
  have hlt : w a < ∑ b, w' b := by
    by_contra hcon
    push_neg at hcon
    have h1 := mul_le_mul hcon hcon hSpos (hw0 a)
    linarith
  have hsumw : ∑ b, w b = ∑ b, w' b + w a := by
    have h1 : ∀ b, w b = w' b + (if b = a then w a else 0) := fun b => by
      rw [hw' b]
      split_ifs with h
      · rw [h]; ring
      · ring
    rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ a)]
  rw [← hw, hsumw, ← hwa]
  linarith

/-- The terminal radius is an isomorphism invariant. -/
theorem iso_isTermSpectralRadius {G H : SimpleGraph V} (hG : G.IsTree) (hH : H.IsTree)
    (hn : 2 ≤ Fintype.card V) (φ : G ≃g H) {r : ℝ} (hr : IsTermSpectralRadius G r) :
    IsTermSpectralRadius H r := by
  obtain ⟨rho, x, hrho, _, hx0, hx⟩ := term_perron G hG hn
  have hreq : r = rho := hr.unique (isTerm_of_pair G hG hn hrho hx hx0)
  rw [hreq]
  have hleaf : ∀ a, φ a ∈ leaves H ↔ a ∈ leaves G := by
    intro a
    rw [leaf_iff, leaf_iff, Referee.iso_ncard_neighborSet φ a]
  obtain ⟨x', hx'⟩ : ∃ x' : V → ℝ, ∀ b, x' b = x (φ.symm b) := ⟨_, fun _ => rfl⟩
  have hlw : ∀ b, lw H x' b = lw G x (φ.symm b) := by
    intro b
    have h := hleaf (φ.symm b)
    rw [φ.apply_symm_apply] at h
    simp only [lw, hx' b]
    by_cases hb : b ∈ leaves H
    · rw [if_pos hb, if_pos (h.mp hb)]
    · rw [if_neg hb, if_neg (fun h' => hb (h.mpr h'))]
  refine isTerm_of_pair H hH hn hrho (x := x') ?_ ?_
  · funext b
    have hd : ∀ c, (H.dist b (φ c) : ℝ) = (G.dist (φ.symm b) c : ℝ) := fun c => by
      have e := iso_dist hG.connected hH.connected φ (φ.symm b) c
      rw [φ.apply_symm_apply] at e
      rw [e]
    calc (dm H *ᵥ lw H x') b = ∑ c, (H.dist b c : ℝ) * lw H x' c := rfl
      _ = ∑ c, (H.dist b (φ c) : ℝ) * lw H x' (φ c) :=
          (Equiv.sum_comp φ.toEquiv (fun c => (H.dist b c : ℝ) * lw H x' c)).symm
      _ = ∑ c, (G.dist (φ.symm b) c : ℝ) * lw G x c :=
          Finset.sum_congr rfl fun c _ => by rw [hd c, hlw, φ.symm_apply_apply]
      _ = (dm G *ᵥ lw G x) (φ.symm b) := rfl
      _ = rho * x (φ.symm b) := by rw [hx]; rfl
      _ = (rho • x') b := by rw [Pi.smul_apply, smul_eq_mul, hx' b]
  · intro h
    apply hx0
    funext a
    have h1 := congrFun h (φ a)
    rw [hlw, φ.symm_apply_apply] at h1
    exact h1

/-- **The two-leaf class** (He: "With two leaves, a tree is a path"): every tree with exactly two
leaves has terminal radius `n - 1`.  Route deviation (noted): instead of identifying the tree as a
path, `τ` equals the leaf indicator and `D τ = (n - 1) 1` makes the all-ones vector an extension. -/
theorem two_leaves_term (G : SimpleGraph V) (hT : G.IsTree) (hn : 2 ≤ Fintype.card V)
    (h2 : (leaves G).card = 2) : IsTermSpectralRadius G ((Fintype.card V : ℝ) - 1) := by
  classical
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  -- `τ_a - [a ∈ F] ≤ 0` everywhere and the total is `0`
  have hle : ∀ a, tau G a - lw G (fun _ => (1 : ℝ)) a ≤ 0 := by
    intro a
    have h1 := deg_pos G hT hn a
    simp only [tau, lw]
    rw [degree_eq_ncard]
    by_cases ha : a ∈ leaves G
    · rw [if_pos ha, (leaf_iff G a).mp ha]; norm_num
    · rw [if_neg ha]
      have h2' : (G.neighborSet a).ncard ≠ 1 := fun h => ha ((leaf_iff G a).mpr h)
      have h3 : 2 ≤ (G.neighborSet a).ncard := by omega
      have h4 : (2 : ℝ) ≤ ((G.neighborSet a).ncard : ℝ) := by exact_mod_cast h3
      linarith
  have htot : ∑ a, (tau G a - lw G (fun _ => (1 : ℝ)) a) = 0 := by
    have h0 : ∑ a, tau G a = ∑ a, ((2 : ℝ) - (G.degree a : ℝ)) := rfl
    have hl : ∑ a, lw G (fun _ => (1 : ℝ)) a = 2 := by
      simp only [lw]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, h2, nsmul_eq_mul]
      norm_num
    rw [Finset.sum_sub_distrib, h0, Finset.sum_sub_distrib, sum_degree hT, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hl]
    ring
  have htau : ∀ a, tau G a = lw G (fun _ => (1 : ℝ)) a := by
    intro a
    have h := (Finset.sum_eq_zero_iff_of_nonpos (fun a _ => hle a)).mp htot a (Finset.mem_univ a)
    linarith
  have hx : dm G *ᵥ lw G (fun _ => (1 : ℝ)) = ((Fintype.card V : ℝ) - 1) • (fun _ => (1 : ℝ)) := by
    funext r
    have h := dm_tau hT r
    show ∑ a, (G.dist r a : ℝ) * lw G (fun _ => (1 : ℝ)) a = ((Fintype.card V : ℝ) - 1) * 1
    rw [mul_one, ← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← htau a, SimpleGraph.dist_comm]
  have hx0 : lw G (fun _ => (1 : ℝ)) ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ : (leaves G).Nonempty := by
      rw [← Finset.card_pos]; omega
    have := congrFun h0 a
    simp only [lw, if_pos ha, Pi.zero_apply] at this
    exact one_ne_zero this
  exact isTerm_of_pair G hT hn hN hx hx0

end Terminal

end HeTree
