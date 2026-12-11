import Mathlib

/-! # Definitions, the Graham–Lovász inverse, the reciprocal Rayleigh bound, tree surgery, rooting and a positive eigenpair (He, Sections 2.1 and 2.2) -/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace HeTree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Tree distance prelude -/

theorem adj_dist {G : SimpleGraph V} (hT : G.IsTree) {v w : V} (h : G.Adj v w) (u : V) :
    G.dist v u = G.dist w u + 1 ∨ G.dist w u = G.dist v u + 1 := by
  have h0 := hT.dist_eq_dist_add_one_of_adj u h
  have e1 : G.dist u v = G.dist v u := SimpleGraph.dist_comm
  have e2 : G.dist u w = G.dist w u := SimpleGraph.dist_comm
  omega

theorem closer_exists {G : SimpleGraph V} (hT : G.IsTree) {a b : V} (hab : a ≠ b) :
    ∃ c, G.Adj a c ∧ G.dist c b + 1 = G.dist a b := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist a b
  cases p with
  | nil => exact absurd rfl hab
  | cons h q =>
    refine ⟨_, h, ?_⟩
    have h1 := SimpleGraph.dist_le q
    rw [SimpleGraph.Walk.length_cons] at hp
    have h2 := adj_dist hT h b
    omega

theorem closer_unique {G : SimpleGraph V} (hT : G.IsTree) {a b c c' : V}
    (hc : G.Adj a c) (hc' : G.Adj a c') (h1 : G.dist c b + 1 = G.dist a b)
    (h2 : G.dist c' b + 1 = G.dist a b) : c = c' := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist c b
  obtain ⟨q', hq'⟩ := hT.connected.exists_walk_length_eq_dist c' b
  have hp1 : (SimpleGraph.Walk.cons hc q).IsPath :=
    SimpleGraph.Walk.isPath_of_length_eq_dist _ (by rw [SimpleGraph.Walk.length_cons, hq, h1])
  have hp2 : (SimpleGraph.Walk.cons hc' q').IsPath :=
    SimpleGraph.Walk.isPath_of_length_eq_dist _ (by rw [SimpleGraph.Walk.length_cons, hq', h2])
  have h := (hT.isAcyclic.subsingleton_path a b).elim ⟨_, hp1⟩ ⟨_, hp2⟩
  have h' : SimpleGraph.Walk.cons hc q = SimpleGraph.Walk.cons hc' q' := congrArg Subtype.val h
  have e1 : (SimpleGraph.Walk.cons hc q).getVert 1 = c := by
    rw [SimpleGraph.Walk.getVert_cons _ _ one_ne_zero]; exact SimpleGraph.Walk.getVert_zero _
  have e2 : (SimpleGraph.Walk.cons hc' q').getVert 1 = c' := by
    rw [SimpleGraph.Walk.getVert_cons _ _ one_ne_zero]; exact SimpleGraph.Walk.getVert_zero _
  calc c = (SimpleGraph.Walk.cons hc q).getVert 1 := e1.symm
    _ = (SimpleGraph.Walk.cons hc' q').getVert 1 := by rw [h']
    _ = c' := e2

/-! ### Definitions -/

/-- The distance matrix `D(G)`. -/
noncomputable def dm (G : SimpleGraph V) : Matrix V V ℝ := Matrix.of fun a b => (G.dist a b : ℝ)

/-- The degree deficit `τ_a = 2 - deg a`. -/
noncomputable def tau (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) : ℝ := 2 - (G.degree a : ℝ)

/-- The Graham–Lovász matrix `Q = -L/2 + τ τᵀ / (2 (n - 1))`. -/
noncomputable def gl (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun a b => -(1 / 2 : ℝ) * G.lapMatrix ℝ a b
    + tau G a * tau G b / (2 * ((Fintype.card V : ℝ) - 1))

/-- `μ` is an eigenvalue of the real matrix `A`. -/
def IsEigenvalue (A : Matrix V V ℝ) (μ : ℝ) : Prop := ∃ v : V → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v

/-- `r` is the distance spectral radius of `G`: the largest eigenvalue of its distance matrix. -/
def IsDistSpectralRadius (G : SimpleGraph V) (r : ℝ) : Prop :=
  IsGreatest {μ : ℝ | IsEigenvalue (dm G) μ} r

/-! ### The identities `L D = τ 1ᵀ - 2 I` and `D τ = (n - 1) 1` -/

theorem sum_nbr_dist {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {a b : V}
    (hab : a ≠ b) :
    ∑ c ∈ G.neighborFinset a, (G.dist c b : ℝ)
      = (G.degree a : ℝ) * ((G.dist a b : ℝ) + 1) - 2 := by
  obtain ⟨c₀, hc₀, hd₀⟩ := closer_exists hT hab
  have key : ∀ c ∈ G.neighborFinset a,
      (G.dist c b : ℝ) = ((G.dist a b : ℝ) + 1) - (if c = c₀ then (2 : ℝ) else 0) := by
    intro c hc
    have hc' : G.Adj a c := by simpa using hc
    by_cases hcc : c = c₀
    · rw [if_pos hcc, hcc]
      have : (G.dist c₀ b : ℝ) + 1 = (G.dist a b : ℝ) := by exact_mod_cast hd₀
      linarith
    · rw [if_neg hcc]
      rcases adj_dist hT hc' b with h | h
      · exact absurd (closer_unique hT hc' hc₀ h.symm hd₀) hcc
      · have : (G.dist c b : ℝ) = (G.dist a b : ℝ) + 1 := by exact_mod_cast h
        linarith
  have hmem : c₀ ∈ G.neighborFinset a := by simpa using hc₀
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq',
    if_pos hmem, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]

theorem ld_diag {G : SimpleGraph V} [DecidableRel G.Adj] (a : V) :
    (G.degree a : ℝ) * (G.dist a a : ℝ) - ∑ c ∈ G.neighborFinset a, (G.dist c a : ℝ)
      = tau G a - 2 := by
  have h1 : ∀ c ∈ G.neighborFinset a, (G.dist c a : ℝ) = 1 := by
    intro c hc
    have hc' : G.Adj a c := by simpa using hc
    have : G.dist c a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hc'.symm
    rw [this]; norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.dist_self, nsmul_eq_mul, tau]
  push_cast
  ring

theorem ld_entry {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (a b : V) :
    (G.degree a : ℝ) * (G.dist a b : ℝ) - ∑ c ∈ G.neighborFinset a, (G.dist c b : ℝ)
      = tau G a - (if a = b then (2 : ℝ) else 0) := by
  by_cases hab : a = b
  · rw [if_pos hab, ← hab]
    exact ld_diag a
  · rw [if_neg hab, sum_nbr_dist hT hab, tau]
    ring

/-- `L (D w) = (Σ w) τ - 2 w`, i.e. `L D = τ 1ᵀ - 2 I`. -/
theorem lap_dm_mulVec {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (w : V → ℝ) :
    G.lapMatrix ℝ *ᵥ (dm G *ᵥ w) = (∑ b, w b) • tau G - (2 : ℝ) • w := by
  funext a
  rw [SimpleGraph.lapMatrix_mulVec_apply]
  have hD : ∀ c, (dm G *ᵥ w) c = ∑ b, (G.dist c b : ℝ) * w b := fun c => rfl
  simp only [hD, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
  have h2 : ∀ b ∈ (Finset.univ : Finset V),
      (G.degree a : ℝ) * ((G.dist a b : ℝ) * w b)
        - ∑ c ∈ G.neighborFinset a, (G.dist c b : ℝ) * w b
      = tau G a * w b - (if a = b then 2 * w b else 0) := by
    intro b _
    have h3 := ld_entry hT a b
    rw [← Finset.sum_mul]
    have e : (G.degree a : ℝ) * ((G.dist a b : ℝ) * w b)
          - (∑ c ∈ G.neighborFinset a, (G.dist c b : ℝ)) * w b
        = ((G.degree a : ℝ) * (G.dist a b : ℝ)
          - ∑ c ∈ G.neighborFinset a, (G.dist c b : ℝ)) * w b := by ring
    rw [e, h3]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos hab]; ring
    · rw [if_neg hab, if_neg hab]; ring
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ a), ← Finset.mul_sum]
  ring

theorem sum_degree {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    ∑ a, (G.degree a : ℝ) = 2 * ((Fintype.card V : ℝ) - 1) := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := hT.card_edgeFinset
  have h3 : (∑ a, G.degree a) + 2 = 2 * Fintype.card V := by omega
  have h4 : ((∑ a, G.degree a : ℕ) : ℝ) + 2 = 2 * (Fintype.card V : ℝ) := by exact_mod_cast h3
  rw [Nat.cast_sum] at h4
  linarith

/-- Row `r` of `D τ = (n - 1) 1`. -/
theorem dm_tau {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (r : V) :
    ∑ a, (G.dist a r : ℝ) * tau G a = (Fintype.card V : ℝ) - 1 := by
  obtain ⟨f, hf⟩ : ∃ f : V → ℝ, ∀ a, f a = (G.dist a r : ℝ) := ⟨_, fun _ => rfl⟩
  have h1 : f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = (Fintype.card V : ℝ) - 1 := by
    have h0 := SimpleGraph.lapMatrix_toLinearMap₂' ℝ G f
    rw [Matrix.toLinearMap₂'_apply'] at h0
    rw [h0]
    have h : ∀ i j : V, (if G.Adj i j then (f i - f j) ^ 2 else 0)
        = (if G.Adj i j then (1 : ℝ) else 0) := by
      intro i j
      by_cases hij : G.Adj i j
      · rw [if_pos hij, if_pos hij]
        rcases adj_dist hT hij r with h | h
        · have e : f i = f j + 1 := by rw [hf i, hf j]; exact_mod_cast h
          rw [e]; ring
        · have e : f j = f i + 1 := by rw [hf i, hf j]; exact_mod_cast h
          rw [e]; ring
      · rw [if_neg hij, if_neg hij]
    simp only [h]
    have hdeg : ∀ i : V, (∑ j : V, if G.Adj i j then (1 : ℝ) else 0) = (G.degree i : ℝ) :=
      fun i => (G.degree_eq_sum_if_adj i).symm
    simp only [hdeg]
    rw [sum_degree hT]; ring
  have h2 : f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = ∑ a, (G.dist a r : ℝ) * tau G a := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [SimpleGraph.lapMatrix_mulVec_apply]
    have h3 := ld_entry hT a r
    simp only [hf]
    rw [h3]
    by_cases har : a = r
    · rw [if_pos har, har, SimpleGraph.dist_self]; simp
    · rw [if_neg har]; ring
  rw [← h2, h1]

/-- `τᵀ D w = (n - 1) Σ w`, i.e. `D τ = (n - 1) 1`. -/
theorem tau_dot_dm {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (w : V → ℝ) :
    tau G ⬝ᵥ (dm G *ᵥ w) = ((Fintype.card V : ℝ) - 1) * ∑ b, w b := by
  have hD : ∀ c, (dm G *ᵥ w) c = ∑ b, (G.dist c b : ℝ) * w b := fun c => rfl
  simp only [dotProduct, hD]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← dm_tau hT b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ### The Graham–Lovász inverse -/

theorem gl_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → ℝ) :
    gl G *ᵥ y = (-(1 / 2 : ℝ)) • (G.lapMatrix ℝ *ᵥ y)
      + ((tau G ⬝ᵥ y) / (2 * ((Fintype.card V : ℝ) - 1))) • tau G := by
  funext a
  have h1 : (gl G *ᵥ y) a = ∑ b, (-(1 / 2 : ℝ) * G.lapMatrix ℝ a b
      + tau G a * tau G b / (2 * ((Fintype.card V : ℝ) - 1))) * y b := rfl
  have h2 : (G.lapMatrix ℝ *ᵥ y) a = ∑ b, G.lapMatrix ℝ a b * y b := rfl
  have h3 : tau G ⬝ᵥ y = ∑ b, tau G b * y b := rfl
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h1, h2, h3,
    Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `Q (D w) = w`. -/
theorem gl_mulVec_dm (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) (w : V → ℝ) : gl G *ᵥ (dm G *ᵥ w) = w := by
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  rw [gl_mulVec, lap_dm_mulVec hT, tau_dot_dm hT]
  funext a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e : ((Fintype.card V : ℝ) - 1) * (∑ b, w b) / (2 * ((Fintype.card V : ℝ) - 1))
      = (∑ b, w b) / 2 := by
    rw [mul_comm (2 : ℝ), mul_div_mul_left _ _ hN.ne']
  rw [e]
  ring

/-- **Graham–Lovász**: `Q D = 1` for the distance matrix of a tree on at least two vertices
(He, equation (2)). -/
theorem graham_lovasz (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) : gl G * dm G = 1 := by
  ext a b
  have h := congrFun (gl_mulVec_dm G hT hn (Pi.single b 1)) a
  rw [Matrix.mulVec_mulVec] at h
  simpa [Matrix.one_apply, Pi.single_apply] using h

theorem graham_lovasz' (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) : dm G * gl G = 1 :=
  mul_eq_one_comm.mp (graham_lovasz G hT hn)

theorem graham_lovasz_inv (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) : (dm G)⁻¹ = gl G :=
  Matrix.inv_eq_left_inv (graham_lovasz G hT hn)

/-! ### The reciprocal Rayleigh bound (He, equation (3)) -/

theorem dot_self_nonneg' (y : V → ℝ) : 0 ≤ y ⬝ᵥ y :=
  Finset.sum_nonneg fun a _ => mul_self_nonneg (y a)

theorem dot_self_eq_zero' {y : V → ℝ} (h : y ⬝ᵥ y = 0) : y = 0 := by
  have h' : ∑ a, y a * y a = 0 := h
  funext a
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg (y a))).mp h' a
    (Finset.mem_univ a)
  exact mul_self_eq_zero.mp h2

theorem dot_self_pos' {y : V → ℝ} (h : y ≠ 0) : 0 < y ⬝ᵥ y :=
  lt_of_le_of_ne (dot_self_nonneg' y) fun h0 => h (dot_self_eq_zero' h0.symm)

theorem lap_form_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → ℝ) :
    0 ≤ y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
  have h0 := SimpleGraph.lapMatrix_toLinearMap₂' ℝ G y
  rw [Matrix.toLinearMap₂'_apply'] at h0
  rw [h0]
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) (by norm_num)
  by_cases hij : G.Adj i j
  · rw [if_pos hij]; exact sq_nonneg _
  · rw [if_neg hij]

theorem lap_form_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = y ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose,
    (SimpleGraph.isSymm_lapMatrix (R := ℝ) (G := G)).eq, dotProduct_comm]

theorem gl_bilin (G : SimpleGraph V) [DecidableRel G.Adj] (z y : V → ℝ) :
    z ⬝ᵥ (gl G *ᵥ y) = -(1 / 2 : ℝ) * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ y))
      + (tau G ⬝ᵥ y) / (2 * ((Fintype.card V : ℝ) - 1)) * (tau G ⬝ᵥ z) := by
  rw [gl_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm z (tau G)]

/-- An eigenvector of `D` for a positive eigenvalue `ρ` is an eigenvector of `Q` for `1/ρ`. -/
theorem gl_eig (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ x = rho • x) : gl G *ᵥ x = rho⁻¹ • x := by
  have h := gl_mulVec_dm G hT hn x
  rw [hx, Matrix.mulVec_smul] at h
  calc gl G *ᵥ x = rho⁻¹ • (rho • (gl G *ᵥ x)) := by
        rw [smul_smul, inv_mul_cancel₀ hrho.ne', one_smul]
    _ = rho⁻¹ • x := by rw [h]

/-- The exact defect in the reciprocal Rayleigh bound: with `z = y - s x` the component of `y`
in `τ^⊥` along `x`, `|y|² - ρ yᵀQy = (ρ/2) zᵀLz + |z|²`. -/
theorem key_identity (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ x = rho • x) (hx0 : x ≠ 0) (y : V → ℝ) :
    ∃ s : ℝ, y ⬝ᵥ y - rho * (y ⬝ᵥ (gl G *ᵥ y))
      = rho / 2 * ((y - s • x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (y - s • x)))
        + (y - s • x) ⬝ᵥ (y - s • x) := by
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hQx := gl_eig G hT hn hrho hx
  -- `ρ · yᵀQx = yᵀx` and `ρ · xᵀQx = xᵀx`
  have hB : rho * (y ⬝ᵥ (gl G *ᵥ x)) = y ⬝ᵥ x := by
    rw [hQx, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hrho.ne', one_mul]
  have hC : rho * (x ⬝ᵥ (gl G *ᵥ x)) = x ⬝ᵥ x := by
    rw [hQx, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hrho.ne', one_mul]
  rw [gl_bilin] at hB hC
  have hCpos : 0 < x ⬝ᵥ x := dot_self_pos' hx0
  have hLx := lap_form_nonneg G x
  -- `τ·x ≠ 0`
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
  refine ⟨s, ?_⟩
  have F1 := gl_bilin G y y
  have H1 : (y - s • x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (y - s • x))
      = y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) - 2 * s * (y ⬝ᵥ (G.lapMatrix ℝ *ᵥ x))
        + s ^ 2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [lap_form_symm G x y]
    ring
  have H2 : (y - s • x) ⬝ᵥ (y - s • x) = y ⬝ᵥ y - 2 * s * (y ⬝ᵥ x) + s ^ 2 * (x ⬝ᵥ x) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm x y]
    ring
  rw [F1, H1, H2]
  rw [hs] at hB ⊢
  linear_combination (-2 * s) * hB + s ^ 2 * hC

/-- He, equation (3), inequality: `ρ · yᵀQy ≤ yᵀy` for every `y`, for any eigenpair of `D` with
positive eigenvalue `ρ`. -/
theorem recip_rayleigh (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ x = rho • x) (hx0 : x ≠ 0) (y : V → ℝ) :
    rho * (y ⬝ᵥ (gl G *ᵥ y)) ≤ y ⬝ᵥ y := by
  obtain ⟨s, hs⟩ := key_identity G hT hn hrho hx hx0 y
  have h1 := lap_form_nonneg G (y - s • x)
  have h2 := dot_self_nonneg' (y - s • x)
  have h3 : 0 ≤ rho / 2 * ((y - s • x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (y - s • x))) :=
    mul_nonneg (by positivity) h1
  linarith

/-- He, equation (3), equality case: the bound is attained only on the line through `x`. -/
theorem recip_rayleigh_eq (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ x = rho • x) (hx0 : x ≠ 0) (y : V → ℝ)
    (heq : rho * (y ⬝ᵥ (gl G *ᵥ y)) = y ⬝ᵥ y) : ∃ s : ℝ, y = s • x := by
  obtain ⟨s, hs⟩ := key_identity G hT hn hrho hx hx0 y
  refine ⟨s, ?_⟩
  have h1 := lap_form_nonneg G (y - s • x)
  have h2 := dot_self_nonneg' (y - s • x)
  have h3 : 0 ≤ rho / 2 * ((y - s • x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (y - s • x))) :=
    mul_nonneg (by positivity) h1
  have h4 : (y - s • x) ⬝ᵥ (y - s • x) = 0 := le_antisymm (by linarith) h2
  exact sub_eq_zero.mp (dot_self_eq_zero' h4)

/-- The distance matrix of a tree has at most one positive eigenvalue. -/
theorem pos_eigenvalue_le (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x x₂ : V → ℝ} {rho rho₂ : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ x = rho • x) (hx0 : x ≠ 0) (hrho₂ : 0 < rho₂)
    (hx₂ : dm G *ᵥ x₂ = rho₂ • x₂) (hx₂0 : x₂ ≠ 0) : rho ≤ rho₂ := by
  have h := recip_rayleigh G hT hn hrho hx hx0 x₂
  rw [gl_eig G hT hn hrho₂ hx₂, dotProduct_smul, smul_eq_mul] at h
  have hpos : 0 < x₂ ⬝ᵥ x₂ := dot_self_pos' hx₂0
  by_contra hlt
  push_neg at hlt
  have h1 : rho₂ * (rho₂⁻¹ * (x₂ ⬝ᵥ x₂)) = x₂ ⬝ᵥ x₂ := by
    rw [← mul_assoc, mul_inv_cancel₀ hrho₂.ne', one_mul]
  have h2 : 0 < rho₂⁻¹ * (x₂ ⬝ᵥ x₂) := mul_pos (inv_pos.mpr hrho₂) hpos
  nlinarith [mul_pos (sub_pos.mpr hlt) h2]

/-- A positive eigenvalue of the distance matrix of a tree is its largest eigenvalue. -/
theorem isDistSpectralRadius_of_pos (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ x = rho • x) (hx0 : x ≠ 0) : IsDistSpectralRadius G rho := by
  refine ⟨⟨x, hx0, hx⟩, ?_⟩
  rintro μ ⟨v, hv0, hv⟩
  by_cases hμ : 0 < μ
  · exact pos_eigenvalue_le G hT hn hμ hv hv0 hrho hx hx0
  · linarith [not_lt.mp hμ]

/-- The test-vector principle behind every comparison in He's paper: if `y` has `Q'`-form at
least `c / ρ` and squared norm at most `c`, then the positive eigenvalue `ρ'` of `D(G')` is at
most `ρ`; and if `ρ' = ρ` then `|y|² = c` and `y` is an eigenvector of `Q'` for `1/ρ`. -/
theorem test_vector (G' : SimpleGraph V) [DecidableRel G'.Adj] (hT' : G'.IsTree)
    (hn : 2 ≤ Fintype.card V) {x' y : V → ℝ} {rho rho' c : ℝ}
    (hrho : 0 < rho) (hrho' : 0 < rho') (hx' : dm G' *ᵥ x' = rho' • x') (hx'0 : x' ≠ 0)
    (hc : 0 < c) (hq : rho⁻¹ * c ≤ y ⬝ᵥ (gl G' *ᵥ y)) (hnorm : y ⬝ᵥ y ≤ c) :
    rho' ≤ rho ∧ (rho' = rho → y ⬝ᵥ y = c ∧ gl G' *ᵥ y = rho⁻¹ • y) := by
  have h := recip_rayleigh G' hT' hn hrho' hx' hx'0 y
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
  have hyc : y ⬝ᵥ y = c := le_antisymm hnorm (by linarith)
  refine ⟨hyc, ?_⟩
  obtain ⟨s, hs⟩ := recip_rayleigh_eq G' hT' hn hrho' hx' hx'0 y (by linarith)
  rw [hs, Matrix.mulVec_smul, gl_eig G' hT' hn hrho' hx', smul_comm]


/-! ### Tree surgery: the side of an edge and the branch move -/

/-- the side of `z` across the edge `v z` -/
noncomputable def side (G : SimpleGraph V) (v z : V) : Finset V := univ.filter fun a => G.dist z a < G.dist v a

theorem mem_side {G : SimpleGraph V} {v z a : V} : a ∈ side G v z ↔ G.dist z a < G.dist v a := by
  simp only [side, mem_filter, mem_univ, true_and]

theorem z_mem_side {G : SimpleGraph V} {v z : V} (hvz : G.Adj v z) : z ∈ side G v z := by
  have h1 : G.dist v z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvz
  have h0 : G.dist z z = 0 := SimpleGraph.dist_self
  rw [mem_side]
  omega

theorem v_not_mem_side {G : SimpleGraph V} {v z : V} (hvz : G.Adj v z) : v ∉ side G v z := by
  have h1 : G.dist z v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvz.symm
  have h0 : G.dist v v = 0 := SimpleGraph.dist_self
  rw [mem_side]
  omega

/-- The only edge of a tree leaving the side of `z` across the edge `v z` is `z v` itself. -/
theorem cross_edge {G : SimpleGraph V} (hT : G.IsTree) {v z : V} (hvz : G.Adj v z) {a b : V}
    (hab : G.Adj a b) (ha : a ∈ side G v z) (hb : b ∉ side G v z) : a = z ∧ b = v := by
  rw [mem_side] at ha hb
  have h1 := adj_dist hT hvz a
  have h2 := adj_dist hT hvz b
  have h3 := adj_dist hT hab z
  have h4 := adj_dist hT hab v
  have e1 : G.dist a z = G.dist z a := SimpleGraph.dist_comm
  have e2 : G.dist b z = G.dist z b := SimpleGraph.dist_comm
  have e3 : G.dist a v = G.dist v a := SimpleGraph.dist_comm
  have e4 : G.dist b v = G.dist v b := SimpleGraph.dist_comm
  have haz : a = z := by
    by_contra hne
    obtain ⟨c, hc, hcd⟩ := closer_exists hT hne
    have h5 := adj_dist hT hc v
    have htri : G.dist c v ≤ G.dist c z + G.dist z v := hT.connected.dist_triangle
    have hzv : G.dist z v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvz.symm
    rcases h5 with h5 | h5
    · have hc1 : G.dist c v + 1 = G.dist a v := by omega
      have hb1 : G.dist b v + 1 = G.dist a v := by omega
      have hcb : c = b := closer_unique hT hc hab hc1 hb1
      rw [hcb] at hcd
      omega
    · omega
  refine ⟨haz, ?_⟩
  have hd : G.dist z a = 0 := by rw [haz]; exact SimpleGraph.dist_self
  have hvb : G.dist v b = 0 := by omega
  exact ((hT.connected.dist_eq_zero_iff).mp hvb).symm

/-- the tree with the edge `v z` deleted -/
def cutGraph (G : SimpleGraph V) (v z : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬(a = v ∧ b = z) ∧ ¬(a = z ∧ b = v)
  symm := by
    have key : ∀ a b : V, (G.Adj a b ∧ ¬(a = v ∧ b = z) ∧ ¬(a = z ∧ b = v)) →
        (G.Adj b a ∧ ¬(b = v ∧ a = z) ∧ ¬(b = z ∧ a = v)) := by
      rintro a b ⟨h1, h2, h3⟩
      exact ⟨h1.symm, fun h => h3 ⟨h.2, h.1⟩, fun h => h2 ⟨h.2, h.1⟩⟩
    first
      | exact ⟨key⟩
      | exact fun a b h => key a b h
  loopless := by
    first
      | exact ⟨fun a h => h.1.ne rfl⟩
      | exact fun a h => h.1.ne rfl

theorem cutGraph_adj {G : SimpleGraph V} {v z a b : V} :
    (cutGraph G v z).Adj a b ↔ G.Adj a b ∧ ¬(a = v ∧ b = z) ∧ ¬(a = z ∧ b = v) := Iff.rfl

/-- move the branch at `z` from `v` to `u`: delete edge `v z`, add edge `u z` -/
def moveGraph (G : SimpleGraph V) (v z u : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ((G.Adj a b ∧ ¬(a = v ∧ b = z) ∧ ¬(a = z ∧ b = v)) ∨ (a = u ∧ b = z) ∨ (a = z ∧ b = u))
  symm := by
    have key : ∀ a b : V,
        (a ≠ b ∧ ((G.Adj a b ∧ ¬(a = v ∧ b = z) ∧ ¬(a = z ∧ b = v)) ∨ (a = u ∧ b = z) ∨ (a = z ∧ b = u))) →
        (b ≠ a ∧ ((G.Adj b a ∧ ¬(b = v ∧ a = z) ∧ ¬(b = z ∧ a = v)) ∨ (b = u ∧ a = z) ∨ (b = z ∧ a = u))) := by
      rintro a b ⟨hne, ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨hne.symm, Or.inl ⟨h1.symm, fun h => h3 ⟨h.2, h.1⟩, fun h => h2 ⟨h.2, h.1⟩⟩⟩
      · exact ⟨hne.symm, Or.inr (Or.inr ⟨h2, h1⟩)⟩
      · exact ⟨hne.symm, Or.inr (Or.inl ⟨h2, h1⟩)⟩
    first
      | exact ⟨key⟩
      | exact fun a b h => key a b h
  loopless := by
    first
      | exact ⟨fun a h => h.1 rfl⟩
      | exact fun a h => h.1 rfl

theorem moveGraph_adj {G : SimpleGraph V} {v z u a b : V} :
    (moveGraph G v z u).Adj a b ↔
      a ≠ b ∧ ((G.Adj a b ∧ ¬(a = v ∧ b = z) ∧ ¬(a = z ∧ b = v)) ∨ (a = u ∧ b = z) ∨ (a = z ∧ b = u)) :=
  Iff.rfl

/-- If every edge of `G` joins two vertices reachable in `G'`, walks of `G` give reachability in `G'`. -/
theorem reach_of_walk {G G' : SimpleGraph V} (h : ∀ a b, G.Adj a b → G'.Reachable a b) {a b : V}
    (p : G.Walk a b) : G'.Reachable a b := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- The side of `z` is closed under adjacency once the edge `v z` is deleted. -/
theorem cut_side_closed {G : SimpleGraph V} (hT : G.IsTree) {v z : V} (hvz : G.Adj v z) {a b : V}
    (p : (cutGraph G v z).Walk a b) : a ∈ side G v z → b ∈ side G v z := by
  induction p with
  | nil => exact fun ha => ha
  | cons hadj _ ih =>
    intro ha
    apply ih
    by_contra hc
    have hadj' := cutGraph_adj.mp hadj
    obtain ⟨h1, h2⟩ := cross_edge hT hvz hadj'.1 ha hc
    exact hadj'.2.2 ⟨h1, h2⟩

theorem cut_not_reachable {G : SimpleGraph V} (hT : G.IsTree) {v z u : V} (hvz : G.Adj v z)
    (hu : u ∉ side G v z) : ¬ (cutGraph G v z).Reachable u z := by
  intro h
  exact h.symm.elim fun p => hu (cut_side_closed hT hvz p (z_mem_side hvz))

/-- Every vertex off the side of `z` is still joined to `v` after the move. -/
theorem reach_v {G : SimpleGraph V} (hT : G.IsTree) {v z u : V} (hvz : G.Adj v z) :
    ∀ (n : ℕ) (a : V), a ∉ side G v z → G.dist a v = n → (moveGraph G v z u).Reachable a v := by
  intro n
  induction n with
  | zero =>
    intro a _ hd
    have h : a = v := (hT.connected.dist_eq_zero_iff).mp hd
    subst h
    exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    intro a ha hd
    have hav : a ≠ v := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd
      omega
    obtain ⟨c, hc, hcd⟩ := closer_exists hT hav
    have hcs : c ∉ side G v z := by
      intro hcs
      exact hav (cross_edge hT hvz hc.symm hcs ha).2
    have hz : z ∈ side G v z := z_mem_side hvz
    have hadj : (moveGraph G v z u).Adj a c :=
      moveGraph_adj.mpr ⟨hc.ne, Or.inl ⟨hc, fun h => hav h.1, fun h => ha (by rw [h.1]; exact hz)⟩⟩
    exact hadj.reachable.trans (ih c hcs (by omega))

/-- Moving the branch at `z` from `v` to a vertex `u` outside that branch gives a tree again. -/
theorem moveGraph_isTree {G : SimpleGraph V} (hT : G.IsTree) {v z u : V} (hvz : G.Adj v z)
    (hu : u ∉ side G v z) (huv : u ≠ v) : (moveGraph G v z u).IsTree := by
  have hz := z_mem_side hvz
  have huz : u ≠ z := fun h => hu (by rw [h]; exact hz)
  have hnew : (moveGraph G v z u).Adj u z := moveGraph_adj.mpr ⟨huz, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hvu : (moveGraph G v z u).Reachable v u := (reach_v hT hvz (u := u) _ u hu rfl).symm
  have hvz' : (moveGraph G v z u).Reachable v z := hvu.trans hnew.reachable
  have hadj : ∀ a b, G.Adj a b → (moveGraph G v z u).Reachable a b := by
    intro a b hab
    by_cases h1 : a = v ∧ b = z
    · rw [h1.1, h1.2]; exact hvz'
    · by_cases h2 : a = z ∧ b = v
      · rw [h2.1, h2.2]; exact hvz'.symm
      · exact (moveGraph_adj.mpr ⟨hab.ne, Or.inl ⟨hab, h1, h2⟩⟩).reachable
  have hpre : (moveGraph G v z u).Preconnected := fun a b =>
    (hT.connected.preconnected a b).elim fun p => reach_of_walk hadj p
  have hconn : (moveGraph G v z u).Connected :=
    (SimpleGraph.connected_iff _).mpr ⟨hpre, hT.connected.nonempty⟩
  have hle : moveGraph G v z u ≤ cutGraph G v z ⊔ SimpleGraph.edge u z := by
    intro a b h
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    rcases moveGraph_adj.mp h with ⟨hne, h | h⟩
    · exact Or.inl (cutGraph_adj.mpr h)
    · exact Or.inr ⟨h, hne⟩
  have hacyc0 : (cutGraph G v z).IsAcyclic :=
    hT.isAcyclic.anti (fun a b h => (cutGraph_adj.mp h).1)
  have hacyc1 : (cutGraph G v z ⊔ SimpleGraph.edge u z).IsAcyclic :=
    SimpleGraph.IsAcyclic.sup_edge_of_not_reachable (cut_not_reachable hT hvz hu) hacyc0
  exact ⟨hconn, hacyc1.anti hle⟩

/-! ### Rooting: potentials and monotonicity along rooted edges (He, Section 2.2) -/

/-- a geodesic from outside the side of `z` to inside it passes through the edge `v z` -/
theorem dist_through {G : SimpleGraph V} (hT : G.IsTree) {v z : V} (hvz : G.Adj v z) {r a : V}
    (hr : r ∉ side G v z) (ha : a ∈ side G v z) : G.dist r a = G.dist r v + 1 + G.dist z a := by
  have key : ∀ n : ℕ, ∀ a, a ∈ side G v z → G.dist r a = n →
      G.dist r a = G.dist r v + 1 + G.dist z a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha hn
      have har : a ≠ r := by
        intro h
        rw [h] at ha
        exact hr ha
      obtain ⟨c, hc, hcd⟩ := closer_exists hT har
      have e1 : G.dist a r = G.dist r a := SimpleGraph.dist_comm
      have e2 : G.dist c r = G.dist r c := SimpleGraph.dist_comm
      have ha' := mem_side.mp ha
      have hza := adj_dist hT hvz a
      by_cases hcs : c ∈ side G v z
      · have ihc := ih (G.dist r c) (by omega) c hcs rfl
        have t1 : G.dist r a ≤ G.dist r v + G.dist v a := hT.connected.dist_triangle
        have t2 : G.dist z a ≤ G.dist z c + G.dist c a := hT.connected.dist_triangle
        have hca : G.dist c a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hc.symm
        omega
      · obtain ⟨h1, h2⟩ := cross_edge hT hvz hc ha hcs
        have h0 : G.dist z a = 0 := by rw [h1]; exact SimpleGraph.dist_self
        rw [h2] at e2 hcd
        omega
  exact key _ a ha rfl

/-- He, equation (4): crossing an edge changes the potential by S − 2·(mass of the far side) -/
theorem potential_step {G : SimpleGraph V} (hT : G.IsTree) {v z : V} (hvz : G.Adj v z) (x : V → ℝ) :
    (dm G *ᵥ x) z - (dm G *ᵥ x) v = (∑ a, x a) - 2 * ∑ a ∈ side G v z, x a := by
  have hs : ∑ a ∈ side G v z, x a = ∑ a, if G.dist z a < G.dist v a then x a else 0 := by
    unfold side
    rw [Finset.sum_filter]
  have h : ∀ a, (G.dist z a : ℝ) * x a - (G.dist v a : ℝ) * x a =
      x a - 2 * (if G.dist z a < G.dist v a then x a else 0) := by
    intro a
    have hza := adj_dist hT hvz a
    by_cases hlt : G.dist z a < G.dist v a
    · simp only [hlt, ↓reduceIte]
      have e : G.dist v a = G.dist z a + 1 := by omega
      have e' : (G.dist v a : ℝ) = (G.dist z a : ℝ) + 1 := by exact_mod_cast e
      rw [e']; ring
    · simp only [hlt, ↓reduceIte]
      have e : G.dist z a = G.dist v a + 1 := by omega
      have e' : (G.dist z a : ℝ) = (G.dist v a : ℝ) + 1 := by exact_mod_cast e
      rw [e']; ring
  simp only [dm, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun a _ => h a), Finset.sum_sub_distrib,
    ← Finset.mul_sum, hs]

/-- the far side of every rooted edge carries at most half of the total mass -/
theorem side_mass_le {G : SimpleGraph V} (hT : G.IsTree) (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) {rho : ℝ}
    (hrho : 0 < rho) (hEig : dm G *ᵥ x = rho • x) (r : V) (hr : ∀ a, x r ≤ x a) :
    ∀ n : ℕ, ∀ v z, G.Adj v z → G.dist r z = G.dist r v + 1 → G.dist r v = n →
      2 * ∑ a ∈ side G v z, x a ≤ ∑ a, x a := by
  have hE : ∀ a, (dm G *ᵥ x) a = rho * x a := by
    intro a
    have h := congrFun hEig a
    rw [Pi.smul_apply, smul_eq_mul] at h
    exact h
  intro n
  induction n with
  | zero =>
    intro v z hvz hd hn
    have hv : r = v := hT.connected.dist_eq_zero_iff.mp hn
    have hp := potential_step hT hvz x
    rw [hE z, hE v] at hp
    have h1 : x v ≤ x z := by
      rw [← hv]
      exact hr z
    have h2 : rho * x v ≤ rho * x z := mul_le_mul_of_nonneg_left h1 hrho.le
    linarith
  | succ n ih =>
    intro v z hvz hd hn
    have hvr : v ≠ r := by
      intro h
      rw [h, SimpleGraph.dist_self] at hn
      omega
    obtain ⟨p, hp, hpd⟩ := closer_exists hT hvr
    have e1 : G.dist v r = G.dist r v := SimpleGraph.dist_comm
    have e2 : G.dist p r = G.dist r p := SimpleGraph.dist_comm
    have ihp := ih p v hp.symm (by omega) (by omega)
    have hsub : side G v z ⊆ side G p v := by
      intro a ha
      rw [mem_side] at ha ⊢
      have hza := adj_dist hT hvz a
      have hpa := adj_dist hT hp a
      rcases hpa with hpa | hpa
      · exfalso
        have hpz : p = z := closer_unique hT hp hvz (b := a) (by omega) (by omega)
        rw [hpz] at e2 hpd
        have e3 : G.dist z r = G.dist r z := SimpleGraph.dist_comm
        omega
      · omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hx a)
    linarith

/-- He, Section 2.2: rooted at a minimiser of x, the Perron vector is nondecreasing along rooted
edges -/
theorem rooted_mono {G : SimpleGraph V} (hT : G.IsTree) (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) {rho : ℝ}
    (hrho : 0 < rho) (hEig : dm G *ᵥ x = rho • x) (r : V) (hr : ∀ a, x r ≤ x a) {v z : V}
    (hvz : G.Adj v z) (hd : G.dist r z = G.dist r v + 1) : x v ≤ x z := by
  have hE : ∀ a, (dm G *ᵥ x) a = rho * x a := by
    intro a
    have h := congrFun hEig a
    rw [Pi.smul_apply, smul_eq_mul] at h
    exact h
  have hm := side_mass_le hT x hx hrho hEig r hr _ v z hvz hd rfl
  have hp := potential_step hT hvz x
  rw [hE z, hE v] at hp
  have h2 : rho * x v ≤ rho * x z := by linarith
  exact le_of_mul_le_mul_left h2 hrho

/-- consequently every vertex of the descendant branch at a child z of v has coordinate at least
x v -/
theorem branch_ge {G : SimpleGraph V} (hT : G.IsTree) (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) {rho : ℝ}
    (hrho : 0 < rho) (hEig : dm G *ᵥ x = rho • x) (r : V) (hr : ∀ a, x r ≤ x a) {v z : V}
    (hvz : G.Adj v z) (hd : G.dist r z = G.dist r v + 1) : ∀ a ∈ side G v z, x v ≤ x a := by
  have hvz_le : x v ≤ x z := rooted_mono hT x hx hrho hEig r hr hvz hd
  have hrs : r ∉ side G v z := by
    rw [mem_side]
    have e1 : G.dist z r = G.dist r z := SimpleGraph.dist_comm
    have e2 : G.dist v r = G.dist r v := SimpleGraph.dist_comm
    omega
  have key : ∀ n : ℕ, ∀ a, a ∈ side G v z → G.dist z a = n → x z ≤ x a := by
    intro n
    induction n with
    | zero =>
      intro a ha hn
      have hza : z = a := hT.connected.dist_eq_zero_iff.mp hn
      exact le_of_eq (congrArg x hza)
    | succ n ih =>
      intro a ha hn
      have haz : a ≠ z := by
        intro h
        rw [h, SimpleGraph.dist_self] at hn
        omega
      obtain ⟨c, hc, hcd⟩ := closer_exists hT haz
      have e1 : G.dist a z = G.dist z a := SimpleGraph.dist_comm
      have e2 : G.dist c z = G.dist z c := SimpleGraph.dist_comm
      have hcs : c ∈ side G v z := by
        by_contra hcs
        exact haz (cross_edge hT hvz hc ha hcs).1
      have ihc := ih c hcs (by omega)
      have d1 := dist_through hT hvz hrs ha
      have d2 := dist_through hT hvz hrs hcs
      have hca := rooted_mono hT x hx hrho hEig r hr hc.symm (by omega)
      linarith
  intro a ha
  exact le_trans hvz_le (key _ a ha rfl)

/-! ### A positive eigenpair (textbook Perron–Frobenius existence; not He's content) -/

/-- The quadratic form of `A`, written as an explicit double sum. -/
noncomputable def perron_f {V : Type*} [Fintype V] (A : Matrix V V ℝ) (z : V → ℝ) : ℝ :=
  ∑ i, ∑ j, z i * A i j * z j

theorem perron_compact {V : Type*} [Fintype V] :
    IsCompact {z : V → ℝ | ∑ i, z i ^ 2 = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
      continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : V → ℝ)) (r := 1)).subset fun z hz => ?_
    have hz' : ∑ j, z j ^ 2 = 1 := hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : z i ^ 2 ≤ ∑ j, z j ^ 2 :=
      Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hz'] at h1
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)

theorem perron_cont {V : Type*} [Fintype V] (A : Matrix V V ℝ) : Continuous (perron_f A) := by
  show Continuous fun z : V → ℝ => ∑ i, ∑ j, z i * A i j * z j
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply i).mul continuous_const).mul (continuous_apply j)

theorem perron_fscale {V : Type*} [Fintype V] (A : Matrix V V ℝ) (k : ℝ) (u : V → ℝ) :
    perron_f A (fun i => k * u i) = k ^ 2 * perron_f A u := by
  simp only [perron_f, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem perron_nscale {V : Type*} [Fintype V] (k : ℝ) (u : V → ℝ) :
    ∑ i, (k * u i) ^ 2 = k ^ 2 * ∑ i, u i ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem perron_expand {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (hsymm : ∀ i j, A i j = A j i) (w v g : V → ℝ)
    (hg : ∀ i, g i = ∑ j, A i j * w j) (t : ℝ) :
    perron_f A (fun i => w i + t * v i) =
      perron_f A w + 2 * t * (∑ i, v i * g i) + t ^ 2 * perron_f A v := by
  have h1 : ∑ i, ∑ j, w i * A i j * v j = ∑ i, v i * g i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm j i]; ring
  have h2 : ∑ i, ∑ j, v i * A i j * w j = ∑ i, v i * g i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc perron_f A (fun i => w i + t * v i)
      = ∑ i, ∑ j, (w i * A i j * w j + t * (v i * A i j * w j) + t * (w i * A i j * v j)
          + t ^ 2 * (v i * A i j * v j)) := by
        simp only [perron_f]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ i, ∑ j, w i * A i j * w j) + t * (∑ i, ∑ j, v i * A i j * w j)
          + t * (∑ i, ∑ j, w i * A i j * v j) + t ^ 2 * ∑ i, ∑ j, v i * A i j * v j := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = perron_f A w + 2 * t * (∑ i, v i * g i) + t ^ 2 * perron_f A v := by
        rw [h1, h2]; simp only [perron_f]; ring

theorem perron_nexpand {V : Type*} [Fintype V] (w v : V → ℝ) (t : ℝ) :
    ∑ i, (w i + t * v i) ^ 2 =
      ∑ i, w i ^ 2 + 2 * t * (∑ i, w i * v i) + t ^ 2 * ∑ i, v i ^ 2 := by
  calc ∑ i, (w i + t * v i) ^ 2
      = ∑ i, (w i ^ 2 + 2 * t * (w i * v i) + t ^ 2 * v i ^ 2) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, w i ^ 2 + 2 * t * (∑ i, w i * v i) + t ^ 2 * ∑ i, v i ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- A nonnegative unit vector maximising the Rayleigh quotient of an entrywise nonnegative
matrix. -/
theorem perron_max {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (hnn : ∀ i j, 0 ≤ A i j) (i₀ : V) :
    ∃ w : V → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i ^ 2 = 1 ∧
      ∀ u : V → ℝ, perron_f A u ≤ perron_f A w * ∑ i, u i ^ 2 := by
  have hne : ({z : V → ℝ | ∑ i, z i ^ 2 = 1}).Nonempty := by
    refine ⟨fun j => if j = i₀ then 1 else 0, ?_⟩
    have h : ∀ j, (if j = i₀ then (1 : ℝ) else 0) ^ 2 = if j = i₀ then 1 else 0 := fun j => by
      split_ifs <;> norm_num
    show ∑ j, (if j = i₀ then (1 : ℝ) else 0) ^ 2 = 1
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  obtain ⟨z₀, hz₀, hmax⟩ :=
    (perron_compact (V := V)).exists_isMaxOn hne (perron_cont A).continuousOn
  have hz₀' : ∑ i, z₀ i ^ 2 = 1 := hz₀
  have hmax' : ∀ y : V → ℝ, ∑ i, y i ^ 2 = 1 → perron_f A y ≤ perron_f A z₀ :=
    fun y hy => isMaxOn_iff.mp hmax y hy
  obtain ⟨w, hw⟩ : ∃ w : V → ℝ, ∀ i, w i = |z₀ i| := ⟨fun i => |z₀ i|, fun _ => rfl⟩
  have hw0 : ∀ i, 0 ≤ w i := fun i => by rw [hw i]; exact abs_nonneg _
  have hw1 : ∑ i, w i ^ 2 = 1 := by
    rw [← hz₀']
    exact Finset.sum_congr rfl fun i _ => by rw [hw i, sq_abs]
  have hfw : perron_f A z₀ ≤ perron_f A w := by
    unfold perron_f
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h := le_abs_self (z₀ i * z₀ j)
    rw [abs_mul, ← hw i, ← hw j] at h
    nlinarith [mul_le_mul_of_nonneg_left h (hnn i j)]
  have hmaxw : ∀ y : V → ℝ, ∑ i, y i ^ 2 = 1 → perron_f A y ≤ perron_f A w :=
    fun y hy => (hmax' y hy).trans hfw
  refine ⟨w, hw0, hw1, fun u => ?_⟩
  have hc : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hc.eq_or_lt with h0 | hpos
  · have hu : ∀ i, u i = 0 := fun i => by
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).mp h0.symm i
        (Finset.mem_univ i)
      exact (pow_eq_zero_iff two_ne_zero).mp h3
    have h4 : perron_f A u = 0 := by
      unfold perron_f
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hu i]; ring
    exact le_of_eq (by rw [h4, ← h0, mul_zero])
  · obtain ⟨k, hk⟩ : ∃ k : ℝ, k ^ 2 * ∑ i, u i ^ 2 = 1 := by
      refine ⟨(Real.sqrt (∑ i, u i ^ 2))⁻¹, ?_⟩
      rw [inv_pow, Real.sq_sqrt hc, inv_mul_cancel₀ hpos.ne']
    have h1 : perron_f A (fun i => k * u i) ≤ perron_f A w :=
      hmaxw (fun i => k * u i) (by
        show ∑ i, (k * u i) ^ 2 = 1
        rw [perron_nscale]; exact hk)
    rw [perron_fscale] at h1
    calc perron_f A u = (∑ i, u i ^ 2) * (k ^ 2 * perron_f A u) := by
          rw [← mul_assoc, mul_comm (∑ i, u i ^ 2), hk, one_mul]
      _ ≤ (∑ i, u i ^ 2) * perron_f A w := mul_le_mul_of_nonneg_left h1 hc
      _ = perron_f A w * ∑ i, u i ^ 2 := mul_comm _ _

/-- **Perron eigenpair.** A real symmetric matrix with nonnegative entries and positive
off-diagonal entries, on at least two indices, has a positive eigenvalue with an entrywise
positive eigenvector. -/
theorem perron_exists {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (hsymm : ∀ i j, A i j = A j i) (hnn : ∀ i j, 0 ≤ A i j) (hpos : ∀ i j, i ≠ j → 0 < A i j)
    (hV : ∃ i j : V, i ≠ j) :
    ∃ (lam : ℝ) (x : V → ℝ), 0 < lam ∧ (∀ i, 0 < x i) ∧ A *ᵥ x = lam • x := by
  obtain ⟨i₀, j₀, hij⟩ := hV
  obtain ⟨w, hw0, hw1, hall⟩ := perron_max A hnn i₀
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = perron_f A w := ⟨_, rfl⟩
  rw [← hlam] at hall
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, ∀ i, g i = ∑ j, A i j * w j := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : V → ℝ, ∀ i, v i = g i - lam * w i := ⟨_, fun _ => rfl⟩
  have hβ : ∑ i, v i * g i = lam * (∑ i, w i * v i) + ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 : g i = v i + lam * w i := by rw [hv i]; ring
    rw [h5]; ring
  have hquad : ∀ t : ℝ, 0 ≤ (lam * (∑ i, v i ^ 2) - perron_f A v) * (t * t)
      + (-2 * ∑ i, v i ^ 2) * t + 0 := by
    intro t
    have h : perron_f A (fun i => w i + t * v i) ≤ lam * ∑ i, (w i + t * v i) ^ 2 := hall _
    rw [perron_expand A hsymm w v g hg t, perron_nexpand, hw1, ← hlam, hβ] at h
    nlinarith [h]
  have hd := discrim_le_zero hquad
  simp only [discrim] at hd
  have hv2 : ∑ i, v i ^ 2 = 0 := by
    have h2 : (∑ i, v i ^ 2) ^ 2 ≤ 0 := by nlinarith [hd]
    exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h2 (sq_nonneg _))
  have hv0 : ∀ i, v i = 0 := fun i => by
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp hv2 i
      (Finset.mem_univ i)
    exact (pow_eq_zero_iff two_ne_zero).mp h3
  have hgl : ∀ i, g i = lam * w i := fun i => by
    have h6 := hv i
    rw [hv0 i] at h6
    linarith
  have hex : ∃ a, 0 < w a := by
    by_contra hcon
    push Not at hcon
    have h7 : ∑ i, w i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
      have h0 : w i = 0 := le_antisymm (hcon i) (hw0 i)
      rw [h0]; norm_num
    rw [h7] at hw1
    exact zero_ne_one hw1
  obtain ⟨a, ha⟩ := hex
  have key : ∀ b, b ≠ a → 0 < lam * w b := fun b hb => by
    rw [← hgl b, hg b]
    have h1 : A b a * w a ≤ ∑ j, A b j * w j :=
      Finset.single_le_sum (f := fun j => A b j * w j)
        (fun j _ => mul_nonneg (hnn b j) (hw0 j)) (Finset.mem_univ a)
    exact lt_of_lt_of_le (mul_pos (hpos b a hb) ha) h1
  obtain ⟨b, hb⟩ : ∃ b, b ≠ a := by
    by_cases h : i₀ = a
    · exact ⟨j₀, fun h' => hij (h.trans h'.symm)⟩
    · exact ⟨i₀, h⟩
  have hlampos : 0 < lam := by
    by_contra hneg
    push Not at hneg
    have h8 := key b hb
    nlinarith [mul_nonneg (neg_nonneg.mpr hneg) (hw0 b)]
  have hwpos : ∀ c, 0 < w c := fun c => by
    by_cases hc : c = a
    · rw [hc]; exact ha
    · have h9 := key c hc
      by_contra hneg
      push Not at hneg
      nlinarith [mul_nonneg hlampos.le (neg_nonneg.mpr hneg)]
  refine ⟨lam, w, hlampos, hwpos, ?_⟩
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [← hg i]
  exact hgl i


end HeTree
