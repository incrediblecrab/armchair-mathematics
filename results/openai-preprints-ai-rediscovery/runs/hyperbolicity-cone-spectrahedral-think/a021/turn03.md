```lean
open scoped BigOperators Topology

private theorem profile_euclidean_sq {κ : Type} [Fintype κ]
    (u : EuclideanSpace ℝ κ) : ‖u‖ ^ 2 = ∑ j, (u j) ^ 2 := by
  first
  | simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq u
  | rw [← real_inner_self_eq_norm_sq]
    simp [PiLp.inner_apply, Real.inner_apply, pow_two]

private theorem profile_gram_sq {κ : Type} [Fintype κ] (C : Matrix κ κ ℝ)
    (v : κ → ℝ) :
    glueQ (C.conjTranspose * C) v = ∑ k, (C.mulVec v k) ^ 2 := by
  simp only [glueQ, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    Matrix.mulVec, dotProduct, pow_two, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2
    intro a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem profile_threshold_attained {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : ι → E →ₗ[ℝ] F) (y : ι → ℝ) (b : ℝ)
    (htest : ∀ t : ℝ, t ≤ b ↔
      ∀ u : E, t * ‖u‖ ^ 2 ≤ ∑ i, y i * ‖B i u‖ ^ 2) :
    ∃ u : E, ‖u‖ = 1 ∧ b = ∑ i, y i * ‖B i u‖ ^ 2 := by
  classical
  let Q : E → ℝ := fun u => ∑ i, y i * ‖B i u‖ ^ 2
  have hcont : Continuous Q := by
    have hc (i : ι) : Continuous (B i) := (B i).continuous_of_finiteDimensional
    dsimp only [Q]
    fun_prop
  have hscale (s : ℝ) (u : E) : Q (s • u) = s ^ 2 * Q u := by
    dsimp only [Q]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have unit (u : E) (hu : u ≠ 0) :
      ‖u‖⁻¹ • u ∈ Metric.sphere (0 : E) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u))] using
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)
  have hn : (Metric.sphere (0 : E) 1).Nonempty := by
    have h : ¬ ∀ u : E, (b + 1) * ‖u‖ ^ 2 ≤ Q u :=
      fun h => (by linarith : ¬ b + 1 ≤ b) ((htest _).2 h)
    push_neg at h
    obtain ⟨u, hu⟩ := h
    have hu0 : u ≠ 0 := by
      rintro rfl
      simpa [Q] using hu
    exact ⟨_, unit u hu0⟩
  obtain ⟨w, hw, hm⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn hn hcont.continuousOn
  have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
  refine ⟨w, hw1, le_antisymm ?_ ((htest (Q w)).2 ?_)⟩
  · simpa only [hw1, one_pow, mul_one] using (htest b).1 le_rfl w
  · intro u
    by_cases hu : u = 0
    · simp [hu]
    have hle := (isMinOn_iff.mp hm) _ (unit u hu)
    have hundo : ‖u‖ • (‖u‖⁻¹ • u) = u := by
      simp [smul_smul, norm_ne_zero_iff.mpr hu]
    calc
      Q w * ‖u‖ ^ 2 = ‖u‖ ^ 2 * Q w := mul_comm _ _
      _ ≤ ‖u‖ ^ 2 * Q (‖u‖⁻¹ • u) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = Q (‖u‖ • (‖u‖⁻¹ • u)) := (hscale _ _).symm
      _ = Q u := congrArg Q hundo

/-- Even if the pencil is singular everywhere, a finite threshold along `1`
is an attained Rayleigh minimum on the range of the stacked Gram factors. -/
theorem spectrahedral_threshold_has_gram_profile {ι : Type} [Fintype ι]
    (K : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ)
    (horth : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → y ∈ K)
    (hshift : ∀ (y : ι → ℝ) (r : ℝ), (fun i => y i - r) ∈ K ↔ r ≤ f y)
    (hK : IsSpectrahedral K) :
    ∃ (N : ℕ) (E : Submodule ℝ (EuclideanSpace ℝ (ι × Fin N)))
      (B : ι → E →ₗ[ℝ] EuclideanSpace ℝ (Fin N)),
      (∀ (y : ι → ℝ) (u : E), f y * ‖u‖ ^ 2 ≤ ∑ i, y i * ‖B i u‖ ^ 2) ∧
      ∀ y : ι → ℝ, ∃ u : E, ‖u‖ = 1 ∧ f y = ∑ i, y i * ‖B i u‖ ^ 2 := by
  classical
  obtain ⟨N, _, M, hsym, hKM⟩ := hK
  have hpsd (i : ι) : (M i).PosSemidef := by
    have h := horth (fun j => if i = j then (1 : ℝ) else 0)
      (fun j => by split <;> norm_num)
    simpa [hKM, ite_smul] using h
  have fac (i : ι) : ∃ C : Matrix (Fin N) (Fin N) ℝ,
      M i = C.conjTranspose * C := by
    first
    | exact Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (hpsd i)
    | exact (hpsd i).exists_eq_conjTranspose_mul_self
    | exact?
  choose C hC using fac
  let L : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (ι × Fin N) :=
    { toFun := fun v => WithLp.toLp 2 (fun j : ι × Fin N => (C j.1).mulVec v j.2)
      map_add' := by
        intro v w
        ext j
        change (C j.1).mulVec (v + w) j.2 =
          (C j.1).mulVec v j.2 + (C j.1).mulVec w j.2
        rw [Matrix.mulVec_add]
        rfl
      map_smul' := by
        intro r v
        ext j
        change (C j.1).mulVec (r • v) j.2 = r • (C j.1).mulVec v j.2
        simp only [Matrix.mulVec_smul, Pi.smul_apply] }
  let E : Submodule ℝ (EuclideanSpace ℝ (ι × Fin N)) := LinearMap.range L
  let B (i : ι) : E →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun u => WithLp.toLp 2 (fun k => u.val (i,k))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have splitnorm (u : E) : ‖u‖ ^ 2 = ∑ i, ‖B i u‖ ^ 2 := by
    change ‖u.val‖ ^ 2 = _
    simp only [profile_euclidean_sq, Fintype.sum_prod_type]
    rfl
  have gram (i : ι) (v : Fin N → ℝ) :
      glueQ (M i) v = ‖B i (L.rangeRestrict v)‖ ^ 2 := by
    rw [hC i, profile_gram_sq, profile_euclidean_sq]
    rfl
  have evalsum (s : ι → ℝ) (v : Fin N → ℝ) :
      glueQ (∑ i, s i • M i) v = ∑ i, s i * ‖B i (L.rangeRestrict v)‖ ^ 2 := by
    have aux (S : Finset ι) :
        glueQ (∑ i ∈ S, s i • M i) v = ∑ i ∈ S, s i * ‖B i (L.rangeRestrict v)‖ ^ 2 := by
      induction S using Finset.induction_on with
      | empty => simp [glueQ]
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, glueQ_add, glueQ_smul, gram, ih]
    exact aux Finset.univ
  have evalshift (y : ι → ℝ) (r : ℝ) (v : Fin N → ℝ) :
      glueQ (∑ i, (y i - r) • M i) v =
        (∑ i, y i * ‖B i (L.rangeRestrict v)‖ ^ 2) - r * ‖L.rangeRestrict v‖ ^ 2 := by
    rw [evalsum, splitnorm]
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have test (y : ι → ℝ) (r : ℝ) :
      r ≤ f y ↔ ∀ u : E, r * ‖u‖ ^ 2 ≤ ∑ i, y i * ‖B i u‖ ^ 2 := by
    rw [← hshift, hKM]
    change (∑ i, (y i - r) • M i).PosSemidef ↔ _
    constructor
    · intro h u
      obtain ⟨v, hv⟩ := u.property
      have huv : L.rangeRestrict v = u := Subtype.ext hv
      have hh := h.dotProduct_mulVec_nonneg v
      rwa [← glueQ_eq, evalshift, huv, sub_nonneg] at hh
    · intro h
      apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      constructor
      · ext a b
        change (∑ i, (y i - r) • M i) b a = (∑ i, (y i - r) • M i) a b
        simp only [Matrix.sum_apply, Matrix.smul_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [show M i b a = M i a b from congrFun (congrFun (hsym i) a) b]
      · intro v
        rw [← glueQ_eq, evalshift, sub_nonneg]
        exact h _
  exact ⟨N, E, B, fun y => (test y (f y)).1 le_rfl,
    fun y => profile_threshold_attained B y (f y) (test y)⟩
```
