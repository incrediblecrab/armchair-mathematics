```lean
open scoped BigOperators Topology

private theorem profile_euclidean_sq {κ : Type} [Fintype κ]
    (u : EuclideanSpace ℝ κ) : ‖u‖ ^ 2 = ∑ j, (u j) ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq u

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

private theorem profile_factor_fin (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (hs : M.IsSymm) (hp : M.PosSemidef) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ,
      ∀ v, glueQ M v = ∑ k, (C.mulVec v k) ^ 2 := by
  classical
  first
  | have hf : ∃ C : Matrix (Fin n) (Fin n) ℝ, M = C.conjTranspose * C := by
      first
      | exact (Matrix.posSemidef_iff_eq_conjTranspose_mul_self M).mp hp
      | exact (Matrix.posSemidef_iff_eq_transpose_mul_self M).mp hp
      | exact (open scoped MatrixOrder Matrix.Norms.L2Operator in
          show ∃ C : Matrix (Fin n) (Fin n) ℝ, M = C.conjTranspose * C from by
            have hm : 0 ≤ M := by first | exact hp | exact hp.nonneg
            first
            | exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm
            | refine ⟨CFC.sqrt M, ?_⟩
              change M = star (CFC.sqrt M) * CFC.sqrt M
              have hsa : IsSelfAdjoint (CFC.sqrt M) := (CFC.sqrt_nonneg M).isSelfAdjoint
              rw [hsa.star_eq]
              symm
              first
              | exact CFC.sqrt_mul_sqrt_self M
              | exact CFC.sqrt_mul_sqrt_self M hm
              | exact CFC.sqrt_mul_sqrt_self hm)
    obtain ⟨C, hC⟩ := hf
    exact ⟨C, fun v => by rw [hC, profile_gram_sq]⟩
  | have h : ∀ v, 0 ≤ glueQ M v := fun v => by
      rw [glueQ_eq]
      exact hp.dotProduct_mulVec_nonneg v
    clear hp
    induction n with
    | zero => exact ⟨0, fun v => by simp [glueQ]⟩
    | succ n ih =>
      let a := M 0 0
      let l (j : Fin n) := M 0 j.succ
      let H : Matrix (Fin n) (Fin n) ℝ := fun i j => M i.succ j.succ
      let d (v : Fin n → ℝ) := ∑ j, l j * v j
      have col (i : Fin n) : M i.succ 0 = l i := congrFun (congrFun hs 0) i.succ
      have expand (u : Fin (n + 1) → ℝ) :
          glueQ M u = a * (u 0) ^ 2 + 2 * u 0 * d (fun i => u i.succ) +
            glueQ H (fun i => u i.succ) := by
        have p₀ (j : Fin n) : u 0 * M 0 j.succ * u j.succ =
            u 0 * (l j * u j.succ) := mul_assoc _ _ _
        have p₁ (j : Fin n) : u j.succ * M j.succ 0 * u 0 =
            u 0 * (l j * u j.succ) := by rw [col]; ring
        simp only [glueQ, Fin.sum_univ_succ, Finset.sum_add_distrib, p₀, p₁,
          ← Finset.mul_sum, a, d, H] <;> ring
      have test (t : ℝ) (v : Fin n → ℝ) :
          0 ≤ a * t ^ 2 + 2 * t * d v + glueQ H v := by
        have ht := h (Fin.cons t v)
        rw [expand] at ht
        simpa only [Fin.cons_zero, Fin.cons_succ] using ht
      have ha : 0 ≤ a := by simpa [d, glueQ] using test 1 0
      have zeroRow (hz : a = 0) (v : Fin n → ℝ) : d v = 0 := by
        by_contra hn
        have hden : 2 * d v ≠ 0 := mul_ne_zero (by norm_num) hn
        let t := -(glueQ H v + 1) / (2 * d v)
        have eqn : 2 * t * d v = -(glueQ H v + 1) := calc
          _ = t * (2 * d v) := by ring
          _ = _ := div_mul_cancel₀ _ hden
        have hh := test t v
        rw [hz, zero_mul, zero_add, eqn] at hh
        linarith
      let b (j : Fin n) := l j / Real.sqrt a
      let k (v : Fin n → ℝ) := ∑ j, b j * v j
      let S : Matrix (Fin n) (Fin n) ℝ := fun i j => H i j - b i * b j
      have lin (v : Fin n → ℝ) : Real.sqrt a * k v = d v := by
        by_cases hz : a = 0
        · rw [hz, Real.sqrt_zero, zero_mul, zeroRow hz v]
        · have hr : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne ha hz.symm)).ne'
          simp only [k, b, d, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          field_simp [hr] <;> ring
      have residual (v : Fin n → ℝ) : glueQ S v = glueQ H v - (k v) ^ 2 := by
        simp only [glueQ, S, k, mul_sub, sub_mul, Finset.sum_sub_distrib, pow_two,
          Finset.sum_mul, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      have completeSq (t : ℝ) (v : Fin n → ℝ) :
          a * t ^ 2 + 2 * t * d v + glueQ H v =
            (Real.sqrt a * t + k v) ^ 2 + glueQ S v := by
        rw [residual, ← lin v, add_sq, mul_pow, Real.sq_sqrt ha]
        ring
      have hS (v : Fin n → ℝ) : 0 ≤ glueQ S v := by
        by_cases hz : a = 0
        · rw [residual]
          simpa [k, b, hz] using test 0 v
        · have hr : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne ha hz.symm)).ne'
          have hh := test (-k v / Real.sqrt a) v
          rw [completeSq] at hh
          have he : Real.sqrt a * (-k v / Real.sqrt a) + k v = 0 := by
            field_simp [hr] <;> ring
          simpa [he] using hh
      have ss : S.IsSymm := by
        ext i j
        change H j i - b j * b i = H i j - b i * b j
        rw [show H j i = H i j from congrFun (congrFun hs i.succ) j.succ,
          mul_comm (b j) (b i)]
      obtain ⟨D, hD⟩ := ih S ss hS
      let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Fin.cons (Fin.cons (Real.sqrt a) b) (fun i => Fin.cons (0 : ℝ) (D i))
      have row₀ (v : Fin (n + 1) → ℝ) :
          C.mulVec v 0 = Real.sqrt a * v 0 + k (fun i => v i.succ) := by
        simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, k]
      have rowS (v : Fin (n + 1) → ℝ) (i : Fin n) :
          C.mulVec v i.succ = D.mulVec (fun j => v j.succ) i := by
        simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      refine ⟨C, fun v => ?_⟩
      rw [expand, completeSq]
      simp only [Fin.sum_univ_succ, row₀, rowS, hD]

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
  choose C hC using fun i => profile_factor_fin N (M i) (hsym i) (hpsd i)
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
    rw [hC i v, profile_euclidean_sq]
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
