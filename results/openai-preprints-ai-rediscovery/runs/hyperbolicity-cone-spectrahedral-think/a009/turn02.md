```lean
open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem boundary_real_gram {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, M = B.conjTranspose * B := by
  classical
  have h0 : 0 ≤ M := by
    first
    | exact Matrix.nonneg_iff_posSemidef.mpr hM
    | exact hM.nonneg
    | change (M - 0).PosSemidef
      simpa using hM
  change ∃ B : Matrix (Fin n) (Fin n) ℝ, M = star B * B
  first
  | exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  | exact (CStarAlgebra.nonneg_iff_eq_star_mul_self M).mp h0
  | exact nonneg_iff_eq_star_mul_self.mp h0
  | refine ⟨CFC.sqrt M, ?_⟩
    have hs : IsSelfAdjoint (CFC.sqrt M) := by
      first
      | exact IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg M)
      | exact (CFC.sqrt_nonneg M).isSelfAdjoint
      | exact CFC.isSelfAdjoint_sqrt M
      | cfc_tac
    rw [hs.star_eq]
    symm
    first
    | exact CFC.sqrt_mul_sqrt_self M h0
    | exact CFC.sqrt_mul_sqrt_self M
    | simpa only [pow_two] using CFC.sq_sqrt M h0
    | simpa only [pow_two] using CFC.sq_sqrt M
    | exact?

set_option maxHeartbeats 2000000 in
theorem spectrahedral_joint_boundary_grams
    {ι : Type} [Fintype ι] {K : Set (ι → ℝ)}
    (hK : IsSpectrahedral K)
    (horth : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → y ∈ K) :
    ∃ N : ℕ, 0 < N ∧ ∃ V : Submodule ℝ (ι → Fin N → ℝ),
      (∀ y : ι → ℝ, y ∈ K ↔
        ∀ v ∈ V, 0 ≤ ∑ i, y i * ∑ j, (v i j) ^ 2) ∧
      ∀ x ∈ K, ∀ g : ι → ℝ,
        (∀ a : ι → ℝ,
          ((∑ i, a i) = 1 ∧
            (∀ y ∈ K, 0 ≤ ∑ i, y i * a i) ∧
            (∑ i, x i * a i) = 0) ↔ a = g) →
        ∃ v ∈ V, (fun i => ∑ j, (v i j) ^ 2) = g ∧
          ∀ w ∈ V, (∑ i, x i * ∑ j, w i j * v i j) = 0 := by
  classical
  obtain ⟨N, hN, A, hsym, hset⟩ := hK
  have hA (i : ι) : (A i).PosSemidef := by
    let y : ι → ℝ := fun k => if k = i then 1 else 0
    have hy := horth y (by intro k; dsimp [y]; split <;> norm_num)
    rw [hset] at hy
    change (∑ k, y k • A k).PosSemidef at hy
    have he : (∑ k, y k • A k) = A i := by
      rw [Finset.sum_eq_single i]
      · simp [y]
      · intro j _ hj
        simp [y, hj]
      · simp
    rwa [he] at hy
  choose B hB using fun i => boundary_real_gram (A i) (hA i)
  let F : (Fin N → ℝ) →ₗ[ℝ] (ι → Fin N → ℝ) :=
    { toFun := fun u i => (B i).mulVec u
      map_add' := by
        intro u v
        funext i j
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        funext i j
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] }
  let V := LinearMap.range F
  let b (v : ι → Fin N → ℝ) (i : ι) : ℝ := ∑ j, (v i j) ^ 2
  let m (v : ι → Fin N → ℝ) : ℝ := ∑ i, b v i
  let q (y : ι → ℝ) (v : ι → Fin N → ℝ) : ℝ := ∑ i, y i * b v i
  have single (u : Fin N → ℝ) (i : ι) : glueQ (A i) u = b (F u) i := by
    change glueQ (A i) u = ∑ l, ((B i).mulVec u l) ^ 2
    calc
      glueQ (A i) u =
          ∑ j, ∑ k, ∑ l, u j * (B i l j * B i l k) * u k := by
            simp [glueQ, hB i, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ j, ∑ l, ∑ k, u j * (B i l j * B i l k) * u k :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ l, ∑ j, ∑ k, u j * (B i l j * B i l k) * u k := Finset.sum_comm
      _ = _ := by
        simp only [Matrix.mulVec, dotProduct, pow_two, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        ring
  have pencilQ (y : ι → ℝ) (u : Fin N → ℝ) :
      glueQ (∑ i, y i • A i) u = q y (F u) := by
    have aux (s : Finset ι) :
        glueQ (∑ i ∈ s, y i • A i) u = ∑ i ∈ s, y i * b (F u) i := by
      induction s using Finset.induction_on with
      | empty => simp [glueQ]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, glueQ_add, glueQ_smul, single, ih]
    exact aux Finset.univ
  have herm (y : ι → ℝ) : (∑ i, y i • A i).IsHermitian := by
    change (∑ i, y i • A i).conjTranspose = _
    apply Matrix.ext
    intro j k
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply, Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hh := congrFun (congrFun (hsym i) j) k
    change A i k j = A i j k at hh
    rw [hh]
  have rep (y : ι → ℝ) : y ∈ K ↔ ∀ v ∈ V, 0 ≤ q y v := by
    rw [hset]
    change (∑ i, y i • A i).PosSemidef ↔ _
    constructor
    · intro hp v hv
      obtain ⟨u, rfl⟩ := hv
      rw [← pencilQ, glueQ_eq]
      exact hp.dotProduct_mulVec_nonneg u
    · intro hp
      apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      refine ⟨herm y, ?_⟩
      intro u
      rw [← glueQ_eq, pencilQ]
      exact hp (F u) ⟨u, rfl⟩
  refine ⟨N, hN, V, rep, ?_⟩
  intro x hx g hnormal
  have hg := (hnormal g).2 rfl
  have outside (δ : ℝ) (hδ : 0 < δ) : (fun i => x i - δ) ∉ K := by
    intro hy
    have hh := hg.2.1 _ hy
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hg.2.2, hg.1,
      mul_one] at hh
    linarith
  have bscale (c : ℝ) (v : ι → Fin N → ℝ) (i : ι) :
      b (c • v) i = c ^ 2 * b v i := by
    simp [b, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have mscale (c : ℝ) (v : ι → Fin N → ℝ) : m (c • v) = c ^ 2 * m v := by
    simp only [m, bscale, Finset.mul_sum]
  have qscale (c : ℝ) (v : ι → Fin N → ℝ) : q x (c • v) = c ^ 2 * q x v := by
    simp only [q, bscale, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have shift (δ : ℝ) (v : ι → Fin N → ℝ) :
      q (fun i => x i - δ) v = q x v - δ * m v := by
    simp only [q, m, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have test (δ : ℝ) (hδ : 0 < δ) : ∃ v ∈ V, m v = 1 ∧ q x v < δ := by
    have hh := mt (rep (fun i => x i - δ)).2 (outside δ hδ)
    push_neg at hh
    obtain ⟨w, hw, hneg⟩ := hh
    rw [shift] at hneg
    have hpos := (rep x).1 hx w hw
    have hm : 0 < m w := by
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le hn]
    let c := (Real.sqrt (m w))⁻¹
    have hc : 0 < c ^ 2 := pow_pos (inv_pos.mpr (Real.sqrt_pos.2 hm)) _
    have hcm : c ^ 2 * m w = 1 := by
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']
    refine ⟨c • w, V.smul_mem c hw, (mscale _ _).trans hcm, ?_⟩
    rw [qscale]
    calc
      c ^ 2 * q x w < c ^ 2 * (δ * m w) := mul_lt_mul_of_pos_left (by linarith) hc
      _ = δ := by rw [mul_left_comm, hcm, mul_one]
  let T : Set (ι → Fin N → ℝ) := {v | v ∈ V ∧ m v = 1}
  have cm : Continuous m := by dsimp [m, b]; fun_prop
  have cq : Continuous (q x) := by dsimp [q, b]; fun_prop
  have closedT : IsClosed T :=
    V.isClosed_of_finiteDimensional.inter (isClosed_eq cm continuous_const)
  have compactT : IsCompact T := by
    have hc : IsCompact (Set.Icc (fun (_ : ι) (_ : Fin N) => (-1 : ℝ))
        (fun _ _ => 1)) := isCompact_Icc
    apply hc.of_isClosed_subset closedT
    intro v hv
    have hb (i : ι) : 0 ≤ b v i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have bound (i : ι) (j : Fin N) : (v i j) ^ 2 ≤ 1 := calc
      (v i j) ^ 2 ≤ b v i :=
        Finset.single_le_sum (fun k _ => sq_nonneg (v i k)) (Finset.mem_univ j)
      _ ≤ m v := Finset.single_le_sum (fun k _ => hb k) (Finset.mem_univ i)
      _ = 1 := hv.2
    exact ⟨fun i j => by nlinarith [bound i j, sq_nonneg (v i j + 1)],
      fun i j => by nlinarith [bound i j, sq_nonneg (v i j - 1)]⟩
  have hne : T.Nonempty := by
    obtain ⟨v, hv, hm, _⟩ := test 1 zero_lt_one
    exact ⟨v, hv, hm⟩
  obtain ⟨v, hv, hmin⟩ := compactT.exists_isMinOn hne cq.continuousOn
  have hz : q x v = 0 := by
    refine le_antisymm ?_ ((rep x).1 hx v hv.1)
    by_contra! hp
    obtain ⟨w, hw, hm, hlt⟩ := test (q x v) hp
    have hw' : w ∈ T := ⟨hw, hm⟩
    have hle : q x v ≤ q x w := isMinOn_iff.mp hmin w hw'
    exact (not_lt_of_ge hle) hlt
  refine ⟨v, hv.1, (hnormal (b v)).1 ⟨hv.2, fun y hy => (rep y).1 hy v hv.1, hz⟩, ?_⟩
  intro w hw
  let cross : ℝ := ∑ i, x i * ∑ j, w i j * v i j
  change cross = 0
  have expand (t : ℝ) :
      q x (w + t • v) = q x w + 2 * t * cross + t ^ 2 * q x v := by
    simp only [q, b, cross, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  by_contra hn
  let t := -(q x w + 1) / (2 * cross)
  have he : t * (2 * cross) = -(q x w + 1) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)
  have hp := (rep x).1 hx _ (V.add_mem hw (V.smul_mem t hv.1))
  rw [expand, hz, mul_zero, add_zero] at hp
  nlinarith only [hp, he]
```
