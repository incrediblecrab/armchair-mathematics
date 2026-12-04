```lean
namespace GraphEndpoint

private def bil {n : Type} [Fintype n] (M : Matrix n n ℝ) (u v : n → ℝ) : ℝ :=
  ∑ i, u i * (M.mulVec v) i

private theorem symm_of_psd {n : Type} [Fintype n] {M : Matrix n n ℝ}
    (h : M.PosSemidef) : M.IsSymm := by
  ext i j
  exact congrFun (congrFun h.isHermitian i) j

private theorem bil_swap {n : Type} [Fintype n] (M : Matrix n n ℝ)
    (hs : M.IsSymm) (u v : n → ℝ) : bil M u v = bil M v u := by
  simp only [bil, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij := congrFun (congrFun hs i) j
  change M j i = M i j at hij
  rw [hij]
  ring

private theorem bil_addL {n : Type} [Fintype n] (M : Matrix n n ℝ) (u v w : n → ℝ) :
    bil M (u + v) w = bil M u w + bil M v w := by
  simp [bil, add_mul, Finset.sum_add_distrib]

private theorem bil_smulL {n : Type} [Fintype n] (M : Matrix n n ℝ) (t : ℝ) (u v : n → ℝ) :
    bil M (t • u) v = t * bil M u v := by
  simp [bil, Finset.mul_sum, mul_assoc]

private theorem bil_addR {n : Type} [Fintype n] (M : Matrix n n ℝ) (hs : M.IsSymm)
    (u v w : n → ℝ) : bil M u (v + w) = bil M u v + bil M u w := by
  rw [bil_swap M hs u (v+w), bil_addL, bil_swap M hs v u, bil_swap M hs w u]

private theorem bil_smulR {n : Type} [Fintype n] (M : Matrix n n ℝ) (hs : M.IsSymm)
    (t : ℝ) (u v : n → ℝ) : bil M u (t • v) = t * bil M u v := by
  rw [bil_swap M hs u (t • v), bil_smulL, bil_swap M hs v u]

private theorem bil_nonneg {n : Type} [Fintype n] {M : Matrix n n ℝ}
    (h : M.PosSemidef) (v : n → ℝ) : 0 ≤ bil M v v := by
  simpa [bil, dotProduct] using h.dotProduct_mulVec_nonneg v

private theorem bil_null {n : Type} [Fintype n] {M : Matrix n n ℝ}
    (h : M.PosSemidef) (v : n → ℝ) (hz : bil M v v = 0) : M.mulVec v = 0 := by
  classical
  have hs := symm_of_psd h
  have hcross (u : n → ℝ) : bil M u v = 0 := by
    by_contra hn
    let t := -(bil M u u + 1) / (2 * bil M u v)
    have ht : t * (2 * bil M u v) = -(bil M u u + 1) :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)
    have hp := bil_nonneg h (u + t • v)
    simp only [bil_addL, bil_addR M hs, bil_smulL, bil_smulR M hs,
      bil_swap M hs v u, hz, mul_zero, add_zero] at hp
    linarith only [ht, hp]
  funext i
  simpa [bil, ite_mul] using hcross (fun j => if j = i then 1 else 0)

private theorem discard_kernel {n : Type} [Fintype n] (M : Matrix n n ℝ)
    (hs : M.IsSymm) (k c : n → ℝ) (hk : M.mulVec k = 0) :
    bil M (k+c) (k+c) = bil M c c := by
  have hz (u : n → ℝ) : bil M u k = 0 := by simp [bil, hk]
  have hc : bil M k c = 0 := (bil_swap M hs k c).trans (hz c)
  simp only [bil_addL, bil_addR M hs, hc, hz, zero_add]

theorem sharp_endpoint_has_active_kernel {n : Type} [Fintype n]
    (H D : Matrix n n ℝ) (hH : H.PosSemidef) (hD : D.PosSemidef)
    (hcut : ∀ t : ℝ, 0 < t → ¬ (H + (-t) • D).PosSemidef) :
    ∃ v : n → ℝ, H.mulVec v = 0 ∧ D.mulVec v ≠ 0 := by
  classical
  by_contra! hker
  let L : (n → ℝ) →ₗ[ℝ] (n → ℝ) :=
    { toFun := H.mulVec
      map_add' := by
        intro u v
        funext i
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r u
        funext i
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] }
  let K := L.ker
  obtain ⟨C, hC⟩ : ∃ C : Submodule ℝ (n → ℝ), IsCompl K C := by
    first | exact Submodule.exists_isCompl K | exact exists_isCompl K
  let Z := ↥(Metric.sphere (0 : C) 1)
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : C) 1)
  let vec (z : Z) : n → ℝ := (z.1 : C)
  have hvec : Continuous vec := continuous_subtype_val.comp continuous_subtype_val
  have hb (M : Matrix n n ℝ) : Continuous (fun v : n → ℝ => bil M v v) := by
    unfold bil Matrix.mulVec dotProduct
    fun_prop
  let F (p : ℝ × Z) := bil H (vec p.2) (vec p.2) - p.1 * bil D (vec p.2) (vec p.2)
  have hF : Continuous F :=
    ((hb H).comp (hvec.comp continuous_snd)).sub
      (continuous_fst.mul ((hb D).comp (hvec.comp continuous_snd)))
  have hp (z : Z) : 0 < F (0,z) := by
    change 0 < bil H (vec z) (vec z) - 0 * _
    rw [zero_mul, sub_zero]
    refine lt_of_le_of_ne (bil_nonneg hH _) ?_
    intro he
    have hk : vec z ∈ K := bil_null hH _ he.symm
    have hkc : vec z ∈ K ⊓ C := ⟨hk, z.1.2⟩
    rw [hC.inf_eq_bot] at hkc
    have hv0 : vec z = 0 := by
      first | exact hkc | simpa using hkc | exact (Submodule.mem_bot ℝ).mp hkc
    have hz : z.1 = (0 : C) := Subtype.ext hv0
    have hd := z.2
    rw [Metric.mem_sphere, hz, dist_self] at hd
    norm_num at hd
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp (faceSchur_pos_near F hF hp)
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have hpos : ∀ z : Z, 0 < F (t,z) := by
    apply he
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self hε
  have hsH := symm_of_psd hH
  have hsD := symm_of_psd hD
  apply hcut t ht
  apply glue_shift_psd hsH hD (-t)
  intro v
  have hbq (M : Matrix n n ℝ) (u : n → ℝ) : glueQ M u = bil M u u := by
    simp [glueQ_eq, bil, dotProduct]
  have hvs : v ∈ K ⊔ C := by rw [hC.sup_eq_top]; trivial
  obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hvs
  have hkH : H.mulVec k = 0 := hk
  rw [hbq, hbq, discard_kernel H hsH k c hkH, discard_kernel D hsD k c (hker k hkH)]
  let w : C := ⟨c, hc⟩
  by_cases hw : w = 0
  · have hc0 : c = 0 := congrArg Subtype.val hw
    simp [hc0, bil]
  · have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hu : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : C) 1 := by
      simp [Metric.mem_sphere, norm_smul] <;> exact inv_mul_cancel₀ hnorm
    have hh := hpos ⟨‖w‖⁻¹ • w, hu⟩
    change 0 < bil H (‖w‖⁻¹ • c) (‖w‖⁻¹ • c) -
      t * bil D (‖w‖⁻¹ • c) (‖w‖⁻¹ • c) at hh
    simp only [bil_smulL, bil_smulR H hsH, bil_smulR D hsD] at hh
    by_contra! hn
    have hbad := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (‖w‖⁻¹)) hn.le
    nlinarith only [hh, hbad]

def markedPoint {ι : Type} (x : ι → ℝ) (z : ℝ) : Option ι → ℝ
  | none => z
  | some i => x i

/-- A spectrahedral representation of a cone containing the orthant gives
active Gram data on every sharp rational graph patch. No bound on the size,
strict feasibility of the given pencil, or determinant multiplicity is assumed. -/
theorem spectrahedral_graph_active_gram {ι : Type} [Fintype ι]
    (K : Set (Option ι → ℝ)) (hK : IsSpectrahedral K)
    (horth : ∀ y : Option ι → ℝ, (∀ j, 0 ≤ y j) → y ∈ K)
    (U : Set (ι → ℝ)) (a b : MvPolynomial ι ℝ)
    (ha : ∀ x ∈ U, MvPolynomial.eval x a ≠ 0)
    (hgraph : ∀ x ∈ U, ∀ z : ℝ, markedPoint x z ∈ K ↔
      -(MvPolynomial.eval x b) / MvPolynomial.eval x a ≤ z) :
    ∃ N : ℕ, 0 < N ∧ ∃ (D : Matrix (Fin N) (Fin N) ℝ)
      (B : ι → Matrix (Fin N) (Fin N) ℝ),
      ∀ x ∈ U, ∃ v : Fin N → ℝ, D.mulVec v ≠ 0 ∧ ∀ r,
        MvPolynomial.eval x b * ((D.transpose * D).mulVec v) r =
          MvPolynomial.eval x a * ∑ i, x i * (((B i).transpose * B i).mulVec v) r := by
  classical
  obtain ⟨N, hN, A, hsym, hrep⟩ := hK
  have hpsd (i : Option ι) : (A i).PosSemidef := by
    let u (j : Option ι) : ℝ := if j = i then 1 else 0
    have hu := horth u (fun j => by dsimp [u]; split <;> norm_num)
    rw [hrep] at hu
    change (∑ j, u j • A j).PosSemidef at hu
    have he : (∑ j, u j • A j) = A i := by
      rw [Finset.sum_eq_single i]
      · simp [u]
      · intro j _ hj
        simp [u, hj]
      · simp
    rwa [he] at hu
  have hfact (i : Option ι) :
      ∃ T : Matrix (Fin N) (Fin N) ℝ, A i = T.transpose * T := by
    have h := hpsd i
    first
    | exact Matrix.posSemidef_iff_eq_transpose_mul_self.mp h
    | exact Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp h
    | exact h.exists_eq_conjTranspose_mul_self
    | exact?
  choose T hT using hfact
  let L (x : ι → ℝ) : Matrix (Fin N) (Fin N) ℝ := ∑ i, x i • A (some i)
  have pencil (x : ι → ℝ) (z : ℝ) :
      markedPoint x z ∈ K ↔ (z • A none + L x).PosSemidef := by
    rw [hrep]
    change (∑ j : Option ι, markedPoint x z j • A j).PosSemidef ↔ _
    simp [Fintype.sum_option, markedPoint, L, add_comm]
  have row (x : ι → ℝ) (z : ℝ) (v : Fin N → ℝ) (r : Fin N) :
      ((z • A none + L x).mulVec v) r = z * ((A none).mulVec v) r +
        ∑ i, x i * ((A (some i)).mulVec v) r := by
    simp only [L, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.sum_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    congr 1
    rw [Finset.sum_comm]
  refine ⟨N, hN, T none, fun i => T (some i), ?_⟩
  intro x hx
  let z := -(MvPolynomial.eval x b) / MvPolynomial.eval x a
  let H := z • A none + L x
  have hp : H.PosSemidef := (pencil x z).mp ((hgraph x hx z).mpr le_rfl)
  have hcut (t : ℝ) (ht : 0 < t) : ¬ (H + (-t) • A none).PosSemidef := by
    have he : H + (-t) • A none = (z - t) • A none + L x := by
      dsimp only [H]
      rw [sub_eq_add_neg, add_smul]
      abel
    rw [he]
    intro h
    have hz : z ≤ z - t := (hgraph x hx _).mp ((pencil x _).mpr h)
    linarith
  obtain ⟨v, hnull, hactive⟩ := sharp_endpoint_has_active_kernel H (A none) hp (hpsd none) hcut
  refine ⟨v, ?_, ?_⟩
  · intro hv
    apply hactive
    rw [hT none, ← Matrix.mulVec_mulVec, hv]
    simp
  · intro r
    simp only [← hT]
    have hr := congrFun hnull r
    change ((z • A none + L x).mulVec v) r = 0 at hr
    rw [row] at hr
    dsimp only [z] at hr
    field_simp [ha x hx] at hr
    nlinarith only [hr]

end GraphEndpoint
```
