```lean
open scoped Pointwise Topology
open Filter

theorem gamma_smul' {m : ℕ} (u : E m) {t : ℝ} (ht : 0 ≤ t) :
    gamma (t • u) = t * gamma u := by
  have hm (a : ℝ) : max (t * a) 0 = t * max a 0 := by
    rcases le_total a 0 with h | h
    · simp [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht h)]
    · simp [max_eq_left h, max_eq_left (mul_nonneg ht h)]
  change max (∑ i, max (t * u i) 0) (∑ i, max (-(t * u i)) 0) = _
  simp only [← mul_neg, hm, ← Finset.mul_sum, gamma]
  rcases le_total (∑ i, max (u i) 0) (∑ i, max (-(u i)) 0) with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h ht)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h ht)]

theorem simplex_compact' (m : ℕ) : IsCompact (simplex m) :=
  Set.Finite.isCompact_convexHull ℝ
    ((Set.finite_range (fun i : Fin m => EuclideanSpace.single i (1 : ℝ))).insert 0)

theorem simplex_int' (n : ℕ) : (interior (simplex n)).Nonempty := by
  let U := (⋂ i : Fin n, {x : E n | 0 < x i}) ∩ {x : E n | ∑ i, x i < 1}
  have ev (i : Fin n) : Continuous (fun x : E n => x i) := by fun_prop
  have ho : IsOpen U := (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (ev i)).inter (isOpen_lt (by fun_prop) continuous_const)
  have hs : U ⊆ simplex n := by
    rw [simplex_eq_coordSimplex]
    intro x hx
    exact ⟨fun i => (show 0 < x i from Set.mem_iInter.mp hx.1 i).le, hx.2.le⟩
  let z : E n := WithLp.toLp 2 (fun _ => 1 / ((n : ℝ)+1))
  refine ⟨z, interior_mono hs ?_⟩
  rw [ho.interior_eq]
  refine ⟨Set.mem_iInter.mpr (fun i => ?_), ?_⟩
  · change 0 < 1 / ((n : ℝ)+1)
    positivity
  · change ∑ _ : Fin n, (1 / ((n : ℝ)+1)) < 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith

noncomputable def pairFrame' (m : ℕ) : E (m+m) ≃ₗᵢ[ℝ] WithLp 2 (E m × E m) := by
  have he : Module.finrank ℝ (WithLp 2 (E m × E m)) = m+m := by
    rw [(WithLp.linearEquiv 2 ℝ (E m × E m)).finrank_eq]
    simp [Module.finrank_prod, E, finrank_euclideanSpace]
  rw [← he]
  exact (stdOrthonormalBasis ℝ (WithLp 2 (E m × E m))).repr.symm

noncomputable def split' (m : ℕ) : E (m+m) ≃ₗ[ℝ] E m × E m :=
  (pairFrame' m).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _)

theorem split_inner' {m : ℕ} (x y : E (m+m)) :
    ⟪x,y⟫ = ⟪(split' m x).1,(split' m y).1⟫ + ⟪(split' m x).2,(split' m y).2⟫ := by
  rw [← (pairFrame' m).inner_map_map x y, WithLp.prod_inner_apply]
  rfl

theorem split_vol' {m : ℕ} (S : Set (E m × E m)) (h : IsCompact S) :
    bodyVolume (split' m ⁻¹' S) = (volume S).toReal := by
  have hp : MeasurePreserving (⇑(split' m)) volume volume :=
    (WithLp.volume_preserving_ofLp _ _).comp (pairFrame' m).measurePreserving
  exact congrArg ENNReal.toReal (hp.measure_preimage h.measurableSet.nullMeasurableSet)

noncomputable def block' (m : ℕ) : Set (E (m+m)) := split' m ⁻¹' (simplex m ×ˢ simplex m)

theorem block_body' (m : ℕ) : IsConvexBody (block' m) := by
  let e := split' m
  let S := simplex m
  have hS : IsCompact S := simplex_compact' _
  have hC : Convex ℝ S := convex_convexHull _ _
  have he : Continuous (⇑e) := e.toLinearMap.continuous_of_finiteDimensional
  change IsCompact (e ⁻¹' (S ×ˢ S)) ∧ Convex ℝ (e ⁻¹' (S ×ˢ S)) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · have eq : e ⁻¹' (S ×ˢ S) = e.symm '' (S ×ˢ S) := by
      ext x
      exact ⟨fun h => ⟨e x,h,e.symm_apply_apply x⟩, by
        rintro ⟨y,hy,rfl⟩
        simpa using hy⟩
    rw [eq]
    exact (hS.prod hS).image e.symm.toLinearMap.continuous_of_finiteDimensional
  · intro x hx y hy a b ha hb hab
    change e (a • x + b • y) ∈ S ×ˢ S
    rw [map_add, map_smul, map_smul]
    exact (hC.prod hC) hx hy ha hb hab
  · obtain ⟨x,hx⟩ := simplex_int' m
    let U := e ⁻¹' (interior S ×ˢ interior S)
    have ho : IsOpen U := (isOpen_interior.prod isOpen_interior).preimage he
    have hs : U ⊆ block' m := fun z hz => ⟨interior_subset hz.1, interior_subset hz.2⟩
    refine ⟨e.symm (x,x), interior_mono hs ?_⟩
    rw [ho.interior_eq]
    change e (e.symm (x,x)) ∈ interior S ×ˢ interior S
    rw [e.apply_symm_apply]
    exact ⟨hx,hx⟩

theorem block_volume' (m : ℕ) : bodyVolume (block' m) = bodyVolume (simplex m)^2 := by
  rw [block', split_vol' _ ((simplex_compact' m).prod (simplex_compact' m))]
  change ((volume.prod volume) _).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul, pow_two]
  rfl

theorem block_overlap' {m : ℕ} (u : E (m+m)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    bodyVolume (block' m ∩ ((fun y : E (m+m) => t • u + y) '' block' m)) =
      bodyVolume (block' m) * (1-t*gamma (split' m u).1)^m *
        (1-t*gamma (split' m u).2)^m := by
  let e := split' m
  let B := simplex m ×ˢ simplex m
  have hc : IsCompact B := (simplex_compact' m).prod (simplex_compact' m)
  have small (a : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, t*a < 1 := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact (isOpen_lt (show Continuous (fun t : ℝ => t*a) by fun_prop)
      continuous_const).mem_nhds (show (0:ℝ)*a < 1 by simp)
  filter_upwards [self_mem_nhdsWithin, small (gamma (e u).1), small (gamma (e u).2)]
    with t ht h₁ h₂
  change 0 < t at ht
  let v := t • (e u).1
  let w := t • (e u).2
  have hev : e (t • u) = (v,w) := by rw [map_smul]; rfl
  have heq : block' m ∩ ((fun y : E (m+m) => t • u + y) '' block' m) =
      e ⁻¹' (B ∩ ((fun y => (v,w) + y) '' B)) := by
    ext x
    constructor
    · rintro ⟨hx,z,hz,rfl⟩
      exact ⟨hx, e z, hz, by rw [map_add, hev]⟩
    · rintro ⟨hx,z,hz,he⟩
      refine ⟨hx,e.symm z,?_,e.injective ?_⟩
      · change e (e.symm z) ∈ B
        simpa using hz
      · rw [map_add, hev, e.apply_symm_apply]
        exact he
  rw [heq, split_vol' _ (hc.inter_right (hc.image
    (show Continuous (fun y : E m × E m => (v,w)+y) by fun_prop)).isClosed)]
  have hv : gamma v = t * gamma (e u).1 := gamma_smul' _ ht.le
  have hw : gamma w = t * gamma (e u).2 := gamma_smul' _ ht.le
  rw [simplex_prod_overlap_volume v w (hv.trans_lt h₁) (hw.trans_lt h₂), hv, hw, block_volume']

theorem inner_box_shift' {n : ℕ} (v z : E n) (hz : ∀ i, z i ∈ Icc (0:ℝ) 1)
    (s : ℝ) (hs : s ∈ Icc 0 1) :
    ⟪v, z + s • (WithLp.toLp 2 (fun _ : Fin n => (-1:ℝ)) : E n)⟫ ≤ gamma v := by
  have hp (i : Fin n) : (z i + s*(-1)) * v i ≤
      (1-s)*max (v i) 0 + s*max (-(v i)) 0 := by
    rcases le_total (v i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (hz i).1 h]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      nlinarith only [mul_le_mul_of_nonneg_right (hz i).2 h]
  change ∑ i, (z i + s*(-1)) * v i ≤ gamma v
  apply (Finset.sum_le_sum (fun i _ => hp i)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have ha : (∑ i, max (v i) 0) ≤ gamma v := le_max_left _ _
  have hb : (∑ i, max (-(v i)) 0) ≤ gamma v := le_max_right _ _
  nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hb hs.1]

#check ae_iff
#check ae_ne
#check EuclideanSpace.inner_single_left
#check EuclideanSpace.norm_single
#check real_inner_smul_left
#check Finset.le_max'
#check Finset.max'_mem
```
