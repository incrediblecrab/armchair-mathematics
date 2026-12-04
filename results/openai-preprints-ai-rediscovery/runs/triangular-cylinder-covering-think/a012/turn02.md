```lean
open scoped Pointwise

private theorem mesh_origin_tetra :
    ∃ v : Fin 4 → Space, (0 : Space) ∈ interior (convexHull ℝ (range v)) := by
  let v : Fin 4 → Space := ![
    WithLp.toLp 2 ![-1,-1,-1], WithLp.toLp 2 ![3,-1,-1],
    WithLp.toLp 2 ![-1,3,-1], WithLp.toLp 2 ![-1,-1,3]]
  let U : Set Space := {x | -1 < x 0 ∧ -1 < x 1 ∧ -1 < x 2 ∧ x 0 + x 1 + x 2 < 1}
  have hc (i : Fin 3) : Continuous (fun x : Space => x i) := by fun_prop
  have ho : IsOpen U :=
    (isOpen_lt continuous_const (hc 0)).inter
      ((isOpen_lt continuous_const (hc 1)).inter
        ((isOpen_lt continuous_const (hc 2)).inter
          (isOpen_lt (((hc 0).add (hc 1)).add (hc 2)) continuous_const)))
  have hs : U ⊆ convexHull ℝ (range v) := by
    intro x hx
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hx
    let w : Fin 4 → ℝ := ![(1-(x 0+x 1+x 2))/4,(x 0+1)/4,(x 1+1)/4,(x 2+1)/4]
    have hw (i : Fin 4) : 0 ≤ w i := by
      fin_cases i <;> dsimp [w] <;> linarith
    have hone : ∑ i, w i = 1 := by
      norm_num [w, Fin.sum_univ_succ] <;> ring
    have hmem : (∑ i, w i • v i) ∈ convexHull ℝ (range v) := by
      apply (convex_convexHull ℝ (range v)).sum_mem
      · exact fun i _ => hw i
      · exact hone
      · exact fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩
    have he : ∑ i, w i • v i = x := by
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      ext i
      fin_cases i
      · change (1-(x 0+x 1+x 2))/4*(-1) +
          ((x 0+1)/4*3 + ((x 1+1)/4*(-1) + (x 2+1)/4*(-1))) = x 0
        ring
      · change (1-(x 0+x 1+x 2))/4*(-1) +
          ((x 0+1)/4*(-1) + ((x 1+1)/4*3 + (x 2+1)/4*(-1))) = x 1
        ring
      · change (1-(x 0+x 1+x 2))/4*(-1) +
          ((x 0+1)/4*(-1) + ((x 1+1)/4*(-1) + (x 2+1)/4*3)) = x 2
        ring
    rwa [he] at hmem
  refine ⟨v, interior_maximal hs ho ?_⟩
  change (-1 : ℝ) < 0 ∧ -1 < (0 : ℝ) ∧ -1 < (0 : ℝ) ∧ (0 : ℝ)+0+0 < 1
  norm_num

private theorem mesh_local_tetra (x : Space) {r : ℝ} (hr : 0 < r) :
    ∃ v : Fin 4 → Space, (∀ i, v i ∈ Metric.ball x r) ∧
      x ∈ interior (convexHull ℝ (range v)) := by
  classical
  obtain ⟨v,hv⟩ := mesh_origin_tetra
  let M := (∑ i, ‖v i‖) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let t := r / M
  have ht : 0 < t := div_pos hr hM
  have htr : t*M = r := div_mul_cancel₀ _ hM.ne'
  let F := fun z : Space => x + t • z
  let H := convexHull ℝ (range (fun i => F (v i)))
  refine ⟨fun i => F (v i), ?_, ?_⟩
  · intro i
    have hi : ‖v i‖ ≤ ∑ j, ‖v j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ i)
    have hlt : ‖v i‖ < M := by dsimp [M]; linarith
    have hh := mul_lt_mul_of_pos_left hlt ht
    simpa [F, Metric.mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, htr] using hh
  · have hpre : Convex ℝ (F ⁻¹' H) := by
      intro y hy z hz a b ha hb hab
      have h := (convex_convexHull ℝ (range (fun i => F (v i))))
        (show F y ∈ H from hy) (show F z ∈ H from hz) ha hb hab
      change F (a • y + b • z) ∈ H
      have he : F (a • y + b • z) = a • F y + b • F z := by
        rw [show b = 1-a by linarith only [hab]]
        dsimp [F]
        module
      rwa [he]
    have him : convexHull ℝ (range v) ⊆ F ⁻¹' H := by
      apply convexHull_min _ hpre
      rintro _ ⟨i,rfl⟩
      exact subset_convexHull ℝ _ ⟨i,rfl⟩
    let G := fun z : Space => t⁻¹ • (z-x)
    have hG : Continuous G := by dsimp [G]; fun_prop
    have hsub : G ⁻¹' interior (convexHull ℝ (range v)) ⊆ H := by
      intro z hz
      have hh := him (interior_subset (show G z ∈ interior _ from hz))
      change x + t • (t⁻¹ • (z-x)) ∈ H at hh
      simpa [smul_smul, ht.ne', add_comm x] using hh
    apply interior_maximal hsub (isOpen_interior.preimage hG)
    change t⁻¹ • (x-x) ∈ interior (convexHull ℝ (range v))
    simpa using hv

theorem finite_hull_outer_refinement {K U : Set Space}
    (hK : IsCompact K) (hc : Convex ℝ K) (ho : IsOpen U) (hKU : K ⊆ U) :
    ∃ F : Finset Space, K ⊆ interior (convexHull ℝ (F : Set Space)) ∧
      convexHull ℝ (F : Set Space) ⊆ U := by
  classical
  obtain ⟨r,hr,hball⟩ :
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∃ _i : Unit, Metric.ball x r ⊆ U := by
    apply lebesgue_number_lemma_of_metric hK (fun _ : Unit => ho)
    simpa using hKU
  let D := K + Metric.ball (0 : Space) r
  have hD : Convex ℝ D := hc.add (convex_ball _ _)
  have hDU : D ⊆ U := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨_,hh⟩ := hball x hx
    apply hh
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  choose v hv hi using fun x : K => mesh_local_tetra x.val hr
  let O := fun x : K => interior (convexHull ℝ (range (v x)))
  have hcover : K ⊆ ⋃ x : K, O x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hi ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover O (fun _ => isOpen_interior) hcover
  let F : Finset Space := s.biUnion fun x => Finset.univ.image (v x)
  have hsmall (x : K) (hx : x ∈ s) : range (v x) ⊆ (F : Set Space) := by
    rintro _ ⟨i,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨hxs,hzx⟩ := mem_iUnion.mp hx
    exact interior_mono (convexHull_mono (hsmall x hxs)) hzx
  · apply Subset.trans _ hDU
    apply convexHull_min _ hD
    intro z hz
    obtain ⟨x,_,hi'⟩ := Finset.mem_biUnion.mp (show z ∈ F from hz)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi'
    refine ⟨x.val,x.property,v x i - x.val,?_,by abel⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hv x i
```
