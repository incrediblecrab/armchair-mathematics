```lean
open scoped ENNReal

noncomputable section

theorem four_real_coordinate_ball_price
    {m : ℕ} (q : ℝ) (hq : 0 ≤ q)
    (T : Fin m → (ℂ × ℂ) → ℂ × ℂ) (B : Fin m → Set ℂ)
    (hT : ∀ i, MeasurePreserving (T i)
      ((volume : Measure ℂ).prod volume) ((volume : Measure ℂ).prod volume))
    (hrad : ∀ i z, ‖(T i z).1‖^2 + ‖(T i z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2)
    (hB : ∀ i, MeasurableSet (B i))
    (hcover : ∀ z : ℂ × ℂ, ‖z.1‖^2 + ‖z.2‖^2 ≤ q →
      ∃ i, (T i z).1 ∈ B i) :
    ENNReal.ofReal (Real.pi * q) ≤ ∑ i, volume (B i) := by
  classical
  let D (t : ℝ) := {x : ℂ | ‖x‖^2 ≤ t}
  have mD (t : ℝ) : MeasurableSet (D t) := by
    apply measurableSet_le <;> fun_prop
  have disk (t : ℝ) : volume (D t) = ENNReal.ofReal (Real.pi * max t 0) := by
    by_cases ht : 0 ≤ t
    · have he : D t = Metric.closedBall (0 : ℂ) (Real.sqrt t) := by
        ext x
        rw [Metric.mem_closedBall, dist_zero_right]
        change (‖x‖^2 ≤ t) ↔ _
        constructor <;> intro H
        · exact le_of_not_gt fun hn => by
            nlinarith only [H, Real.sq_sqrt ht,
              mul_self_lt_mul_self (Real.sqrt_nonneg t) hn]
        · nlinarith only [pow_le_pow_left₀ (norm_nonneg x) H 2, Real.sq_sqrt ht]
      have hf : volume (Metric.closedBall (0 : ℂ) (Real.sqrt t)) ≠ ⊤ :=
        (isCompact_closedBall _ _).measure_lt_top.ne
      rw [he, max_eq_left ht, ← ENNReal.ofReal_toReal hf]
      congr 1
      rw [Complex.volume_closedBall]
      simp [ENNReal.toReal_mul, ENNReal.toReal_pow, Real.sq_sqrt ht,
        Real.sqrt_nonneg, mul_comm]
    · have he : D t = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact ht ((sq_nonneg ‖x‖).trans hx)
      simp [he, max_eq_right (le_of_not_ge ht)]
  let μ : Measure (ℂ × ℂ) := (volume : Measure ℂ).prod volume
  have inner_price (s : ℝ) (hs : 0 ≤ s) (hsq : s < q) :
      ENNReal.ofReal (Real.pi * s) ≤ ∑ i, volume (B i) := by
    let d := ENNReal.ofReal (Real.pi * (q-s))
    let S := {z : ℂ × ℂ | s < ‖z.1‖^2 + ‖z.2‖^2 ∧ ‖z.1‖^2 + ‖z.2‖^2 ≤ q}
    have mr : Measurable (fun z : ℂ × ℂ => ‖z.1‖^2 + ‖z.2‖^2) := by fun_prop
    have mS : MeasurableSet S :=
      (measurableSet_lt measurable_const mr).inter (measurableSet_le mr measurable_const)
    have fiber (x : ℂ) :
        volume (Prod.mk x ⁻¹' S) = ENNReal.ofReal
          (Real.pi * (max (q-‖x‖^2) 0 - max (s-‖x‖^2) 0)) := by
      have he : Prod.mk x ⁻¹' S = D (q-‖x‖^2) \ D (s-‖x‖^2) := by
        ext y
        change (s < ‖x‖^2 + ‖y‖^2 ∧ ‖x‖^2 + ‖y‖^2 ≤ q) ↔
          (‖y‖^2 ≤ q-‖x‖^2 ∧ ¬ ‖y‖^2 ≤ s-‖x‖^2)
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      have hsub : D (s-‖x‖^2) ⊆ D (q-‖x‖^2) := fun _ hy =>
        hy.trans (sub_le_sub_right hsq.le _)
      have hf : volume (D (s-‖x‖^2)) ≠ ⊤ := by rw [disk]; exact ENNReal.ofReal_ne_top
      rw [he, measure_sdiff hsub (mD _).nullMeasurableSet hf, disk, disk, mul_sub]
      symm
      apply ENNReal.ofReal_sub
      exact mul_nonneg Real.pi_pos.le (le_max_right _ _)
    have upper (x : ℂ) : volume (Prod.mk x ⁻¹' S) ≤ d := by
      rw [fiber]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      simp only [max_def]
      split_ifs <;> linarith
    have full (x : ℂ) (hx : x ∈ D s) : volume (Prod.mk x ⁻¹' S) = d := by
      change ‖x‖^2 ≤ s at hx
      rw [fiber, max_eq_left (sub_nonneg.mpr (hx.trans hsq.le)),
        max_eq_left (sub_nonneg.mpr hx)]
      dsimp only [d]
      congr 2
      ring
    have ind (C : Set ℂ) (hC : MeasurableSet C) :
        (∫⁻ x : ℂ, C.indicator (fun _ => d) x) = volume C * d := by
      rw [lintegral_indicator hC]
      simp [mul_comm]
    have lower : volume (D s) * d ≤ μ S := by
      rw [← ind _ (mD s)]
      change _ ≤ (volume.prod volume) S
      rw [Measure.prod_apply mS]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ D s
      · rw [Set.indicator_of_mem hx]
        exact (full x hx).symm.le
      · rw [Set.indicator_of_notMem hx]
        exact bot_le
    let cut (i : Fin m) := S ∩ Prod.fst ⁻¹' B i
    have mc (i : Fin m) : MeasurableSet (cut i) := mS.inter (measurable_fst (hB i))
    have cap (i : Fin m) : μ (cut i) ≤ volume (B i) * d := by
      rw [← ind _ (hB i)]
      change (volume.prod volume) (cut i) ≤ _
      rw [Measure.prod_apply (mc i)]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ B i
      · rw [Set.indicator_of_mem hx]
        exact (measure_mono (show Prod.mk x ⁻¹' cut i ⊆ Prod.mk x ⁻¹' S from
          fun _ hy => hy.1)).trans (upper x)
      · rw [Set.indicator_of_notMem hx]
        have he : Prod.mk x ⁻¹' cut i = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ hy => hx hy.2
        change volume (Prod.mk x ⁻¹' cut i) ≤ 0
        rw [he, measure_empty]
    have paid : μ S ≤ (∑ i, volume (B i)) * d := by
      calc
        μ S ≤ μ (⋃ i, T i ⁻¹' cut i) := by
          apply measure_mono
          intro z hz
          obtain ⟨i,hi⟩ := hcover z hz.2
          refine Set.mem_iUnion.mpr ⟨i, ?_, hi⟩
          change s < ‖(T i z).1‖^2 + ‖(T i z).2‖^2 ∧
            ‖(T i z).1‖^2 + ‖(T i z).2‖^2 ≤ q
          rw [hrad i z]
          exact hz
        _ ≤ ∑ i, μ (T i ⁻¹' cut i) := by
          simpa only [tsum_fintype] using
            (measure_iUnion_le (μ := μ) fun i => T i ⁻¹' cut i)
        _ ≤ ∑ i, volume (B i) * d := by
          apply Finset.sum_le_sum
          intro i _
          have he : Measure.map (T i) μ = μ := (hT i).map_eq
          rw [← Measure.map_apply (hT i).measurable (mc i), he]
          exact cap i
        _ = _ := (Finset.sum_mul ..).symm
    rw [disk, max_eq_left hs] at lower
    have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sub_pos.mpr hsq))).ne'
    have hdf : d ≠ ⊤ := ENNReal.ofReal_ne_top
    have cancel (a : ℝ≥0∞) : a * d * d⁻¹ = a := by
      rw [mul_assoc, ENNReal.mul_inv_cancel hd hdf, mul_one]
    calc
      _ = ENNReal.ofReal (Real.pi * s) * d * d⁻¹ := (cancel _).symm
      _ ≤ ((∑ i, volume (B i)) * d) * d⁻¹ :=
        mul_le_mul_of_nonneg_right (lower.trans paid) bot_le
      _ = _ := cancel _
  by_contra! hbad
  have hf : (∑ i, volume (B i)) ≠ ⊤ := ne_top_of_lt (hbad.trans_le le_top)
  let v := (∑ i, volume (B i)).toReal
  have hv : v < Real.pi * q := by
    simpa only [v, ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hq)] using
      (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).2 hbad
  have hdiv : v / Real.pi < q := (div_lt_iff₀ Real.pi_pos).2 (by linarith only [hv])
  obtain ⟨s,h₁,h₂⟩ := exists_between hdiv
  have hs : 0 ≤ s := (div_nonneg (show 0 ≤ v from ENNReal.toReal_nonneg) Real.pi_pos.le).trans h₁.le
  have H := ENNReal.toReal_mono hf (inner_price s hs h₂)
  rw [ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hs)] at H
  change Real.pi * s ≤ v at H
  linarith only [H, (div_lt_iff₀ Real.pi_pos).1 h₁]

private theorem ballLift_involution_preserves
    (T : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ) (hinv : ∀ z, T (T z) = z) :
    MeasurePreserving T ((volume : Measure ℂ).prod volume)
      ((volume : Measure ℂ).prod volume) := by
  let μ : Measure (ℂ × ℂ) := (volume : Measure ℂ).prod volume
  have hcomp : T.comp T = LinearMap.id := LinearMap.ext hinv
  have hp : T.det * T.det = 1 := by rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have he : (T.det - 1) * (T.det + 1) = 0 := by nlinarith only [hp]
  have hd : T.det = 1 ∨ T.det = -1 := by
    rcases mul_eq_zero.mp he with H | H
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hn : T.det ≠ 0 := by rcases hd with h | h <;> norm_num [h]
  change MeasurePreserving T μ μ
  haveI : μ.IsAddHaarMeasure := by dsimp only [μ]; infer_instance
  have hm := T.continuous_of_finiteDimensional.measurable
  refine ⟨hm, ?_⟩
  first
  | solve
    | rw [Measure.map_linearMap_addHaar_eq_smul_addHaar] <;>
        rcases hd with h | h <;> norm_num [h]
  | solve
    | rw [map_linearMap_addHaar_eq_smul_addHaar] <;>
        rcases hd with h | h <;> norm_num [h]
  | have H : Measure.map T μ = ENNReal.ofReal |T.det⁻¹| • μ := by exact?
    rw [H]
    rcases hd with h | h <;> norm_num [h]
  | ext s hs
    rw [Measure.map_apply hm hs]
    first
    | solve
      | rw [Measure.addHaar_preimage_linearMap] <;> rcases hd with h | h <;> norm_num [h]
    | solve
      | rw [addHaar_preimage_linearMap] <;> rcases hd with h | h <;> norm_num [h]
    | have H : μ (T ⁻¹' s) = ENNReal.ofReal |T.det⁻¹| * μ s := by exact?
      rw [H]
      rcases hd with h | h <;> norm_num [h]

private theorem ballLift_chart_price (e : ℂ → Space) (he : Isometry e) (B : Set Space) :
    volume (e ⁻¹' B) ≤ Measure.euclideanHausdorffMeasure 2 B := by
  have hd : Module.finrank ℝ ℂ = 2 := by simp
  have hv : (Measure.euclideanHausdorffMeasure 2 : Measure ℂ) = volume := by
    rw [← hd]
    exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have himg (s : Set ℂ) :
      Measure.euclideanHausdorffMeasure 2 (e '' s) =
        Measure.euclideanHausdorffMeasure 2 s := by
    first | solve_by_elim | solve | simp [Measure.euclideanHausdorffMeasure, he.hausdorffMeasure_image]
  calc
    volume (e ⁻¹' B) = Measure.euclideanHausdorffMeasure 2 (e ⁻¹' B) := by rw [hv]
    _ = Measure.euclideanHausdorffMeasure 2 (e '' (e ⁻¹' B)) := (himg _).symm
    _ ≤ _ := measure_mono (Set.image_preimage_subset e B)

private theorem ballLift_mirror (u v : Space) (huv : ‖u‖ = ‖v‖) :
    ∃ R : Space →ₗ[ℝ] Space, (∀ x, ‖R x‖ = ‖x‖) ∧
      (∀ x, R (R x) = x) ∧ R u = v := by
  by_cases h : u = v
  · exact ⟨LinearMap.id, fun _ => rfl, fun _ => rfl, h⟩
  let d := u - v
  let k := ‖d‖^2
  have hk : k ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  have hdu : 2 * inner ℝ d u = k := by
    dsimp only [k,d]
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      real_inner_comm v u, huv]
    ring
  let f (x : Space) := 2 * inner ℝ d x / k
  have fadd (x y : Space) : f (x+y) = f x + f y := by
    simp only [f, inner_add_right, mul_add, add_div]
  have fsm (a : ℝ) (x : Space) : f (a • x) = a * f x := by
    simp only [f, real_inner_smul_right]
    ring
  let R : Space →ₗ[ℝ] Space :=
    { toFun := fun x => x - f x • d
      map_add' := by intro x y; rw [fadd, add_smul]; abel
      map_smul' := by
        intro a x
        change a • x - f (a • x) • d = a • (x - f x • d)
        rw [fsm, smul_sub, smul_smul] }
  have hfR (x : Space) : f (R x) = -f x := by
    change 2 * inner ℝ d (x - f x • d) / k = -f x
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change 2 * (inner ℝ d x - f x * k) / k = -f x
    dsimp only [f]
    field_simp [hk] <;> ring
  refine ⟨R, ?_, ?_, ?_⟩
  · intro x
    have H : ‖R x‖^2 = ‖x‖^2 := by
      change ‖x - f x • d‖^2 = _
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x d,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [show ‖d‖^2 = k from rfl]
      dsimp only [f]
      field_simp [hk] <;> ring
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt H
  · intro x
    change (x - f x • d) - f (R x) • d = x
    rw [hfR, neg_smul, sub_neg_eq_add, sub_add_cancel]
  · have H : f u = 1 := (div_eq_iff hk).mpr (by simpa only [one_mul] using hdu)
    change u - f u • d = v
    rw [H, one_smul]
    dsimp only [d]
    abel

private def ballLift_xyz (p : ℂ × ℂ) : Space :=
  WithLp.toLp 2 ![p.1.re, p.1.im, p.2.re]

private def ballLift_pack (v : Space) (w : ℝ) : ℂ × ℂ :=
  (⟨v 0,v 1⟩,⟨v 2,w⟩)

private theorem ballLift_unpack (v : Space) (w : ℝ) :
    ballLift_xyz (ballLift_pack v w) = v := by
  ext i <;> fin_cases i <;> rfl

private def ballLift_turn (L : Space →ₗ[ℝ] Space) : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ where
  toFun z := ballLift_pack (L (ballLift_xyz z)) z.2.im
  map_add' x y := by
    have H : ballLift_xyz (x+y) = ballLift_xyz x + ballLift_xyz y := by
      ext i <;> fin_cases i <;> rfl
    rw [H, map_add]
    rfl
  map_smul' a x := by
    have H : ballLift_xyz (a • x) = a • ballLift_xyz x := by
      ext i <;> fin_cases i <;> rfl
    rw [H, map_smul]
    rfl

private theorem ballLift_norm3 (x : Space) :
    ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change (∑ i : Fin 3, x i * x i) = _
  simp [Fin.sum_univ_succ, sq] <;> ring

private theorem ballLift_pyth (z : ℂ × ℂ) :
    ‖z.1‖^2 + ‖z.2‖^2 = ‖ballLift_xyz z‖^2 + z.2.im^2 := by
  have h (c : ℂ) : ‖c‖^2 = c.re^2 + c.im^2 := by
    simp [Complex.sq_norm, Complex.normSq_apply, sq]
  simp only [h, ballLift_norm3]
  change _ = (z.1.re^2 + z.1.im^2 + z.2.re^2) + z.2.im^2
  ring

private theorem ballLift_plane_iso : Isometry (fun w : ℂ => ballLift_xyz (w,0)) := by
  rw [isometry_iff_dist_eq]
  intro x y
  have H : ballLift_xyz (x,0) - ballLift_xyz (y,0) = ballLift_xyz (x-y,0) := by
    ext i <;> fin_cases i <;> first | rfl | simp [ballLift_xyz]
  simp only [dist_eq_norm, H]
  have J := ballLift_pyth ((x-y),(0 : ℂ))
  have J' : ‖ballLift_xyz (x-y,0)‖^2 = ‖x-y‖^2 := by simpa using J.symm
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt J'

/-- The four-dimensional shell price descends to the specified three-dimensional
cylinders, with no density, direction, or coordinate-frame hypothesis. -/
theorem cylinder_ball_disk_price (o : Space) (q : ℝ) (hq : 0 ≤ q)
    {m : ℕ} (c : Fin m → Cylinder) (hc : Covers {x | ‖x-o‖^2 ≤ q} c) :
    Real.pi * q ≤ totalArea c := by
  classical
  let v := ballLift_xyz (0,1)
  have hv : ‖v‖ = 1 := by
    have H := ballLift_norm3 v
    change ‖v‖^2 = (0:ℝ)^2 + 0^2 + 1^2 at H
    nlinarith only [H, norm_nonneg v]
  have vert (w : Space) : inner ℝ v w = w 2 := by
    first
    | change (∑ j : Fin 3, w j * v j) = w 2
      simp [Fin.sum_univ_succ, v, ballLift_xyz]
    | change (∑ j : Fin 3, v j * w j) = w 2
      simp [Fin.sum_univ_succ, v, ballLift_xyz]
  choose L hnorm hinv haxis using fun i : Fin m =>
    ballLift_mirror (c i).axis v ((c i).unit_axis.trans hv.symm)
  let T (i : Fin m) := ballLift_turn (L i)
  have hT (i : Fin m) : MeasurePreserving (T i)
      ((volume : Measure ℂ).prod volume) ((volume : Measure ℂ).prod volume) := by
    apply ballLift_involution_preserves
    intro z
    change ballLift_pack (L i (ballLift_xyz (ballLift_pack (L i (ballLift_xyz z)) _)))
      z.2.im = z
    rw [ballLift_unpack, hinv]
    rfl
  have hrad (i : Fin m) (z : ℂ × ℂ) :
      ‖(T i z).1‖^2 + ‖(T i z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := by
    rw [ballLift_pyth, ballLift_pyth]
    change ‖ballLift_xyz (ballLift_pack (L i (ballLift_xyz z)) _)‖^2 + z.2.im^2 = _
    rw [ballLift_unpack, hnorm]
  let xy (x : Space) : ℂ := ⟨x 0, x 1⟩
  let e (i : Fin m) (w : ℂ) := L i (ballLift_xyz (w + xy (L i o),0))
  have iso (i : Fin m) : Isometry (e i) := by
    have hL : Isometry (L i) := by
      rw [isometry_iff_dist_eq]
      intro x y
      simp only [dist_eq_norm, ← map_sub, hnorm]
    have hs : Isometry (fun w : ℂ => w + xy (L i o)) := by
      rw [isometry_iff_dist_eq]
      intro x y
      simp
    exact hL.comp (ballLift_plane_iso.comp hs)
  let B (i : Fin m) := e i ⁻¹' (c i).base
  have hB (i : Fin m) : MeasurableSet (B i) := (iso i).continuous.measurable (c i).measurable
  have cov (z : ℂ × ℂ) (hz : ‖z.1‖^2 + ‖z.2‖^2 ≤ q) :
      ∃ i, (T i z).1 ∈ B i := by
    have hmem : o + ballLift_xyz z ∈ {x | ‖x-o‖^2 ≤ q} := by
      change ‖o + ballLift_xyz z - o‖^2 ≤ q
      rw [add_sub_cancel_left]
      linarith only [hz, ballLift_pyth z, sq_nonneg z.2.im]
    obtain ⟨i,b,hb,r,he⟩ := hc _ hmem
    have H := congrArg (L i) he
    simp only [map_add, map_smul, haxis] at H
    have hcoord (j : Fin 3) : (L i o) j + (L i (ballLift_xyz z)) j =
        (L i b) j + r * v j := congrArg (fun w : Space => w j) H
    have hz0 := hcoord 0
    have hz1 := hcoord 1
    change _ = (L i b) 0 + r * 0 at hz0
    change _ = (L i b) 1 + r * 0 at hz1
    have hb2 : (L i b) 2 = 0 := by
      have J := norm_add_sq_real (L i (c i).axis) (L i b)
      rw [← map_add, hnorm, hnorm, hnorm, haxis, vert] at J
      linarith only [J, norm_add_sq_real (c i).axis b, (c i).perpendicular b hb]
    have heq : L i b = ballLift_xyz ((T i z).1 + xy (L i o),0) := by
      ext j
      fin_cases j
      · change (L i b) 0 = (L i (ballLift_xyz z)) 0 + (L i o) 0
        linarith only [hz0]
      · change (L i b) 1 = (L i (ballLift_xyz z)) 1 + (L i o) 1
        linarith only [hz1]
      · exact hb2
    refine ⟨i, ?_⟩
    change L i (ballLift_xyz ((T i z).1 + xy (L i o),0)) ∈ (c i).base
    rwa [← heq, hinv]
  have H := four_real_coordinate_ball_price q hq (fun i => T i) B hT hrad hB cov
  have J : ENNReal.ofReal (Real.pi * q) ≤ ENNReal.ofReal (totalArea c) := by
    unfold totalArea
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    refine H.trans (Finset.sum_le_sum fun i _ => ?_)
    unfold area
    rw [ENNReal.ofReal_toReal (c i).finite_area]
    exact ballLift_chart_price _ (iso i) _
  have hn : 0 ≤ totalArea c := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  simpa only [ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hq),
    ENNReal.toReal_ofReal hn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top J

end
```
