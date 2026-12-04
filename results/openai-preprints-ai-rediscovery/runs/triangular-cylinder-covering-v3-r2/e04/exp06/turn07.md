```lean
namespace MeshCertificate

open scoped ENNReal

private theorem proj_sub (v x y : Space) :
    projection v (x-y) = projection v x - projection v y := by
  simp only [projection, inner_sub_right, sub_smul]
  abel

private theorem proj_smul (v x : Space) (a : ℝ) :
    projection v (a • x) = a • projection v x := by
  simp [projection, real_inner_smul_right, smul_sub, smul_smul]

theorem proj_contract (v x : Space) (hv : ‖v‖ = 1) :
    ‖projection v x‖ ≤ ‖x‖ := by
  have hx : ‖projection v x‖^2 = ‖x‖^2 - (inner ℝ v x)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [projection, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm x v, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
    ring
  nlinarith [sq_nonneg (inner ℝ v x), norm_nonneg x, norm_nonneg (projection v x)]

theorem transport_disk (u v x a : Space) (R δ ρ : ℝ)
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (huv : ‖u-v‖ ≤ δ)
    (hx : ‖x‖ ≤ R) (ha : ‖projection u x-a‖ ≤ ρ) :
    ‖projection v x - projection v a‖ ≤ ρ + R*δ := by
  have hd : ‖projection v u‖ ≤ δ := by
    have H := proj_contract v (u-v) hv
    rw [proj_sub, show projection v v = 0 by simp [projection, hv], sub_zero] at H
    exact H.trans huv
  have hc : |inner ℝ u x| ≤ R := by
    have H := abs_real_inner_le_norm u x
    rw [hu, one_mul] at H
    exact H.trans hx
  have hid : projection v x - projection v a =
      projection v (projection u x-a) + (inner ℝ u x) • projection v u := by
    rw [proj_sub, show projection u x = x - (inner ℝ u x) • u from rfl,
      proj_sub, proj_smul]
    abel
  rw [hid]
  calc
    _ ≤ ‖projection v (projection u x-a)‖ + ‖(inner ℝ u x) • projection v u‖ :=
      norm_add_le _ _
    _ ≤ ρ + R*δ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add ((proj_contract _ _ hv).trans ha)
        (mul_le_mul hc hd (norm_nonneg _) ((abs_nonneg _).trans hc))

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure MeshView {ι : Type*} [Fintype ι] (x : ι → Space) (w : ι → ℝ≥0∞) (η : ℝ) where
  axis : Space
  unit_axis : ‖axis‖ = 1
  coord : Space → Plane
  short : ∀ a b, ‖coord a - coord b‖ ≤ ‖a-b‖
  n : ℕ
  cell : Fin n → Set Plane
  tag : ι → Fin n
  measurable : ∀ j, MeasurableSet (cell j)
  disjoint : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  diameter : ∀ j, ∀ b ∈ cell j, ∀ c ∈ cell j, ‖b-c‖ ≤ η
  located : ∀ i, coord (projection axis (x i)) ∈ cell (tag i)
  budget : ∀ j, (∑ i, if tag i = j then w i else 0) ≤ volume (cell j)

private theorem pixel_budget {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (s : Finset ι) (tag : ι → κ) (w : ι → ℝ≥0∞)
    (cell : κ → Set Plane) (D : Set Plane)
    (hm : ∀ j, MeasurableSet (cell j))
    (hd : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (hcap : ∀ j, (∑ i, if tag i = j then w i else 0) ≤ volume (cell j))
    (hin : ∀ i ∈ s, cell (tag i) ⊆ D) :
    (∑ i ∈ s, w i) ≤ volume D := by
  classical
  let t := s.image tag
  have hdis : (↑t : Set κ).PairwiseDisjoint cell := by
    intro i _ j _ hij
    exact hd i j hij
  have hmeas : ∀ j ∈ t, MeasurableSet (cell j) := fun j _ => hm j
  calc
    (∑ i ∈ s, w i) = ∑ j ∈ t, ∑ i ∈ s, if tag i = j then w i else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have ht : tag i ∈ t := Finset.mem_image_of_mem tag hi
      simp [ht]
    _ ≤ ∑ j ∈ t, volume (cell j) := by
      apply Finset.sum_le_sum
      intro j _
      refine le_trans ?_ (hcap j)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun _ _ _ => bot_le)
    _ = volume (⋃ j ∈ t, cell j) := (measure_biUnion_finset hdis hmeas).symm
    _ ≤ volume D := by
      apply measure_mono
      intro p hp
      obtain ⟨j, hj, hjp⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hin i hi hjp

theorem net_disk_cap {ι : Type*} [Fintype ι] (x : ι → Space) (w : ι → ℝ≥0∞)
    {R δ η ρ : ℝ} (hR : ∀ i, ‖x i‖ ≤ R) {d : ℕ} (V : Fin d → MeshView x w η)
    (hnet : ∀ u : Space, ‖u‖ = 1 → ∃ j, ‖u-(V j).axis‖ ≤ δ)
    (u : Space) (hu : ‖u‖=1) (p : Space) :
    (∑ i, if ‖projection u (x i)-p‖ ≤ ρ then w i else 0) ≤
      ENNReal.ofReal (ρ+(R*δ+η))^2 * ENNReal.ofReal Real.pi := by
  classical
  obtain ⟨j, hj⟩ := hnet u hu
  let v := V j
  let s := Finset.univ.filter (fun i => ‖projection u (x i)-p‖ ≤ ρ)
  let a := v.coord (projection v.axis p)
  let D := Metric.closedBall a (ρ+(R*δ+η))
  have hin (i : ι) (hi : i ∈ s) : v.cell (v.tag i) ⊆ D := by
    intro z hz
    have h₁ := v.diameter _ z hz _ (v.located i)
    have h₂ := (v.short (projection v.axis (x i)) (projection v.axis p)).trans
      (transport_disk u v.axis (x i) p R δ ρ v.unit_axis hu hj (hR i)
        (Finset.mem_filter.mp hi).2)
    have h₃ := norm_add_le (z-v.coord (projection v.axis (x i)))
      (v.coord (projection v.axis (x i))-v.coord (projection v.axis p))
    rw [sub_add_sub_cancel] at h₃
    change dist z (v.coord (projection v.axis p)) ≤ _
    rw [dist_eq_norm]
    linarith
  have h := pixel_budget s v.tag w v.cell D v.measurable v.disjoint v.budget hin
  simpa only [s, Finset.sum_filter, D, EuclideanSpace.volume_closedBall_fin_two] using h

theorem weighted_overlap {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (B : Set α) (A : ι → Set α) (hA : ∀ i, MeasurableSet (A i))
    (w : ι → ℝ≥0∞) (H : ℝ≥0∞)
    (h : ∀ p, (∑ i, (A i).indicator (fun _ => w i) p) ≤ H) :
    (∑ i, w i * μ (B ∩ A i)) ≤ H * μ B := by
  classical
  let f (i : ι) := (A i).indicator (fun _ => w i)
  have hf (i : ι) : Measurable (f i) := measurable_const.indicator (hA i)
  have heq (i : ι) : (∫⁻ p, f i p ∂μ.restrict B) = w i * μ (B ∩ A i) := by
    simp [f, lintegral_indicator (hA i), Measure.restrict_apply (hA i), inter_comm]
  calc
    (∑ i, w i * μ (B ∩ A i)) = ∑ i, ∫⁻ p, f i p ∂μ.restrict B := by simp only [heq]
    _ = ∫⁻ p, ∑ i, f i p ∂μ.restrict B := by
      symm
      exact lintegral_finsetSum _ (fun i _ => hf i)
    _ ≤ ∫⁻ _, H ∂μ.restrict B := lintegral_mono h
    _ = H * μ B := by simp

def DiskKernel : Prop :=
  ∀ (y : Space) (t : ℝ), 0 < t → ∃ ν : Measure Space,
    1 ≤ ν (Metric.closedBall y t) ∧
    ∀ c : Cylinder, ENNReal.ofReal (Real.pi*t^2) * ν c.carrier ≤
      Measure.euclideanHausdorffMeasure 2 (c.base ∩ Metric.closedBall (projection c.axis y) t)

theorem shrink_ball {K : Set Space} (hK : Convex ℝ K) {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hball : Metric.closedBall (0 : Space) r ⊆ K)
    {x : Space} (hx : x ∈ K) :
    Metric.closedBall ((r/(r+ρ)) • x) ((r/(r+ρ))*ρ) ⊆ K := by
  let a := r/(r+ρ)
  let b := ρ/(r+ρ)
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a+b=1 := by dsimp [a,b]; rw [← add_div, div_self (by positivity)]
  have he : a*ρ = b*r := by dsimp [a,b]; ring
  intro z hz
  change dist z (a • x) ≤ a*ρ at hz
  rw [dist_eq_norm, he] at hz
  have hz' : b⁻¹ • (z-a • x) ∈ K := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hb)]
    calc
      _ ≤ b⁻¹*(b*r) := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hb.le)
      _ = r := by rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  have H := hK hx hz' ha.le hb.le hab
  rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul] at H
  simpa only [add_sub_cancel] using H

theorem scaled_disk_iff {a ρ : ℝ} (ha : 0 < a) (u x p : Space) :
    p ∈ Metric.closedBall (projection u (a • x)) (a*ρ) ↔
      ‖projection u x-a⁻¹ • p‖ ≤ ρ := by
  have he := proj_smul u x a
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, he]
  have he' : a • projection u x-p = a • (projection u x-a⁻¹ • p) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  rw [he', norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  exact ⟨fun h => le_of_not_gt (fun h' => (not_lt_of_ge h) (mul_lt_mul_of_pos_left h' ha)),
    fun h => mul_le_mul_of_nonneg_left h ha.le⟩

theorem smoothed_cover {ι : Type*} [Fintype ι] (kernel : DiskKernel)
    {K : Set Space} (hK : Convex ℝ K) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hball : Metric.closedBall (0 : Space) r ⊆ K)
    (x : ι → Space) (hx : ∀ i, x i ∈ K) (w : ι → ℝ≥0∞) (H : ℝ≥0∞)
    (hcap : ∀ u : Space, ‖u‖=1 → ∀ p : Space,
      (∑ i, if ‖projection u (x i)-p‖ ≤ ρ then w i else 0) ≤ H)
    {m : ℕ} (c : Fin m → Cylinder) (hc : Covers K c) :
    ENNReal.ofReal (Real.pi*((r/(r+ρ))*ρ)^2) * ∑ i, w i ≤
      H * ∑ j, Measure.euclideanHausdorffMeasure 2 (c j).base := by
  classical
  let a := r/(r+ρ)
  have ha : 0 < a := by dsimp [a]; positivity
  let t := a*ρ
  have ht : 0 < t := mul_pos ha hρ
  let Q := ENNReal.ofReal (Real.pi*t^2)
  let μ : Measure Space := Measure.euclideanHausdorffMeasure 2
  let D (j : Fin m) (i : ι) := Metric.closedBall (projection (c j).axis (a • x i)) t
  choose ν hm hk using fun i => kernel (a • x i) t ht
  have hone (i : ι) : 1 ≤ ∑ j, ν i (c j).carrier := by
    have incl : Metric.closedBall (a • x i) t ⊆ ⋃ j, (c j).carrier := by
      intro z hz
      exact Set.mem_iUnion.mpr (hc z (shrink_ball hK hr hρ hball (hx i) hz))
    exact (hm i).trans ((measure_mono incl).trans (measure_iUnion_fintype_le _ _))
  have hover (j : Fin m) (p : Space) :
      (∑ i, (D j i).indicator (fun _ => w i) p) ≤ H := by
    convert hcap (c j).axis (c j).unit_axis (a⁻¹ • p) using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Set.indicator_apply, D, t, scaled_disk_iff ha]
  change Q * ∑ i, w i ≤ H * ∑ j, μ (c j).base
  calc
    Q * ∑ i, w i = ∑ i, w i * (Q * 1) := by
      simp only [mul_one, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ ≤ ∑ i, w i * (Q * ∑ j, ν i (c j).carrier) := by
      exact Finset.sum_le_sum (fun i _ => by gcongr; exact hone i)
    _ = ∑ j, ∑ i, w i * (Q * ν i (c j).carrier) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ j, ∑ i, w i * μ ((c j).base ∩ D j i) := by
      gcongr with j hj i hi
      exact hk i (c j)
    _ ≤ ∑ j, H * μ (c j).base := Finset.sum_le_sum (fun j _ =>
      weighted_overlap μ (c j).base (D j) (fun _ => Metric.isClosed_closedBall.measurableSet)
        w H (hover j))
    _ = H * ∑ j, μ (c j).base := (Finset.mul_sum ..).symm

theorem optimal_loss (r e ρ : ℝ) (hr : 0 < r) (he : 0 < e) (hρ : 0 < ρ) :
    (1+Real.sqrt (e/r))^2 ≤ (1+ρ/r)*(1+e/ρ) := by
  let t := Real.sqrt (e/r)
  have ht : t^2 = e/r := Real.sq_sqrt (by positivity)
  have ht' : r*t^2 = e := by rw [ht]; field_simp
  change (1+t)^2 ≤ _
  rw [← ht']
  field_simp [hr.ne', hρ.ne']
  nlinarith [sq_nonneg (ρ-r*t)]

theorem corrected_mass (M r e : ℝ) (hr : 0 < r) (he : 0 < e) :
    let ρ := Real.sqrt (r*e)
    M * (r/(r+ρ))^2 * (ρ/(ρ+e))^2 = M/(1+Real.sqrt (e/r))^4 := by
  let t := Real.sqrt (e/r)
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos he hr)
  have ht' : r*t^2 = e := by
    dsimp [t]
    rw [Real.sq_sqrt (div_nonneg he.le hr.le)]
    field_simp
  have hs : Real.sqrt (r*e) = r*t := by
    rw [show r*e = (r*t)^2 by rw [← ht']; ring,
      Real.sqrt_sq (mul_nonneg hr.le ht.le)]
  change M * (r/(r+Real.sqrt (r*e)))^2 *
    (Real.sqrt (r*e)/(Real.sqrt (r*e)+e))^2 = M/(1+t)^4
  rw [hs, ← ht']
  field_simp

private theorem sum_ofReal {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ENNReal.ofReal (∑ i ∈ s, w i) = ∑ i ∈ s, ENNReal.ofReal (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj, ENNReal.ofReal_add (hw j) (Finset.sum_nonneg
      (fun i (_ : i ∈ s) => hw i)), ih]

theorem mesh_cover_cost {ι : Type*} [Fintype ι] (kernel : DiskKernel)
    {K : Set Space} (hK : Convex ℝ K) {r R δ η : ℝ} (hr : 0 < r)
    (he : 0 < R*δ+η) (hball : Metric.closedBall (0 : Space) r ⊆ K)
    (x : ι → Space) (hx : ∀ i, x i ∈ K) (hR : ∀ i, ‖x i‖ ≤ R)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {d : ℕ} (V : Fin d → MeshView x (fun i => ENNReal.ofReal (w i)) η)
    (hnet : ∀ u : Space, ‖u‖ = 1 → ∃ j, ‖u-(V j).axis‖ ≤ δ)
    {m : ℕ} (c : Fin m → Cylinder) (hc : Covers K c) :
    (∑ i, w i) / (1+Real.sqrt ((R*δ+η)/r))^4 ≤ totalArea c := by
  let e := R*δ+η
  have he' : 0 < e := he
  let ρ := Real.sqrt (r*e)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (mul_pos hr he')
  have hpos : 0 ≤ ρ+e := (add_pos hρ he').le
  have hsum : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw i)
  have htot : 0 ≤ totalArea c :=
    Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hareas : ENNReal.ofReal (totalArea c) =
      ∑ j, Measure.euclideanHausdorffMeasure 2 (c j).base := by
    let A (j : Fin m) := Measure.euclideanHausdorffMeasure 2 (c j).base
    change ENNReal.ofReal (∑ j, (A j).toReal) = ∑ j, A j
    calc
      _ = ∑ j, ENNReal.ofReal (A j).toReal :=
        sum_ofReal Finset.univ (fun j : Fin m => (A j).toReal)
          (fun _ => ENNReal.toReal_nonneg)
      _ = ∑ j, A j := Finset.sum_congr rfl
        (fun j _ => ENNReal.ofReal_toReal (c j).finite_area)
  have hb : ENNReal.ofReal (Real.pi*((r/(r+ρ))*ρ)^2) * ENNReal.ofReal (∑ i, w i) ≤
      ENNReal.ofReal (ρ+e)^2 * ENNReal.ofReal Real.pi * ENNReal.ofReal (totalArea c) := by
    rw [sum_ofReal _ w hw, hareas]
    exact smoothed_cover kernel hK hr hρ hball x hx _ _
      (net_disk_cap x _ hR V hnet) c hc
  have hreal := ENNReal.toReal_mono (by finiteness) hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hpos,
    ENNReal.toReal_ofReal Real.pi_pos.le, ENNReal.toReal_ofReal htot,
    ENNReal.toReal_ofReal hsum, ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (sq_nonneg _))]
    at hreal
  have hcst : ((r/(r+ρ))*ρ)^2 * (∑ i, w i) ≤ (ρ+e)^2 * totalArea c := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h Real.pi_pos
    linarith only [hh, hreal]
  calc
    _ = (∑ i, w i) * (r/(r+ρ))^2 * (ρ/(ρ+e))^2 := (corrected_mass _ _ _ hr he').symm
    _ = ((r/(r+ρ))*ρ)^2 * (∑ i, w i) / (ρ+e)^2 := by rw [div_pow ρ]; ring
    _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos (add_pos hρ he'))).mpr (by linarith only [hcst])

structure CenteredMesh (K : Set Space) where
  n : ℕ
  x : Fin n → Space
  hx : ∀ i, x i ∈ K
  R : ℝ
  δ : ℝ
  η : ℝ
  hR : ∀ i, ‖x i‖ ≤ R
  he : 0 < R*δ+η
  w : Fin n → ℝ
  hw : ∀ i, 0 ≤ w i
  d : ℕ
  views : Fin d → MeshView x (fun i => ENNReal.ofReal (w i)) η
  net : ∀ u : Space, ‖u‖ = 1 → ∃ j, ‖u-(views j).axis‖ ≤ δ

theorem half_of_approaching_meshes (kernel : DiskKernel)
    {K : Set Space} (hK : Convex ℝ K) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : Space) r ⊆ K)
    (hmesh : ∀ t : ℝ, t < minShadowArea K / 2 → ∃ b : CenteredMesh K,
      t ≤ (∑ i, b.w i) / (1+Real.sqrt ((b.R*b.δ+b.η)/r))^4)
    {m : ℕ} (c : Fin m → Cylinder) (hc : Covers K c) :
    minShadowArea K / 2 ≤ totalArea c := by
  by_contra! h
  let t := (totalArea c + minShadowArea K / 2) / 2
  have ht : t < minShadowArea K / 2 := by dsimp [t]; linarith
  obtain ⟨b, hb⟩ := hmesh t ht
  have hbound := mesh_cover_cost kernel hK hr b.he hball b.x b.hx b.hR b.w b.hw
    b.views b.net c hc
  have ht' : t ≤ totalArea c := hb.trans hbound
  dsimp [t] at ht'
  linarith

end MeshCertificate
```
