```lean
namespace MeshCertificate

theorem optimal_loss (r e ρ : ℝ) (hr : 0 < r) (he : 0 < e) (hρ : 0 < ρ) :
    (1 + Real.sqrt (e/r))^2 ≤ (1 + ρ/r) * (1 + e/ρ) := by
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

private theorem proj_sub (v x y : Space) :
    projection v (x-y) = projection v x - projection v y := by
  simp only [projection, inner_sub_right, sub_smul]
  abel

private theorem proj_smul (v x : Space) (a : ℝ) :
    projection v (a • x) = a • projection v x := by
  simp [projection, real_inner_smul_right, smul_sub, smul_smul]

private theorem proj_self (v : Space) (hv : ‖v‖ = 1) : projection v v = 0 := by
  simp [projection, hv]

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
    rw [proj_sub, proj_self v hv, sub_zero] at H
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

theorem shrink_support {K : Set Space} (hK : Convex ℝ K) {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hball : Metric.closedBall (0 : Space) r ⊆ K)
    {x y : Space} (hx : x ∈ K) (hy : ‖y‖ ≤ ρ) :
    (r/(r+ρ)) • (x+y) ∈ K := by
  have hdiv : 0 ≤ r/ρ := by positivity
  have hz : (r/ρ) • y ∈ K := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hdiv]
    calc
      _ ≤ (r/ρ)*ρ := mul_le_mul_of_nonneg_left hy hdiv
      _ = r := div_mul_cancel₀ _ hρ.ne'
  have hsum : r/(r+ρ) + ρ/(r+ρ) = 1 := by
    rw [← add_div, div_self (by positivity)]
  have H := hK hx hz (by positivity : 0 ≤ r/(r+ρ))
    (by positivity : 0 ≤ ρ/(r+ρ)) hsum
  rw [smul_smul, show ρ/(r+ρ)*(r/ρ) = r/(r+ρ) by field_simp, ← smul_add] at H
  exact H

open scoped ENNReal

theorem pixel_budget {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (s : Finset ι) (tag : ι → κ) (w : ι → ℝ≥0∞)
    (cell : κ → Set Space) (μ : Measure Space) (D : Set Space)
    (hm : ∀ j, MeasurableSet (cell j))
    (hd : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (hcap : ∀ j, (∑ i, if tag i = j then w i else 0) ≤ μ (cell j))
    (hin : ∀ i ∈ s, cell (tag i) ⊆ D) :
    (∑ i ∈ s, w i) ≤ μ D := by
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
    _ ≤ ∑ j ∈ t, μ (cell j) := by
      apply Finset.sum_le_sum
      intro j _
      refine le_trans ?_ (hcap j)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun _ _ _ => zero_le _)
    _ = μ (⋃ j ∈ t, cell j) := by
      symm
      exact?
    _ ≤ μ D := by
      apply measure_mono
      intro p hp
      obtain ⟨j, hj, hjp⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hin i hi hjp

theorem touched_pixel {ι κ : Type*} (x : ι → Space) (tag : ι → κ)
    (cell : κ → Set Space) (u v a : Space) (R δ η ρ : ℝ)
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (huv : ‖u-v‖ ≤ δ)
    (hR : ∀ i, ‖x i‖ ≤ R)
    (hcell : ∀ i, projection v (x i) ∈ cell (tag i))
    (hdiam : ∀ j, ∀ b ∈ cell j, ∀ c ∈ cell j, ‖b-c‖ ≤ η)
    (hperp : ∀ j, ∀ b ∈ cell j, inner ℝ v b = 0)
    (i : ι) (hi : ‖projection u (x i)-a‖ ≤ ρ) :
    cell (tag i) ⊆ {p | inner ℝ v p = 0 ∧ ‖p-projection v a‖ ≤ ρ+(R*δ+η)} := by
  intro p hp
  refine ⟨hperp _ p hp, ?_⟩
  have h₁ := hdiam _ p hp _ (hcell i)
  have h₂ := transport_disk u v (x i) a R δ ρ hv hu huv (hR i) hi
  have h₃ := norm_add_le (p-projection v (x i)) (projection v (x i)-projection v a)
  rw [sub_add_sub_cancel] at h₃
  linarith

end MeshCertificate
```
