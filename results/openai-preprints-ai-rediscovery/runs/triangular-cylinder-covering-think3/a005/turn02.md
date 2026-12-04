```lean
private theorem coordBox_mem_of_corner_mem
    {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)} (hC : Convex ℝ C)
    (l u y : ι → ℝ) (hlu : ∀ i, l i < u i)
    (hy : ∀ i, l i ≤ y i ∧ y i ≤ u i)
    (hv : ∀ b : ι → Bool, (fun i => if b i = true then u i else l i) ∈ C) :
    y ∈ C := by
  classical
  let V (t : Finset ι) (b : ι → Bool) : ι → ℝ :=
    fun i => if i ∈ t then y i else if b i = true then u i else l i
  have H (t : Finset ι) : ∀ b : ι → Bool, V t b ∈ C := by
    induction t using Finset.induction_on with
    | empty =>
      intro b
      simpa [V] using hv b
    | @insert j t hj ih =>
      intro b
      let k := (y j - l j) / (u j - l j)
      have hd := sub_pos.mpr (hlu j)
      have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr (hy j).1) hd.le
      have hk' : k ≤ 1 := (div_le_one hd).2 (sub_le_sub_right (hy j).2 _)
      have hmul : k * (u j - l j) = y j - l j := div_mul_cancel₀ _ hd.ne'
      let b₀ := Function.update b j false
      let b₁ := Function.update b j true
      have hc := hC (ih b₀) (ih b₁) (sub_nonneg.mpr hk') hk
        (show 1 - k + k = 1 by ring)
      have e : (1-k) • V t b₀ + k • V t b₁ = V (insert j t) b := by
        funext i
        change (1-k) * V t b₀ i + k * V t b₁ i = V (insert j t) b i
        by_cases hij : i = j
        · subst i
          simp [V, hj, b₀, b₁] <;> linarith only [hmul]
        · by_cases hi : i ∈ t <;>
            simp [V, b₀, b₁, hij, hi, Function.update_of_ne] <;> ring
      simpa only [e] using hc
  simpa [V] using H Finset.univ (fun _ => false)

theorem compact_convex_outer_rational_hull
    {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hconv : Convex ℝ K) {η : ℝ} (hη : 0 < η) :
    ∃ V : Finset (ι → ℚ),
      let P := convexHull ℝ ((fun q : ι → ℚ => fun i => (q i : ℝ)) '' (V : Set (ι → ℚ)))
      K ⊆ interior P ∧ ∀ z ∈ P, ∃ x ∈ K, ∀ i, |z i - x i| ≤ η := by
  classical
  have lower (x : K) (i : ι) :
      ∃ l : ℚ, x.val i - η < (l : ℝ) ∧ (l : ℝ) < x.val i :=
    exists_rat_btwn (sub_lt_self _ hη)
  have upper (x : K) (i : ι) :
      ∃ u : ℚ, x.val i < (u : ℝ) ∧ (u : ℝ) < x.val i + η :=
    exists_rat_btwn (lt_add_of_pos_right _ hη)
  choose lo hlo hlo' using lower
  choose hi hhi hhi' using upper
  let B (x : K) : Set (ι → ℝ) :=
    ⋂ i, {z | (lo x i : ℝ) < z i ∧ z i < (hi x i : ℝ)}
  have bo (x : K) : IsOpen (B x) := by
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  have hKB : K ⊆ ⋃ x : K, B x := by
    intro z hz
    let x : K := ⟨z, hz⟩
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iInter.mpr fun i => ⟨hlo' x i, hhi x i⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover B bo hKB
  let corner (x : K) (b : ι → Bool) (i : ι) : ℚ :=
    if b i = true then hi x i else lo x i
  let V : Finset (ι → ℚ) := s.biUnion fun x => Finset.univ.image (corner x)
  let realPt (q : ι → ℚ) : ι → ℝ := fun i => (q i : ℝ)
  let P := convexHull ℝ (realPt '' (V : Set (ι → ℚ)))
  refine ⟨V, ?_⟩
  change K ⊆ interior P ∧ ∀ z ∈ P, ∃ x ∈ K, ∀ i, |z i - x i| ≤ η
  have hcorner (x : K) (hx : x ∈ s) (b : ι → Bool) : realPt (corner x b) ∈ P := by
    apply subset_convexHull ℝ _
    refine ⟨corner x b, ?_, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
  have boxin (x : K) (hx : x ∈ s) : B x ⊆ P := by
    intro y hy
    have H (i : ι) : (lo x i : ℝ) < y i ∧ y i < (hi x i : ℝ) :=
      Set.mem_iInter.mp hy i
    apply coordBox_mem_of_corner_mem (convex_convexHull ℝ _)
      (fun i => (lo x i : ℝ)) (fun i => (hi x i : ℝ)) y
    · exact fun i => (hlo' x i).trans (hhi x i)
    · exact fun i => ⟨(H i).1.le, (H i).2.le⟩
    · intro b
      have e : realPt (corner x b) =
          fun i => if b i = true then (hi x i : ℝ) else (lo x i : ℝ) := by
        funext i
        by_cases h : b i = true <;> simp [realPt, corner, h]
      rw [← e]
      exact hcorner x hx b
  constructor
  · intro y hy
    have hh := hs hy
    simp only [Set.mem_iUnion] at hh
    obtain ⟨x, hx, hm⟩ := hh
    exact (interior_maximal (boxin x hx) (bo x)) hm
  · let T : Set (ι → ℝ) := {z | ∃ x ∈ K, ∀ i, |z i - x i| ≤ η}
    have hT : Convex ℝ T := by
      intro z hz w hw a b ha hb hab
      obtain ⟨x, hx, hzx⟩ := hz
      obtain ⟨y, hy, hwy⟩ := hw
      refine ⟨a • x + b • y, hconv hx hy ha hb hab, ?_⟩
      intro i
      change |(a*z i + b*w i) - (a*x i + b*y i)| ≤ η
      calc
        _ = |a*(z i-x i) + b*(w i-y i)| := by congr 1; ring
        _ ≤ |a*(z i-x i)| + |b*(w i-y i)| := abs_add_le _ _
        _ = a*|z i-x i| + b*|w i-y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a*η + b*η := add_le_add (mul_le_mul_of_nonneg_left (hzx i) ha)
          (mul_le_mul_of_nonneg_left (hwy i) hb)
        _ = η := by rw [← add_mul, hab, one_mul]
    have hVT : realPt '' (V : Set (ι → ℚ)) ⊆ T := by
      rintro _ ⟨q, hq, rfl⟩
      change q ∈ s.biUnion (fun x => Finset.univ.image (corner x)) at hq
      obtain ⟨x, _, hqx⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hqx
      refine ⟨x.val, x.property, ?_⟩
      intro i
      have hlu := (hlo' x i).trans (hhi x i)
      have bounds : (lo x i : ℝ) ≤ realPt (corner x b) i ∧
          realPt (corner x b) i ≤ (hi x i : ℝ) := by
        by_cases h : b i = true <;> simp [realPt, corner, h, hlu.le]
      exact abs_le.mpr ⟨by linarith [bounds.1, hlo x i], by linarith [bounds.2, hhi' x i]⟩
    exact fun _ hz => convexHull_min hVT hT hz
```
