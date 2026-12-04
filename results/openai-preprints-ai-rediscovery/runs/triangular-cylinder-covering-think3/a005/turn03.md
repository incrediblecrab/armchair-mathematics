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
        · by_cases hi : i ∈ t <;> cases hb : b i <;>
            simp [V, b₀, b₁, hij, hi, Function.update_of_ne, hb] <;> ring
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
    have he : Continuous (fun z : ι → ℝ => z i) := continuous_apply i
    have hl : IsOpen {z : ι → ℝ | (lo x i : ℝ) < z i} := isOpen_lt continuous_const he
    have hu : IsOpen {z : ι → ℝ | z i < (hi x i : ℝ)} := isOpen_lt he continuous_const
    exact hl.inter hu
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

open Filter Topology

private def frameDot {k : Type*} [Field k] (x y : Fin 3 → k) : k :=
  ∑ i, x i * y i

private def frameFlip {k : Type*} [Field k] (v x : Fin 3 → k) : Fin 3 → k :=
  fun i => x i - (2 * frameDot v x / frameDot v v) * v i

private def frameCast (v : Fin 3 → ℚ) : Fin 3 → ℝ := fun i => (v i : ℝ)

private theorem frameCast_flip (v x : Fin 3 → ℚ) :
    frameCast (frameFlip v x) = frameFlip (frameCast v) (frameCast x) := by
  funext i
  simp [frameCast, frameFlip, frameDot] <;> push_cast <;> rfl

private theorem frameDot_ne (v : Fin 3 → ℝ) (hv : v ≠ 0) : frameDot v v ≠ 0 := by
  intro H
  apply hv
  funext i
  have hi := Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  change v i * v i ≤ frameDot v v at hi
  rw [H] at hi
  rcases mul_eq_zero.mp (le_antisymm hi (mul_self_nonneg _)) with h | h <;> exact h

private theorem frameFlip_pres (v x y : Fin 3 → ℝ) :
    frameDot (frameFlip v x) (frameFlip v y) = frameDot x y := by
  by_cases h : v = 0
  · subst v
    simp [frameFlip, frameDot]
  · have hd := frameDot_ne v h
    have H (s t : ℝ) :
        frameDot (fun i => x i - s * v i) (fun i => y i - t * v i) =
          frameDot x y - s * frameDot v y - t * frameDot v x + s*t*frameDot v v := by
      simp [frameDot, Fin.sum_univ_succ]
      ring
    unfold frameFlip
    rw [H]
    field_simp [hd] <;> ring

private theorem frameFlip_target (x y : Fin 3 → ℝ)
    (hx : frameDot x x = 1) (hy : frameDot y y = 1) :
    frameFlip (fun i => x i - y i) x = y := by
  by_cases h : x = y
  · subst y
    simp [frameFlip, frameDot]
  · let v : Fin 3 → ℝ := fun i => x i - y i
    have hv : v ≠ 0 := by
      intro h0
      apply h
      funext i
      exact sub_eq_zero.mp (show x i - y i = 0 from congrFun h0 i)
    have hd := frameDot_ne v hv
    have H : 2 * frameDot v x = frameDot v v := by
      simp [v, frameDot, Fin.sum_univ_succ] at hx hy ⊢
      nlinarith only [hx, hy]
    have hr : 2 * frameDot v x / frameDot v v = 1 :=
      (div_eq_iff hd).2 (by simpa only [one_mul] using H)
    funext i
    change x i - (2 * frameDot v x / frameDot v v) * (x i - y i) = y i
    rw [hr, one_mul]
    ring

private theorem frameFlip_rational_sequence (v : Fin 3 → ℝ) :
    ∃ V : ℕ → Fin 3 → ℚ, ∀ (x : ℕ → Fin 3 → ℝ) (y : Fin 3 → ℝ),
      Tendsto x atTop (𝓝 y) →
      Tendsto (fun n => frameFlip (frameCast (V n)) (x n)) atTop (𝓝 (frameFlip v y)) := by
  by_cases h : v = 0
  · subst v
    refine ⟨fun _ _ => 0, ?_⟩
    intro x y hxy
    simpa [frameFlip, frameDot, frameCast] using hxy
  · have seq (i : Fin 3) : ∃ u : ℕ → ℚ, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (v i)) := by
      first
      | exact Rat.denseRange_cast.exists_seq_tendsto (v i)
      | have hd : DenseRange (fun q : ℚ => (q : ℝ)) := by exact?
        exact hd.exists_seq_tendsto (v i)
      | have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          first | exact tendsto_one_div_add_atTop_nhds_zero_nat | exact?
        have H (n : ℕ) : ∃ q : ℚ, v i < (q : ℝ) ∧ (q : ℝ) < v i + 1/((n:ℝ)+1) :=
          exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
        choose q hq hq' using H
        refine ⟨q, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
          (fun n => (hq n).le) (fun n => (hq' n).le)⟩
        simpa using (tendsto_const_nhds (x := v i)).add hz
    choose u hu using seq
    refine ⟨fun n i => u i n, ?_⟩
    intro x y hxy
    have hvu : Tendsto (fun n => frameCast (fun i => u i n)) atTop (𝓝 v) :=
      tendsto_pi_nhds.mpr hu
    have hc : ContinuousAt
        (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => frameFlip p.1 p.2) (v,y) := by
      have hd := frameDot_ne v h
      unfold frameFlip frameDot
      fun_prop (disch := exact hd)
    exact hc.tendsto.comp (hvu.prodMk_nhds hxy)

theorem rational_orthonormal_chart_rows
    (a b : Fin 3 → ℝ) (ha : ∑ i, a i * a i = 1)
    (hb : ∑ i, b i * b i = 1) (hab : ∑ i, a i * b i = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : Fin 3 → ℚ,
      (∑ i, (A i : ℝ) * (A i : ℝ)) = 1 ∧
      (∑ i, (B i : ℝ) * (B i : ℝ)) = 1 ∧
      (∑ i, (A i : ℝ) * (B i : ℝ)) = 0 ∧
      (∀ i, |(A i : ℝ) - a i| < ε) ∧ (∀ i, |(B i : ℝ) - b i| < ε) := by
  let e : Fin 3 → ℚ := ![1,0,0]
  let f : Fin 3 → ℚ := ![0,1,0]
  have he : frameDot (frameCast e) (frameCast e) = 1 := by
    norm_num [frameDot, frameCast, e, Fin.sum_univ_succ]
  have hf : frameDot (frameCast f) (frameCast f) = 1 := by
    norm_num [frameDot, frameCast, f, Fin.sum_univ_succ]
  have hef : frameDot (frameCast e) (frameCast f) = 0 := by
    norm_num [frameDot, frameCast, e, f, Fin.sum_univ_succ]
  have hfe : frameDot (frameCast f) (frameCast e) = 0 := by
    norm_num [frameDot, frameCast, e, f, Fin.sum_univ_succ]
  let v : Fin 3 → ℝ := fun i => frameCast e i - a i
  let g := frameFlip v (frameCast f)
  let w : Fin 3 → ℝ := fun i => g i - b i
  have hva : frameFlip v (frameCast e) = a := frameFlip_target _ _ he ha
  have hg : frameDot g g = 1 := (frameFlip_pres _ _ _).trans hf
  have hwb : frameFlip w g = b := frameFlip_target _ _ hg hb
  have hga : frameDot g a = 0 := by
    have H := frameFlip_pres v (frameCast f) (frameCast e)
    rw [hva] at H
    exact H.trans hfe
  have hba : frameDot b a = 0 := by
    calc
      _ = frameDot a b := Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = 0 := hab
  have hwa₀ : frameDot w a = 0 := by
    change (∑ i, (g i - b i) * a i) = 0
    simp only [sub_mul, Finset.sum_sub_distrib]
    change frameDot g a - frameDot b a = 0
    rw [hga, hba, sub_zero]
  have hwa : frameFlip w (frameFlip v (frameCast e)) = a := by
    rw [hva]
    funext i
    simp [frameFlip, hwa₀]
  obtain ⟨V, hV⟩ := frameFlip_rational_sequence v
  obtain ⟨W, hW⟩ := frameFlip_rational_sequence w
  let A (n : ℕ) := frameFlip (W n) (frameFlip (V n) e)
  let B (n : ℕ) := frameFlip (W n) (frameFlip (V n) f)
  have tA : Tendsto (fun n => frameCast (A n)) atTop (𝓝 a) := by
    simpa only [A, frameCast_flip, hwa] using
      hW _ _ (hV (fun _ => frameCast e) _ tendsto_const_nhds)
  have tB : Tendsto (fun n => frameCast (B n)) atTop (𝓝 b) := by
    have hh : frameFlip w (frameFlip v (frameCast f)) = b := hwb
    simpa only [B, frameCast_flip, hh] using
      hW _ _ (hV (fun _ => frameCast f) _ tendsto_const_nhds)
  have close (S : ℕ → Fin 3 → ℚ) (s : Fin 3 → ℝ)
      (hS : Tendsto (fun n => frameCast (S n)) atTop (𝓝 s)) :
      ∀ᶠ n in atTop, ∀ i, |(S n i : ℝ) - s i| < ε := by
    apply Filter.eventually_all.mpr
    intro i
    simpa only [Real.dist_eq, frameCast] using
      (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hS i) ε hε)
  obtain ⟨n, hnA, hnB⟩ := ((close A a tA).and (close B b tB)).exists
  refine ⟨A n, B n, ?_, ?_, ?_, hnA, hnB⟩
  · change frameDot (frameCast (A n)) (frameCast (A n)) = 1
    simpa only [A, frameCast_flip, frameFlip_pres] using he
  · change frameDot (frameCast (B n)) (frameCast (B n)) = 1
    simpa only [B, frameCast_flip, frameFlip_pres] using hf
  · change frameDot (frameCast (A n)) (frameCast (B n)) = 0
    simpa only [A, B, frameCast_flip, frameFlip_pres] using hef
```
