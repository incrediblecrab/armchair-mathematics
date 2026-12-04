```lean
open scoped ENNReal
open Filter Topology

private def frameDot {k : Type*} [Field k] (x y : Fin 3 → k) : k :=
  ∑ i, x i * y i

private def frameFlip {k : Type*} [Field k] (v x : Fin 3 → k) : Fin 3 → k :=
  fun i => x i - (2 * frameDot v x / frameDot v v) * v i

private def frameCast (v : Fin 3 → ℚ) : Fin 3 → ℝ := fun i => (v i : ℝ)

private theorem frameCast_flip (v x : Fin 3 → ℚ) :
    frameCast (frameFlip v x) = frameFlip (frameCast v) (frameCast x) := by
  funext i
  simp [frameCast, frameFlip, frameDot]

private theorem frameFlip_zero (x : Fin 3 → ℝ) :
    frameFlip (fun _ => (0 : ℝ)) x = x := by
  funext i
  simp [frameFlip]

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
    simpa only [sub_self] using frameFlip_zero x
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

private theorem frameDot_limit {p q : ℕ → Fin 3 → ℝ} {a b : Fin 3 → ℝ}
    (hp : Tendsto p atTop (𝓝 a)) (hq : Tendsto q atTop (𝓝 b)) :
    Tendsto (fun n => frameDot (p n) (q n)) atTop (𝓝 (frameDot a b)) := by
  have h (i : Fin 3) : Tendsto (fun n => p n i * q n i) atTop (𝓝 (a i * b i)) :=
    (tendsto_pi_nhds.mp hp i).mul (tendsto_pi_nhds.mp hq i)
  first
  | exact tendsto_finset_sum _ fun i _ => h i
  | simpa [frameDot, Fin.sum_univ_succ, Pi.add_apply] using ((h 0).add ((h 1).add (h 2)))

private theorem frameFlip_rational_sequence (v : Fin 3 → ℝ) :
    ∃ V : ℕ → Fin 3 → ℚ, ∀ (x : ℕ → Fin 3 → ℝ) (y : Fin 3 → ℝ),
      Tendsto x atTop (𝓝 y) →
      Tendsto (fun n => frameFlip (frameCast (V n)) (x n)) atTop (𝓝 (frameFlip v y)) := by
  by_cases h : v = 0
  · subst v
    refine ⟨fun _ _ => 0, ?_⟩
    intro x y hxy
    have h0 : frameCast (fun _ => (0 : ℚ)) = (fun _ => (0 : ℝ)) := by
      funext i
      simp [frameCast]
    change Tendsto (fun n => frameFlip (frameCast (fun _ => (0 : ℚ))) (x n))
      atTop (𝓝 (frameFlip (fun _ => (0 : ℝ)) y))
    simpa only [h0, frameFlip_zero] using hxy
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
    let V (n : ℕ) (i : Fin 3) : ℚ := u i n
    let U (n : ℕ) := frameCast (V n)
    have hvu : Tendsto U atTop (𝓝 v) := tendsto_pi_nhds.mpr hu
    refine ⟨V, ?_⟩
    intro x y hxy
    have hscale : Tendsto (fun n => 2 * frameDot (U n) (x n) / frameDot (U n) (U n))
        atTop (𝓝 (2 * frameDot v y / frameDot v v)) :=
      (tendsto_const_nhds.mul (frameDot_limit hvu hxy)).div
        (frameDot_limit hvu hvu) (frameDot_ne v h)
    apply tendsto_pi_nhds.mpr
    intro i
    exact (tendsto_pi_nhds.mp hxy i).sub (hscale.mul (hu i))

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

private theorem rational_square_margin
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {m : ℕ} (F : Fin m → X → ℝ × ℝ) (hF : ∀ i, Continuous (F i))
    (B : Fin m → Set (ℝ × ℝ)) (L : Fin m → ℝ≥0∞)
    (hL : ∀ i, volume (B i) < L i)
    (hc : ∀ x ∈ K, ∃ i, F i x ∈ B i) :
    let square := fun q : (ℚ × ℚ) × ℚ =>
      Metric.ball ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ)
    ∃ (S : Fin m → Finset ((ℚ × ℚ) × ℚ)) (δ : ℝ), 0 < δ ∧
      (∀ i, volume (⋃ q ∈ S i, square q) < L i) ∧
      ∀ x ∈ K, ∃ i, ∃ q ∈ S i, Metric.ball (F i x) δ ⊆ square q := by
  classical
  intro square
  have outer (i : Fin m) :
      ∃ U : Set (ℝ × ℝ), B i ⊆ U ∧ IsOpen U ∧ volume U < L i :=
    exists_isOpen_lt_of_lt (B i) (L i) (hL i)
  choose U hBU hU hUL using outer
  have fit (i : Fin m) (y : ℝ × ℝ) (hy : y ∈ U i) :
      ∃ q : (ℚ × ℚ) × ℚ, 0 < (q.2 : ℝ) ∧
        dist y ((q.1.1 : ℝ), (q.1.2 : ℝ)) < (q.2 : ℝ) / 2 ∧ square q ⊆ U i := by
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp (hU i) y hy
    obtain ⟨r, hr, hrd⟩ := exists_rat_btwn (show (0 : ℝ) < d / 2 by positivity)
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show y.1 < y.1 + (r : ℝ)/2 by linarith)
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show y.2 < y.2 + (r : ℝ)/2 by linarith)
    let o : ℝ × ℝ := ((a : ℝ), (b : ℝ))
    have hyo : dist y o < (r : ℝ)/2 := by
      change max (dist y.1 (a : ℝ)) (dist y.2 (b : ℝ)) < _
      simp only [max_lt_iff, Real.dist_eq, abs_lt]
      constructor <;> constructor <;> linarith
    refine ⟨((a,b),r), hr, hyo, ?_⟩
    intro z hz
    apply hball
    change dist z y < d
    change dist z o < (r : ℝ) at hz
    calc
      dist z y ≤ dist z o + dist o y := dist_triangle _ _ _
      _ < d := by rw [dist_comm o y]; linarith
  let J := {p : Fin m × ((ℚ × ℚ) × ℚ) //
    0 < (p.2.2 : ℝ) ∧ square p.2 ⊆ U p.1}
  let V (j : J) : Set X := F j.val.1 ⁻¹'
    Metric.ball ((j.val.2.1.1 : ℝ), (j.val.2.1.2 : ℝ)) ((j.val.2.2 : ℝ)/2)
  have hVo (j : J) : IsOpen (V j) := Metric.isOpen_ball.preimage (hF _)
  have hKV : K ⊆ ⋃ j : J, V j := by
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    obtain ⟨q, hr, hm, hs⟩ := fit i _ (hBU i hi)
    exact Set.mem_iUnion.mpr ⟨⟨(i,q), hr, hs⟩, hm⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVo hKV
  let S (i : Fin m) : Finset ((ℚ × ℚ) × ℚ) :=
    (s.filter fun j => j.val.1 = i).image fun j => j.val.2
  have hSU (i : Fin m) : (⋃ q ∈ S i, square q) ⊆ U i := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨q, hq, hy⟩ := hy
    change q ∈ (s.filter fun j : J => j.val.1 = i).image (fun j => j.val.2) at hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have he : j.val.1 = i := (Finset.mem_filter.mp hj).2
    simpa only [he] using j.property.2 hy
  have margin (t : Finset J) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ t, δ ≤ (j.val.2.2 : ℝ)/2 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert j t hj ih =>
      obtain ⟨d, hd, ht⟩ := ih
      refine ⟨min d ((j.val.2.2 : ℝ)/2), lt_min hd (half_pos j.property.1), ?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (ht p hp)
  obtain ⟨δ, hδ, hδs⟩ := margin s
  refine ⟨S, δ, hδ, fun i => (measure_mono (hSU i)).trans_lt (hUL i), ?_⟩
  intro x hx
  have hx' := hs hx
  simp only [Set.mem_iUnion] at hx'
  obtain ⟨j, hj, hv⟩ := hx'
  have hmem : j.val.2 ∈ S j.val.1 :=
    Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩, rfl⟩
  refine ⟨j.val.1, j.val.2, hmem, ?_⟩
  let o : ℝ × ℝ := ((j.val.2.1.1 : ℝ), (j.val.2.1.2 : ℝ))
  change dist (F j.val.1 x) o < (j.val.2.2 : ℝ)/2 at hv
  intro y hy
  change dist y (F j.val.1 x) < δ at hy
  change dist y o < (j.val.2.2 : ℝ)
  calc
    dist y o ≤ dist y (F j.val.1 x) + dist (F j.val.1 x) o := dist_triangle _ _ _
    _ < _ := by linarith [hδs j hj]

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

set_option maxHeartbeats 1200000 in
theorem rational_orthonormal_polytope_square_cover
    {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K) {m : ℕ}
    (a b : Fin m → Fin 3 → ℝ)
    (ha : ∀ i, (∑ j, a i j * a i j) = 1) (hb : ∀ i, (∑ j, b i j * b i j) = 1)
    (hab : ∀ i, (∑ j, a i j * b i j) = 0)
    (B : Fin m → Set (ℝ × ℝ)) (L : Fin m → ℝ≥0∞) (hL : ∀ i, volume (B i) < L i)
    (hc : ∀ x ∈ K, ∃ i, ((∑ j, a i j * x j), (∑ j, b i j * x j)) ∈ B i) :
    ∃ (V : Finset (Fin 3 → ℚ)) (A D : Fin m → Fin 3 → ℚ)
      (S : Fin m → Finset ((ℚ × ℚ) × ℚ)),
      let Q := convexHull ℝ ((fun q : Fin 3 → ℚ => fun j => (q j : ℝ)) '' (V : Set _))
      let U := fun i : Fin m => ⋃ (q : (ℚ × ℚ) × ℚ) (_ : q ∈ S i),
        Metric.ball ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ)
      K ⊆ interior Q ∧
      (∀ i, (∑ j, (A i j : ℝ) * (A i j : ℝ)) = 1 ∧
            (∑ j, (D i j : ℝ) * (D i j : ℝ)) = 1 ∧
            (∑ j, (A i j : ℝ) * (D i j : ℝ)) = 0) ∧
      (∀ i, volume (U i) < L i) ∧
      ∀ z ∈ Q, ∃ i, ((∑ j, (A i j : ℝ) * z j), (∑ j, (D i j : ℝ) * z j)) ∈ U i := by
  classical
  let F (i : Fin m) (x : Fin 3 → ℝ) := (frameDot (a i) x, frameDot (b i) x)
  have hF (i : Fin m) : Continuous (F i) := by
    unfold F frameDot
    fun_prop
  obtain ⟨S, δ, hδ, hvol, hmargin⟩ := rational_square_margin hK F hF B L hL hc
  let size (x : Fin 3 → ℝ) : ℝ := ∑ j, |x j|
  have hsize : Continuous size := by
    unfold size
    fun_prop
  obtain ⟨R, hR⟩ := (hK.image hsize).bddAbove
  let T := max R 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε := (δ/4)/T
  have hε : 0 < ε := div_pos (by positivity) hT
  have heT : ε*T = δ/4 := div_mul_cancel₀ _ hT.ne'
  have hex (i : Fin m) := rational_orthonormal_chart_rows (a i) (b i)
    (ha i) (hb i) (hab i) hε
  choose A D hAn hDn hAD hAa hDb using hex
  obtain ⟨V, hVin, hnear⟩ := compact_convex_outer_rational_hull hK hconv
    (η := δ/12) (by positivity)
  have doterr (d t z x : Fin 3 → ℝ) (hd : frameDot d d = 1)
      (hh : ∀ j, |d j - t j| < ε) (hz : ∀ j, |z j - x j| ≤ δ/12) (hx : x ∈ K) :
      |frameDot d z - frameDot t x| < δ := by
    have hu (j : Fin 3) : |d j| ≤ 1 := by
      have H := Finset.single_le_sum (f := fun i => d i * d i)
        (fun i _ => mul_self_nonneg (d i)) (Finset.mem_univ j)
      change d j * d j ≤ frameDot d d at H
      rw [hd] at H
      nlinarith only [H, sq_abs (d j), sq_nonneg (|d j| - 1)]
    have hj (j : Fin 3) :
        |d j * z j - t j * x j| ≤ δ/12 + ε*|x j| := by
      calc
        _ = |d j * (z j - x j) + (d j - t j) * x j| := by congr 1; ring
        _ ≤ |d j * (z j - x j)| + |(d j - t j) * x j| := abs_add_le _ _
        _ = |d j| * |z j - x j| + |d j - t j| * |x j| := by rw [abs_mul, abs_mul]
        _ ≤ 1*(δ/12) + ε*|x j| := add_le_add
          (mul_le_mul (hu j) (hz j) (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_right (hh j).le (abs_nonneg _))
        _ = _ := by ring
    have hxR : size x ≤ R := hR ⟨x, hx, rfl⟩
    have hs : (∑ j, |x j|) ≤ T := hxR.trans (le_max_left _ _)
    have H : |frameDot d z - frameDot t x| ≤ 3*(δ/12) + ε*(∑ j, |x j|) := by
      calc
        _ = |∑ j, (d j * z j - t j * x j)| := by simp only [frameDot, Finset.sum_sub_distrib]
        _ ≤ ∑ j, |d j * z j - t j * x j| := by
          simpa only [Real.norm_eq_abs] using
            norm_sum_le Finset.univ (fun j : Fin 3 => d j * z j - t j * x j)
        _ ≤ ∑ j : Fin 3, (δ/12 + ε*|x j|) := Finset.sum_le_sum fun j _ => hj j
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [nsmul_eq_mul]
    linarith only [H, mul_le_mul_of_nonneg_left hs hε.le, heT, hδ]
  refine ⟨V, A, D, S, hVin, fun i => ⟨hAn i, hDn i, hAD i⟩, hvol, ?_⟩
  intro z hz
  obtain ⟨x, hx, hzx⟩ := hnear z hz
  obtain ⟨i, q, hq, hsub⟩ := hmargin x hx
  refine ⟨i, Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, hsub ?_⟩⟩⟩
  change max (dist (frameDot (frameCast (A i)) z) (frameDot (a i) x))
    (dist (frameDot (frameCast (D i)) z) (frameDot (b i) x)) < δ
  simp only [max_lt_iff, Real.dist_eq]
  exact ⟨doterr _ _ z x (hAn i) (hAa i) hzx hx, doterr _ _ z x (hDn i) (hDb i) hzx hx⟩
```
