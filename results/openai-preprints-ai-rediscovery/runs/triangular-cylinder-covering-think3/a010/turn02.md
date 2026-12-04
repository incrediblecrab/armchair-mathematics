```lean
theorem simultaneous_diagonal_ellipse_selection
    (F : Set (Fin 3 → ℝ)) (hcompact : IsCompact F) (hconv : Convex ℝ F)
    (hnon : ∀ x ∈ F, ∀ i, 0 ≤ x i)
    (hinter : ∃ p ∈ F, ∀ i, 0 < p i) :
    ∃ q ∈ F, (∀ i, 0 < q i) ∧
      (∀ x ∈ F, (∑ i, x i / q i) ≤ 3) ∧
      ∀ x ∈ F, ∀ i j : Fin 3, i ≠ j →
        4 * (x i * x j) ≤ 9 * (q i * q j) := by
  classical
  obtain ⟨p, hp, hpos⟩ := hinter
  let V (x : Fin 3 → ℝ) := x 0 * x 1 * x 2
  have hcont : Continuous V := by unfold V; fun_prop
  obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn ⟨p, hp⟩ hcont.continuousOn
  have hVp : 0 < V p := mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)
  have hVq : 0 < V q := hVp.trans_le (hmax hp)
  have hqp (i : Fin 3) : 0 < q i := by
    by_contra! h
    have he : q i = 0 := le_antisymm h (hnon q hq i)
    fin_cases i
    · change q 0 = 0 at he
      simp [V, he] at hVq
    · change q 1 = 0 at he
      simp [V, he] at hVq
    · change q 2 = 0 at he
      simp [V, he] at hVq
  have htrace (x : Fin 3 → ℝ) (hx : x ∈ F) : (∑ i, x i / q i) ≤ 3 := by
    let R (t : ℝ) :=
      (x 0 - q 0) * ((1-t)*q 1 + t*x 1) * ((1-t)*q 2 + t*x 2) +
      q 0 * (x 1 - q 1) * ((1-t)*q 2 + t*x 2) + q 0*q 1*(x 2 - q 2)
    have hR : Continuous R := by unfold R; fun_prop
    have hR0 : R 0 ≤ 0 := by
      by_contra! hbad
      have hopen : IsOpen {t : ℝ | 0 < R t} := isOpen_lt continuous_const hR
      obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.mp hopen 0 hbad
      let t := min (δ/2) 1
      have ht : 0 < t := lt_min (by linarith) zero_lt_one
      have ht₁ : t ≤ 1 := min_le_right _ _
      have htδ : t ≤ δ/2 := min_le_left _ _
      have hb : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
        linarith
      have hgain := mul_pos ht (show 0 < R t from hd hb)
      have hm : V ((1-t) • q + t • x) ≤ V q :=
        hmax (hconv hq hx (sub_nonneg.mpr ht₁) ht.le (by ring))
      change ((1-t)*q 0 + t*x 0) * ((1-t)*q 1 + t*x 1) *
        ((1-t)*q 2 + t*x 2) ≤ q 0*q 1*q 2 at hm
      dsimp only [R] at hgain
      nlinarith only [hm, hgain]
    have he : ((∑ i, x i / q i) - 3) * V q = R 0 := by
      simp [V, R, Fin.sum_univ_succ] <;>
        field_simp [(hqp 0).ne', (hqp 1).ne', (hqp 2).ne'] <;> ring
    by_contra! h
    have H := mul_pos (sub_pos.mpr h) hVq
    rw [he] at H
    exact (not_lt_of_ge hR0) H
  refine ⟨q, hq, hqp, htrace, ?_⟩
  intro x hx i j hij
  let r (k : Fin 3) := x k / q k
  have hr (k : Fin 3) : 0 ≤ r k := div_nonneg (hnon x hx k) (hqp k).le
  have hs : r i + r j ≤ 3 := by
    calc
      r i + r j = ∑ k ∈ ({i,j} : Finset (Fin 3)), r k := by simp [hij]
      _ ≤ ∑ k, r k := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun k _ _ => hr k)
      _ ≤ 3 := htrace x hx
  have hmul : 4 * (r i * r j) ≤ 9 := by
    have hplus : 0 ≤ 3 + (r i + r j) := by linarith only [hr i, hr j]
    nlinarith only [sq_nonneg (r i - r j), mul_nonneg (sub_nonneg.mpr hs) hplus]
  have hcancel (k : Fin 3) : r k * q k = x k := div_mul_cancel₀ _ (hqp k).ne'
  calc
    4 * (x i * x j) = 4 * ((r i * q i) * (r j * q j)) := by rw [hcancel, hcancel]
    _ = (4 * (r i * r j)) * (q i * q j) := by ring
    _ ≤ 9 * (q i * q j) := mul_le_mul_of_nonneg_right hmul (mul_pos (hqp i) (hqp j)).le

private theorem diagonal_active_facet {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hfit : ∀ i, a i + b i ≤ 1)
    (hmax : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      (∀ i, a i*s + b i*t ≤ 1) → s*t ≤ 1) :
    ∃ i, a i + b i = 1 ∧ b i ≤ a i := by
  classical
  by_contra hno
  let gap (i : ι) := if a i + b i = 1 then b i - a i else 1 - (a i + b i)
  have hg (i : ι) : 0 < gap i := by
    dsimp only [gap]
    split_ifs with h
    · exact sub_pos.mpr (lt_of_not_ge fun H => hno ⟨i, h, H⟩)
    · exact sub_pos.mpr (lt_of_le_of_ne (hfit i) h)
  obtain ⟨δ, hδ, hδ₁, hall⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, δ ≤ gap i := by
    by_cases H : Nonempty ι
    · obtain ⟨k⟩ := H
      obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ gap ⟨k, Finset.mem_univ k⟩
      exact ⟨min 1 (gap j), lt_min zero_lt_one (hg j), min_le_left _ _,
        fun i => (min_le_right _ _).trans (hj i (Finset.mem_univ i))⟩
    · exact ⟨1, zero_lt_one, le_rfl, fun i => (H ⟨i⟩).elim⟩
  let u := δ/4
  have hu : 0 < u := by dsimp [u]; positivity
  have hus : 2*u ≤ δ := by dsimp [u]; linarith
  have hut : 0 < 1-2*u := by dsimp [u]; linarith
  have hfeas (i : ι) : a i*(1+u+2*u^2) + b i*(1-u) ≤ 1 := by
    have ha₁ : a i ≤ 1 := by linarith only [hfit i, hb i]
    have hs := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr ha₁)
    by_cases H : a i + b i = 1
    · have h : δ ≤ b i - a i := by simpa [gap, H] using hall i
      have hh := mul_nonneg hu.le (sub_nonneg.mpr (hus.trans h))
      nlinarith only [H, hh, hs]
    · have h : δ ≤ 1 - (a i + b i) := by simpa [gap, H] using hall i
      nlinarith only [h, hus, hs, mul_nonneg hu.le hut.le,
        mul_nonneg hu.le (sub_nonneg.mpr ha₁), mul_nonneg hu.le (hb i)]
  have H := hmax (1+u+2*u^2) (1-u) (by positivity) (by linarith only [hut]) hfeas
  nlinarith only [H, mul_pos (sq_pos_of_pos hu) hut]

/-- In a normalized unconditional polygon `a k * |x| + b k * |y| ≤ 1`,
maximality of the unit disk among diagonal ellipses supplies two facets.
In the first quadrant above and below the diagonal, the respective facets
bound triangles. The sum of their areas is at most one. -/
theorem diagonal_ellipse_two_sector_certificate {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hfit : ∀ i, (a i)^2 + (b i)^2 ≤ 1)
    (hmax : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      (∀ i, (a i)^2*s + (b i)^2*t ≤ 1) → s*t ≤ 1) :
    ∃ i j : ι, 0 < a i ∧ 0 < b j ∧
      1/(2*(a i*(a i+b i))) + 1/(2*(b j*(b j+a j))) ≤ 1 ∧
      ∀ x y : ℝ, (∀ k, a k*x + b k*y ≤ 1) →
        a i*(x-y) + (a i+b i)*y ≤ 1 ∧ b j*(y-x) + (b j+a j)*x ≤ 1 := by
  obtain ⟨i, hi, hbi⟩ := diagonal_active_facet (fun k => (a k)^2) (fun k => (b k)^2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hfit hmax
  obtain ⟨j, hj, haj⟩ := diagonal_active_facet (fun k => (b k)^2) (fun k => (a k)^2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun k => by simpa only [add_comm] using hfit k)
    (fun s t hs ht H => by
      simpa only [mul_comm s t] using hmax t s ht hs
        (fun k => by simpa only [add_comm] using H k))
  change (a i)^2 + (b i)^2 = 1 at hi
  change (b i)^2 ≤ (a i)^2 at hbi
  change (b j)^2 + (a j)^2 = 1 at hj
  change (a j)^2 ≤ (b j)^2 at haj
  have bound (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
      (he : p^2+q^2=1) (hle : q^2 ≤ p^2) :
      0 < p ∧ 1/(2*(p*(p+q))) ≤ 1/2 := by
    have hp' : 0 < p := lt_of_le_of_ne hp (by rintro rfl; nlinarith only [he, hle])
    have hqp : q ≤ p := by
      by_contra! H
      nlinarith only [hle, mul_pos (sub_pos.mpr H) (add_pos_of_pos_of_nonneg hp' hq)]
    have hprod : 1 ≤ p*(p+q) := by
      nlinarith only [he, mul_nonneg hq (sub_nonneg.mpr hqp)]
    exact ⟨hp', one_div_le_one_div_of_le (by norm_num) (by linarith only [hprod])⟩
  obtain ⟨hpi, hAi⟩ := bound _ _ (ha i) (hb i) hi hbi
  obtain ⟨hpj, hAj⟩ := bound _ _ (hb j) (ha j) hj haj
  refine ⟨i, j, hpi, hpj, by linarith only [hAi, hAj], ?_⟩
  intro x y h
  constructor <;> nlinarith only [h i, h j]
```
