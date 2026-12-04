```lean
theorem signature_count_projection {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (layer : Cube ι → κ)
    (f : Cube ι → ℝ) (hf : IsBoolean f) :
    ∃ N : κ → ℕ,
      (∀ h, N h ≤ (Finset.univ.filter (fun x => layer x = h)).card) ∧
      ∀ (U : Finset (Finset ι)) (K : κ → ℝ),
        (∀ x, K (layer x) = ∑ s ∈ U, character s x) →
        2 * (∑ h, (N h : ℝ) * K h) = (Fintype.card (Cube ι) : ℝ) *
          ((if ∅ ∈ U then 1 else 0) + ∑ s ∈ U, fourierCoeff f s) := by
  classical
  let N (h : κ) := (Finset.univ.filter (fun x => f x = 1 ∧ layer x = h)).card
  refine ⟨N, fun h => Finset.card_le_card ?_, ?_⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩
  intro U K hrow
  have count_sum : (∑ h, (N h : ℝ) * K h) =
      ∑ x, if f x = 1 then K (layer x) else 0 := by
    calc
      _ = ∑ h, ∑ x, if f x = 1 ∧ layer x = h then K h else 0 := by
        apply Finset.sum_congr rfl
        intro h _
        rw [← Finset.sum_filter]
        simp [N, nsmul_eq_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : f x = 1 <;> simp [hx]
  have hchar (s : Finset ι) :
      average (character s) = if (∅ : Finset ι) = s then 1 else 0 := by
    change average (fun x : Cube ι => character s x) = _
    simpa only [character, Finset.prod_empty, one_mul] using
      cut_orth (∅ : Finset ι) s
  have hconst : average (fun x => K (layer x)) = if ∅ ∈ U then 1 else 0 := by
    simp_rw [hrow]
    rw [cut_avg_sum U (fun s x => character s x)]
    simp [hchar]
  have hFourier : average (fun x => f x * K (layer x)) = ∑ s ∈ U, fourierCoeff f s := by
    simp_rw [hrow, Finset.mul_sum]
    rw [cut_avg_sum U (fun s x => f x * character s x)]
    simp only [coeffAvg (inferInstance : Fintype (Cube ι))]
  have raw (g : Cube ι → ℝ) :
      (∑ x, g x) = (Fintype.card (Cube ι) : ℝ) * average g := by
    unfold average
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [count_sum, Finset.mul_sum]
  calc
    _ = ∑ x, (K (layer x) + f x * K (layer x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rcases hf x with h | h <;> rw [h] <;> norm_num <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, raw (fun x => K (layer x)),
        raw (fun x => f x * K (layer x)), hconst, hFourier, mul_add]

theorem signature_box_cut {κ η : Type*} [Fintype κ] [Fintype η]
    (lo N hi : κ → ℝ) (row : η → κ → ℝ) (target z : η → ℝ)
    (hl : ∀ h, lo h ≤ N h) (hu : ∀ h, N h ≤ hi h)
    (he : ∀ i, ∑ h, N h * row i h = target i) :
    (∑ i, z i * target i) ≤
      ∑ h, (lo h * (∑ i, z i * row i h) +
        (hi h - lo h) * max 0 (∑ i, z i * row i h)) := by
  let t (h : κ) := ∑ i, z i * row i h
  have e : (∑ i, z i * target i) = ∑ h, N h * t h := by
    simp_rw [← he, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [t, Finset.mul_sum, mul_left_comm]
  rw [e]
  apply Finset.sum_le_sum
  intro h _
  change N h * t h ≤ lo h * t h + (hi h - lo h) * max 0 (t h)
  rcases le_total 0 (t h) with hp | hn
  · rw [max_eq_right hp]
    linarith only [mul_le_mul_of_nonneg_right (hu h) hp]
  · rw [max_eq_left hn, mul_zero, add_zero]
    exact mul_le_mul_of_nonpos_right (hl h) hn

theorem signature_mixture_cs {κ η : Type*} [Fintype κ] [Fintype η]
    (b u : κ → ℝ) (r : η → κ → ℝ) (p : η → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1)
    (hcap : ∀ a, ∑ j, r a j * (u j)^2 ≤ 1)
    (hpos : ∀ j, 0 < ∑ a, p a * r a j)
    (hcert : (∑ j, (b j)^2 / (∑ a, p a * r a j)) ≤ 1) :
    ∑ j, b j * u j ≤ 1 := by
  let q (j : κ) := ∑ a, p a * r a j
  have hcost : (∑ j, q j * (u j)^2) ≤ 1 := calc
    _ = ∑ a, p a * (∑ j, r a j * (u j)^2) := by
      simp only [q, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ a, p a * 1 := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hcap a) (hp a)
    _ = 1 := by simpa using hm
  let x (j : κ) := b j / Real.sqrt (q j)
  let y (j : κ) := Real.sqrt (q j) * u j
  have hs (j : κ) : Real.sqrt (q j) ≠ 0 := (Real.sqrt_pos.mpr (hpos j)).ne'
  have ex (j : κ) : (x j)^2 = (b j)^2 / q j := by
    change (b j / Real.sqrt (q j))^2 = _
    rw [div_pow, Real.sq_sqrt (hpos j).le]
  have ey (j : κ) : (y j)^2 = q j * (u j)^2 := by
    change (Real.sqrt (q j) * u j)^2 = _
    rw [mul_pow, Real.sq_sqrt (hpos j).le]
  have exy (j : κ) : x j * y j = b j * u j := by
    dsimp only [x,y]
    field_simp [hs j]
  have H := ac_weighted_cs (fun _ : κ => 1) x y (fun _ => zero_le_one)
  simp only [one_mul, exy, ex, ey] at H
  have hnon : 0 ≤ ∑ j, q j * (u j)^2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hpos j).le (sq_nonneg _)
  have hc : (∑ j, (b j)^2 / q j) ≤ 1 := hcert
  have hsq := H.trans (mul_le_mul hc hcost hnon zero_le_one)
  nlinarith only [hsq, sq_nonneg ((∑ j, b j * u j) - 1)]
```
