```lean
private theorem plank_chord_of_width
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {v : E} (hv : ‖v‖ ≤ w) :
    ∃ a ∈ Q, ∃ b ∈ Q, a - b = v := by
  classical
  let D : Set E := (fun p : E × E => p.1 - p.2) '' (Q ×ˢ Q)
  have hDk : IsCompact D := (hk.prod hk).image (continuous_fst.sub continuous_snd)
  have hDn : D.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨q - q, (q, q), ⟨hq, hq⟩, rfl⟩
  have hDc : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩ := hx
    obtain ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, rfl⟩ := hy
    refine ⟨(a • x₁ + b • y₁, a • x₂ + b • y₂),
      ⟨hc hx₁ hy₁ ha hb hab, hc hx₂ hy₂ ha hb hab⟩, ?_⟩
    change (a • x₁ + b • y₁) - (a • x₂ + b • y₂) =
      a • (x₁ - x₂) + b • (y₁ - y₂)
    module
  have hvD : v ∈ D := by
    by_contra hout
    obtain ⟨d, hd, hmin⟩ := hDk.exists_isMinOn hDn
      (show ContinuousOn (fun x : E => ‖v - x‖) D from
        (continuous_const.sub continuous_id).norm.continuousOn)
    let n := v - d
    have hn : 0 < ‖n‖ := norm_pos_iff.mpr (by
      intro he
      have hev : v = d := sub_eq_zero.mp he
      exact hout (by simpa only [hev] using hd))
    have hunit : ‖‖n‖⁻¹ • n‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
        inv_mul_cancel₀ hn.ne']
    obtain ⟨a, ha, b, hb, hs⟩ := hwidth _ hunit
    let y := a - b
    have hy : y ∈ D := ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    change w ≤ inner ℝ (‖n‖⁻¹ • n) y at hs
    rw [real_inner_smul_left] at hs
    have hs' : ‖n‖ * w ≤ inner ℝ n y := by
      calc
        _ ≤ ‖n‖ * (‖n‖⁻¹ * inner ℝ n y) := mul_le_mul_of_nonneg_left hs hn.le
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    have hip : 0 < inner ℝ n (y - d) := by
      have hv' : inner ℝ n v ≤ ‖n‖ * w :=
        (real_inner_le_norm n v).trans (mul_le_mul_of_nonneg_left hv hn.le)
      have he : inner ℝ n v - inner ℝ n d = ‖n‖ ^ 2 := by
        rw [← inner_sub_right]
        exact real_inner_self_eq_norm_sq n
      rw [inner_sub_right]
      linarith only [he, hs', hv', sq_pos_of_pos hn]
    let t := min 1 (inner ℝ n (y - d) / (‖y - d‖ ^ 2 + 1))
    have hk' : 0 < ‖y - d‖ ^ 2 + 1 := by positivity
    have ht : 0 < t := lt_min (by norm_num) (div_pos hip hk')
    have ht₁ : t ≤ 1 := min_le_left _ _
    have ht₂ : t * (‖y - d‖ ^ 2 + 1) ≤ inner ℝ n (y - d) :=
      (le_div_iff₀ hk').mp (min_le_right _ _)
    have hgap : t * ‖y - d‖ ^ 2 < 2 * inner ℝ n (y - d) := by
      linarith only [ht₂, ht, hip]
    have hp : (1 - t) • d + t • y ∈ D :=
      hDc hd hy (sub_nonneg.mpr ht₁) ht.le (by ring)
    have H : ‖v - d‖ ≤ ‖v - ((1 - t) • d + t • y)‖ := by
      first
      | exact hmin _ hp
      | exact hmin hp
      | exact (isMinOn_iff.mp hmin) _ hp
    have hid : v - ((1 - t) • d + t • y) = n - t • (y - d) := by
      dsimp only [n]
      module
    rw [hid] at H
    change ‖n‖ ≤ ‖n - t • (y - d)‖ at H
    have HH := pow_le_pow_left₀ (norm_nonneg _) H 2
    rw [norm_sub_sq_real n (t • (y - d)), norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, real_inner_smul_right] at HH
    nlinarith only [HH, mul_lt_mul_of_pos_left hgap ht]
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, he⟩ := hvD
  exact ⟨a, ha, b, hb, he⟩

private theorem plank_finite_width
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {ι : Type*} [Fintype ι] (u : ι → E) (c r : ι → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hr : ∀ i, 0 ≤ r i)
    (hcover : ∀ z ∈ Q, ∃ i, |inner ℝ (u i) z - c i| < r i) :
    w < ∑ i, 2 * r i := by
  classical
  let W := ∑ i, 2 * r i
  have hW : 0 < W := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨i, hi⟩ := hcover q hq
    have hi' : 0 < r i := (abs_nonneg _).trans_lt hi
    exact (mul_pos (by norm_num : (0 : ℝ) < 2) hi').trans_le
      (Finset.single_le_sum (f := fun j => 2 * r j)
        (fun j _ => mul_nonneg (by norm_num) (hr j)) (Finset.mem_univ i))
  by_contra! hbad
  change W ≤ w at hbad
  have hch (i : ι) : ∃ a ∈ Q, ∃ b ∈ Q, a - b = W • u i := by
    apply plank_chord_of_width hk hc hne hwidth
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hW, hu i, mul_one] using hbad
  choose a ha b hb hab using hch
  let α (i : ι) := (2 * r i) / W
  have hα : ∑ i, α i = 1 := by
    dsimp only [α]
    rw [← Finset.sum_div]
    exact div_self hW.ne'
  let start := ∑ i, α i • b i
  let z (s : Finset ι) := start + ∑ i ∈ s, (2 * r i) • u i
  have hzQ (s : Finset ι) : z s ∈ Q := by
    have hterm (i : ι) :
        α i • (if i ∈ s then a i else b i) =
          α i • b i + (if i ∈ s then (2 * r i) • u i else 0) := by
      by_cases hi : i ∈ s
      · simp only [hi, if_true]
        have hj : α i • (a i - b i) = (2 * r i) • u i := by
          rw [hab i, smul_smul]
          dsimp only [α]
          rw [div_mul_cancel₀ _ hW.ne']
        rw [← hj, smul_sub]
        abel
      · simp [hi]
    have hf : Finset.univ.filter (fun i => i ∈ s) = s := by ext j; simp
    have heq : (∑ i, α i • (if i ∈ s then a i else b i)) = z s := by
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, hf, z, start]
    rw [← heq]
    apply hc.sum_mem
    · exact fun i _ => div_nonneg (mul_nonneg (by norm_num) (hr i)) hW.le
    · exact hα
    · intro i _
      split <;> first | exact ha i | exact hb i
  have hzstep (s : Finset ι) (i : ι) (hi : i ∉ s) :
      z (insert i s) = z s + (2 * r i) • u i := by
    simp [z, Finset.sum_insert hi, hi, add_assoc, add_comm, add_left_comm]
  let V (s : Finset ι) := ‖z s‖ ^ 2 - ∑ i ∈ s, 4 * r i * c i
  have hstep (s : Finset ι) (i : ι) (hi : i ∉ s) :
      V (insert i s) = V s + 4 * r i * (inner ℝ (u i) (z s) - c i + r i) := by
    have hcomm : inner ℝ (z s) (u i) = inner ℝ (u i) (z s) := real_inner_comm _ _
    simp only [V, hzstep s i hi, Finset.sum_insert hi, norm_add_sq_real,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hr i)),
      hu i, real_inner_smul_right, hcomm]
    ring
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset ι)) V
    Finset.univ_nonempty
  obtain ⟨i, hh⟩ := hcover (z s) (hzQ s)
  have hrp : 0 < 4 * r i := mul_pos (by norm_num) ((abs_nonneg _).trans_lt hh)
  obtain ⟨hlo, hup⟩ := abs_lt.mp hh
  by_cases hi : i ∈ s
  · have hn : i ∉ s.erase i := by simp
    have H := hstep (s.erase i) i hn
    have Hz := hzstep (s.erase i) i hn
    rw [Finset.insert_erase hi] at H Hz
    have he : inner ℝ (u i) (z s) = inner ℝ (u i) (z (s.erase i)) + 2 * r i := by
      rw [Hz, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu i]
      ring
    have hl : inner ℝ (u i) (z (s.erase i)) - c i + r i < 0 := by
      linarith only [he, hup]
    linarith only [H, hmax (s.erase i) (Finset.mem_univ _), mul_neg_of_pos_of_neg hrp hl]
  · have hl : 0 < inner ℝ (u i) (z s) - c i + r i := by linarith only [hlo]
    linarith only [hstep s i hi, hmax (insert i s) (Finset.mem_univ _), mul_pos hrp hl]

theorem slice_open_interval_plank_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {ι : Type*} (u : ι → E) (lo hi : ι → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hcover : ∀ z ∈ Q, ∃ i, inner ℝ (u i) z ∈ Ioo (lo i) (hi i)) :
    ∃ F : Finset ι,
      (∀ i ∈ F, lo i < hi i) ∧
      (∀ z ∈ Q, ∃ i ∈ F, inner ℝ (u i) z ∈ Ioo (lo i) (hi i)) ∧
      w < ∑ i ∈ F, (hi i - lo i) := by
  classical
  let U (i : ι) := (fun z : E => inner ℝ (u i) z) ⁻¹' Ioo (lo i) (hi i)
  have hU (i : ι) : IsOpen (U i) := isOpen_Ioo.preimage (by fun_prop)
  have hsub : Q ⊆ ⋃ i, U i := fun z hz => Set.mem_iUnion.mpr (hcover z hz)
  obtain ⟨F, hF⟩ := hk.elim_finite_subcover U hU hsub
  let S := F.filter fun i => lo i < hi i
  have hlen (i : ι) (hiS : i ∈ S) : lo i < hi i := (Finset.mem_filter.mp hiS).2
  have hS (z : E) (hz : z ∈ Q) :
      ∃ i ∈ S, inner ℝ (u i) z ∈ Ioo (lo i) (hi i) := by
    obtain ⟨i, hfi⟩ := Set.mem_iUnion.mp (hF hz)
    obtain ⟨hiF, hx⟩ := Set.mem_iUnion.mp hfi
    have hm : inner ℝ (u i) z ∈ Ioo (lo i) (hi i) := hx
    exact ⟨i, Finset.mem_filter.mpr ⟨hiF, hm.1.trans hm.2⟩, hm⟩
  have hrad (i : ↥S) : 0 ≤ (hi i - lo i) / 2 := by
    linarith only [hlen i i.property]
  have hcov' (z : E) (hz : z ∈ Q) :
      ∃ i : ↥S, |inner ℝ (u i) z - (lo i + hi i) / 2| < (hi i - lo i) / 2 := by
    obtain ⟨i, his, hx⟩ := hS z hz
    refine ⟨⟨i, his⟩, ?_⟩
    change |inner ℝ (u i) z - (lo i + hi i) / 2| < (hi i - lo i) / 2
    exact abs_lt.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  refine ⟨S, hlen, hS, ?_⟩
  have H := plank_finite_width hk hc hne hwidth (fun i : ↥S => u i)
    (fun i => (lo i + hi i) / 2) (fun i => (hi i - lo i) / 2)
    (fun i => hu i) hrad hcov'
  have hhalf (x : ℝ) : 2 * (x / 2) = x := by ring
  simpa only [hhalf, Finset.sum_coe_sort] using H
```
