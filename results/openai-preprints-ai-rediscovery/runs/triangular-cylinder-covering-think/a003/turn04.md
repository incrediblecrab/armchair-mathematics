```lean
open scoped ENNReal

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
    have H : ‖v - d‖ ≤ ‖v - ((1 - t) • d + t • y)‖ := hmin hp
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
      · simp only [hi, ite_true]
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
    simp [z, Finset.sum_insert hi, add_assoc, add_comm]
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
  rw [← Finset.sum_coe_sort]
  simpa only [hhalf] using H

private theorem plank_open_offset_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {ι : Type*} [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (B : ι → Set ℝ) (hB : ∀ i, IsOpen (B i))
    (hcover : ∀ z ∈ Q, ∃ i, inner ℝ (u i) z ∈ B i) :
    ENNReal.ofReal w ≤ ∑ i, volume (B i) := by
  classical
  let I (p : ι × ℝ × ℝ) := Ioo p.2.1 p.2.2
  let ok (F : Finset (ι × ℝ × ℝ)) :=
    (∀ p ∈ F, I p ⊆ B p.1) ∧
    (∀ z ∈ Q, ∃ p ∈ F, inner ℝ (u p.1) z ∈ I p)
  let N (n : ℕ) := ∃ F : Finset (ι × ℝ × ℝ), F.card = n ∧ ok F
  have hN : ∃ n, N n := by
    let T := {p : ι × ℝ × ℝ // I p ⊆ B p.1}
    have hcov (z : E) (hz : z ∈ Q) :
        ∃ p : T, inner ℝ (u p.val.1) z ∈ I p.val := by
      obtain ⟨i, hi⟩ := hcover z hz
      let t := inner ℝ (u i) z
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hB i) t hi
      refine ⟨⟨(i, t-δ, t+δ), ?_⟩, ?_⟩
      · intro x hx
        change t-δ < x ∧ x < t+δ at hx
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
      · change t-δ < t ∧ t < t+δ
        constructor <;> linarith only [hδ]
    obtain ⟨S, _, hS, _⟩ := slice_open_interval_plank_bound hk hc hne hwidth
      (fun p : T => u p.val.1) (fun p => p.val.2.1) (fun p => p.val.2.2)
      (fun p => hu p.val.1) hcov
    refine ⟨_, S.image Subtype.val, rfl, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact q.property
    · intro z hz
      obtain ⟨p, hp, hx⟩ := hS z hz
      exact ⟨p.val, Finset.mem_image_of_mem _ hp, hx⟩
  obtain ⟨F, hcard, hF⟩ := Nat.find_spec hN
  have hsep (p : ι × ℝ × ℝ) (hp : p ∈ F) (q : ι × ℝ × ℝ) (hq : q ∈ F)
      (he : p.1 = q.1) (hne' : p ≠ q) : Disjoint (I p) (I q) := by
    rw [Set.disjoint_left]
    intro y hyp hyq
    let r : ι × ℝ × ℝ := (p.1, min p.2.1 q.2.1, max p.2.2 q.2.2)
    have huv : I r ⊆ I p ∪ I q := by
      intro x hx
      change min p.2.1 q.2.1 < x ∧ x < max p.2.2 q.2.2 at hx
      rcases le_total x y with h | h
      · rcases min_lt_iff.mp hx.1 with hl | hl
        · exact Or.inl ⟨hl, h.trans_lt hyp.2⟩
        · exact Or.inr ⟨hl, h.trans_lt hyq.2⟩
      · rcases lt_max_iff.mp hx.2 with hh | hh
        · exact Or.inl ⟨hyp.1.trans_le h, hh⟩
        · exact Or.inr ⟨hyq.1.trans_le h, hh⟩
    have hrB : I r ⊆ B p.1 := by
      intro x hx
      rcases huv hx with h | h
      · exact hF.1 p hp h
      · rw [he]
        exact hF.1 q hq h
    have hpr : I p ⊆ I r := fun _ hx =>
      ⟨(min_le_left _ _).trans_lt hx.1, hx.2.trans_le (le_max_left _ _)⟩
    have hqr : I q ⊆ I r := fun _ hx =>
      ⟨(min_le_right _ _).trans_lt hx.1, hx.2.trans_le (le_max_right _ _)⟩
    let G := insert r ((F.erase p).erase q)
    have hG : ok G := by
      constructor
      · intro s hs
        rcases Finset.mem_insert.mp hs with h | h
        · subst s
          exact hrB
        · exact hF.1 s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      · intro z hz
        obtain ⟨s, hs, hzs⟩ := hF.2 z hz
        by_cases hp' : s = p
        · subst s
          exact ⟨r, by simp [G], hpr hzs⟩
        by_cases hq' : s = q
        · subst s
          refine ⟨r, by simp [G], hqr ?_⟩
          change inner ℝ (u p.1) z ∈ I q
          rwa [he]
        exact ⟨s, by simp [G, hp', hq', hs], hzs⟩
    have hmin : Nat.find hN ≤ G.card :=
      Nat.find_min' hN (show N G.card from ⟨G, rfl, hG⟩)
    have hqp : q ∈ F.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne', hq⟩
    have hc₁ := Finset.card_erase_add_one hp
    have hc₂ := Finset.card_erase_add_one hqp
    have hc₃ : G.card ≤ ((F.erase p).erase q).card + 1 := Finset.card_insert_le _ _
    omega
  have hcovF (z : E) (hz : z ∈ Q) : ∃ p : ↥F, inner ℝ (u p.val.1) z ∈ I p.val := by
    obtain ⟨p, hp, hx⟩ := hF.2 z hz
    exact ⟨⟨p, hp⟩, hx⟩
  obtain ⟨S, hlen, _, hsum⟩ := slice_open_interval_plank_bound hk hc hne hwidth
    (fun p : ↥F => u p.val.1) (fun p => p.val.2.1) (fun p => p.val.2.2)
    (fun p => hu p.val.1) hcovF
  let C (i : ι) (p : ↥F) := if p.val.1 = i then I p.val else ∅
  have hcost (i : ι) : ∑ p : ↥F, volume (C i p) ≤ volume (B i) := by
    have hd : Pairwise (fun p q : ↥F => Disjoint (C i p) (C i q)) := by
      intro p q hpq
      by_cases hp : p.val.1 = i <;> by_cases hq : q.val.1 = i
      · simpa only [C, if_pos hp, if_pos hq] using
          hsep p.val p.property q.val q.property (hp.trans hq.symm)
            (fun h => hpq (Subtype.ext h))
      all_goals simp [C, hp, hq]
    have hm (p : ↥F) : MeasurableSet (C i p) := by
      by_cases h : p.val.1 = i <;> simp [C, h, I, measurableSet_Ioo]
    calc
      _ = volume (⋃ p : ↥F, C i p) := by rw [measure_iUnion hd hm, tsum_fintype]
      _ ≤ _ := by
        apply measure_mono
        apply Set.iUnion_subset
        intro p
        by_cases h : p.val.1 = i
        · simpa [C, h] using hF.1 p.val p.property
        · simp [C, h]
  calc
    ENNReal.ofReal w ≤ ENNReal.ofReal (∑ p ∈ S, (p.val.2.2 - p.val.2.1)) :=
      ENNReal.ofReal_le_ofReal hsum.le
    _ = ∑ p ∈ S, volume (I p.val) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun p hp => sub_nonneg.mpr (hlen p hp).le]
      simp only [I, Real.volume_Ioo]
    _ ≤ ∑ p : ↥F, volume (I p.val) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)
    _ = ∑ p : ↥F, ∑ i : ι, volume (C i p) := by
      apply Finset.sum_congr rfl
      intro p _
      simp [C, apply_ite]
    _ = ∑ i : ι, ∑ p : ↥F, volume (C i p) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => hcost i

theorem slice_measurable_offset_plank_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {ι : Type*} [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (B : ι → Set ℝ) (hB : ∀ i, MeasurableSet (B i)) (hf : ∀ i, volume (B i) ≠ ⊤)
    (hcover : ∀ z ∈ Q, ∃ i, inner ℝ (u i) z ∈ B i) :
    w ≤ ∑ i, (volume (B i)).toReal := by
  classical
  let b (i : ι) := (volume (B i)).toReal
  let s := ∑ i, b i
  let k : ℝ := Fintype.card ι
  have hb (i : ι) : 0 ≤ b i := ENNReal.toReal_nonneg
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => hb i
  change w ≤ s
  by_contra! h
  let ε := (w - s) / (k + 1)
  have hk₀ : 0 ≤ k := by dsimp [k]; positivity
  have hk₁ : 0 < k + 1 := by linarith only [hk₀]
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hk₁
  have he : ε * (k + 1) = w - s := div_mul_cancel₀ _ hk₁.ne'
  have hv (i : ι) : volume (B i) < ENNReal.ofReal (b i + ε) := by
    apply lt_of_le_of_ne
    · calc
        volume (B i) = ENNReal.ofReal (b i) := (ENNReal.ofReal_toReal (hf i)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith only [hε])
    · intro hh
      have ht := congrArg ENNReal.toReal hh
      rw [ENNReal.toReal_ofReal (add_nonneg (hb i) hε.le)] at ht
      change b i = b i + ε at ht
      linarith only [ht, hε]
  have hreg (i : ι) : ∃ O : Set ℝ, B i ⊆ O ∧ IsOpen O ∧
      volume O < ENNReal.ofReal (b i + ε) :=
    Measure.OuterRegular.outerRegular (hB i) _ (hv i)
  choose O hsub ho hlt using hreg
  have hprice : ENNReal.ofReal w ≤ ENNReal.ofReal (∑ i, (b i + ε)) := by
    calc
      ENNReal.ofReal w ≤ ∑ i, volume (O i) := by
        apply plank_open_offset_bound hk hc hne hwidth u hu O ho
        intro z hz
        obtain ⟨i, hi⟩ := hcover z hz
        exact ⟨i, hsub i hi⟩
      _ ≤ ∑ i, ENNReal.ofReal (b i + ε) := Finset.sum_le_sum fun i _ => (hlt i).le
      _ = _ := by rw [ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg (hb i) hε.le]
  have ht := ENNReal.toReal_mono (by simp) hprice
  rw [ENNReal.toReal_ofReal (hs.trans h.le), ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun i _ => add_nonneg (hb i) hε.le)] at ht
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  change w ≤ s + k * ε at ht
  nlinarith only [ht, he, hε]

private theorem plank_offset_ennreal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {ι : Type*} [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (B : ι → Set ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hcover : ∀ z ∈ Q, ∃ i, inner ℝ (u i) z ∈ B i) :
    ENNReal.ofReal w ≤ ∑ i, volume (B i) := by
  classical
  by_cases hf : ∀ i, volume (B i) ≠ ⊤
  · calc
      ENNReal.ofReal w ≤ ENNReal.ofReal (∑ i, (volume (B i)).toReal) :=
        ENNReal.ofReal_le_ofReal
          (slice_measurable_offset_plank_bound hk hc hne hwidth u hu B hB hf hcover)
      _ = ∑ i, ENNReal.ofReal (volume (B i)).toReal :=
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)
      _ = ∑ i, volume (B i) :=
        Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hf i)
  · push_neg at hf
    obtain ⟨i, hi⟩ := hf
    have H := Finset.single_le_sum (f := fun j => volume (B j))
      (s := Finset.univ) (fun _ _ => bot_le) (Finset.mem_univ i)
    rw [hi] at H
    exact le_top.trans H

private theorem plank_tent_mass (w : ℝ) (hw : 0 ≤ w) :
    ENNReal.ofReal w =
      ∫⁻ t : ℝ in Icc (-1) 1, ENNReal.ofReal ((1 - |t|) * w) := by
  let f (t : ℝ) := (1 - |t|) * w
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hl : (∫ t : ℝ in (-1)..0, f t) = ∫ t : ℝ in (-1)..0, (1+t^1)*w := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at ht
    simp [f, abs_of_nonpos ht.2]
  have hr : (∫ t : ℝ in 0..1, f t) = ∫ t : ℝ in 0..1, (1-t^1)*w := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    simp [f, abs_of_nonneg ht.1]
  have hmass : (∫ t : ℝ in Icc (-1) 1, f t) = w := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0)
        (hf.intervalIntegrable 0 1), hl, hr]
    simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
      [intervalIntegral.integral_mul_const, intervalIntegral.integral_add,
       intervalIntegral.integral_sub, intervalIntegral.integral_const, smul_eq_mul, integral_pow]
      <;> norm_num <;> ring
  calc
    _ = ENNReal.ofReal (∫ t : ℝ in Icc (-1) 1, f t) := congrArg ENNReal.ofReal hmass.symm
    _ = _ := by
      apply ofReal_integral_eq_lintegral_ofReal hf.continuousOn.integrableOn_Icc
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (s := Icc (-1 : ℝ) 1) measurableSet_Icc] with t ht
      exact mul_nonneg (sub_nonneg.mpr (abs_le.mpr ht)) hw

theorem coplanar_midsection_price
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set (ℝ × E)} (hK : Convex ℝ K)
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    (hmid : ∀ x ∈ Q, ((0 : ℝ), x) ∈ K)
    {p q : E} (hbot : ((-1 : ℝ), p) ∈ K) (htop : ((1 : ℝ), q) ∈ K)
    {w : ℝ} (hw : 0 ≤ w) (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {ι : Type*} [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (B : ι → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    (hcover : ∀ z ∈ K, ∃ i, (z.1, inner ℝ (u i) z.2) ∈ B i) :
    ENNReal.ofReal w ≤ ∑ i, (volume.prod volume) (B i) := by
  classical
  let F (i : ι) (t : ℝ) := volume (Prod.mk t ⁻¹' B i)
  have haux (s d : ℝ) (e : E) (he : (d,e) ∈ K) (hs : 0 ≤ s) (hs' : s ≤ 1) :
      ENNReal.ofReal ((1-s)*w) ≤ ∑ i, F i (s*d) := by
    let T (x : E) := (1-s) • x + s • e
    have hT : Continuous T := by dsimp [T]; fun_prop
    have hconv : Convex ℝ (T '' Q) := by
      intro x hx y hy a b ha hb hab
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      refine ⟨a • x + b • y, hc hx hy ha hb hab, ?_⟩
      calc
        T (a • x + b • y) = (1-s) • (a • x + b • y) + (a+b) • (s • e) := by
          rw [hab, one_smul]
        _ = _ := by dsimp [T]; module
    have hspan (n : E) (hn : ‖n‖ = 1) :
        ∃ a ∈ T '' Q, ∃ b ∈ T '' Q, (1-s)*w ≤ inner ℝ n (a-b) := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hwidth n hn
      refine ⟨T x, ⟨x, hx, rfl⟩, T y, ⟨y, hy, rfl⟩, ?_⟩
      have hd : T x - T y = (1-s) • (x-y) := by dsimp [T]; module
      rw [hd, real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hs')
    apply plank_offset_ennreal (hk.image hT) hconv (hne.image T) hspan u hu
      (fun i => Prod.mk (s*d) ⁻¹' B i)
      (fun i => (hB i).preimage (measurable_const.prodMk measurable_id))
    rintro _ ⟨x, hx, rfl⟩
    have hp := hK (hmid x hx) he (sub_nonneg.mpr hs') hs (show 1-s+s=1 by ring)
    have hpair : (1-s) • ((0 : ℝ), x) + s • (d,e) = (s*d, T x) :=
      Prod.ext (by change (1-s)*0+s*d = s*d; ring) rfl
    rw [hpair] at hp
    exact hcover _ hp
  have hFm (i : ι) : Measurable (F i) := measurable_measure_prodMk_left (hB i)
  have hFint (S : Finset ι) :
      (∫⁻ t : ℝ, ∑ i ∈ S, F i t) = ∑ i ∈ S, ∫⁻ t : ℝ, F i t := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      rw [lintegral_add_left (hFm j), ih]
  calc
    ENNReal.ofReal w = _ := plank_tent_mass w hw
    _ ≤ ∫⁻ t : ℝ in Icc (-1) 1, ∑ i, F i t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (s := Icc (-1 : ℝ) 1) measurableSet_Icc] with t ht
      by_cases h : 0 ≤ t
      · simpa only [abs_of_nonneg h, mul_one] using haux t 1 q htop h ht.2
      · have ht' : t ≤ 0 := (lt_of_not_ge h).le
        have hle : -t ≤ 1 := by linarith only [ht.1]
        simpa only [abs_of_nonpos ht', mul_neg_one, neg_neg] using
          haux (-t) (-1) p hbot (neg_nonneg.mpr ht') hle
    _ ≤ ∫⁻ t : ℝ, ∑ i, F i t := lintegral_mono' Measure.restrict_le_self (le_refl _)
    _ = ∑ i, ∫⁻ t : ℝ, F i t := hFint Finset.univ
    _ = _ := Finset.sum_congr rfl fun i _ => (Measure.prod_apply (hB i)).symm

private theorem plank_compact_fiber {X : Type*} [TopologicalSpace X]
    {K : Set (ℝ × X)} (hk : IsCompact K) (t : ℝ) :
    IsCompact (Prod.mk t ⁻¹' K) := by
  have heq : Prod.mk t ⁻¹' K = Prod.snd '' (K ∩ {z | z.1 = t}) := by
    ext x
    constructor
    · intro hx
      exact ⟨(t,x), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨⟨s,x⟩, ⟨hx, hs⟩, rfl⟩
      change s = t at hs
      subst s
      exact hx
  rw [heq]
  exact (hk.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

private theorem plank_fiber_nonempty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × E)} (hc : Convex ℝ K) {p q : E}
    (hp : ((-1 : ℝ),p) ∈ K) (hq : ((1 : ℝ),q) ∈ K)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : (Prod.mk t ⁻¹' K).Nonempty := by
  let s := (1+t)/2
  have hs : 0 ≤ s := by dsimp [s]; linarith only [ht.1]
  have hs' : 0 ≤ 1-s := by dsimp [s]; linarith only [ht.2]
  have H := hc hp hq hs' hs (show 1-s+s=1 by ring)
  refine ⟨(1-s) • p + s • q, ?_⟩
  have he : (1-s) • ((-1:ℝ),p) + s • ((1:ℝ),q) = (t, (1-s) • p + s • q) :=
    Prod.ext (by change (1-s)*(-1)+s*1 = t; dsimp [s]; ring) rfl
  rwa [he] at H

private theorem plank_shadow_midwidth_upper
    {J : Set (ℝ × ℝ)} (hk : IsCompact J) (hc : Convex ℝ J)
    (hband : ∀ z ∈ J, z.1 ∈ Icc (-1 : ℝ) 1)
    {p q : ℝ} (hp : ((-1:ℝ),p) ∈ J) (hq : ((1:ℝ),q) ∈ J)
    {w : ℝ} (hwidth : ∀ b a : ℝ, ((0:ℝ),b) ∈ J → ((0:ℝ),a) ∈ J → b-a ≤ w) :
    (volume.prod volume) J ≤ ENNReal.ofReal (2*w) := by
  let D (t : ℝ) := Prod.mk t ⁻¹' J
  let F (t : ℝ) := volume (D t)
  have hFm : Measurable F := measurable_measure_prodMk_left hk.isClosed.measurableSet
  have hspan (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      ∃ a ∈ D t, ∃ b ∈ D t, a ≤ b ∧ F t ≤ ENNReal.ofReal (b-a) := by
    have hne := plank_fiber_nonempty hc hp hq ht
    have hcont : ContinuousOn (fun x : ℝ => x) (D t) := continuous_id.continuousOn
    obtain ⟨a, ha, hl⟩ := (plank_compact_fiber hk t).exists_isMinOn hne hcont
    obtain ⟨b, hb, hu⟩ := (plank_compact_fiber hk t).exists_isMaxOn hne hcont
    refine ⟨a, ha, b, hb, hl hb, ?_⟩
    rw [← Real.volume_Icc]
    exact measure_mono fun x hx => ⟨hl hx, hu hx⟩
  have hmid (t x y : ℝ) (hx : x ∈ D t) (hy : y ∈ D (-t)) :
      ((0:ℝ),(x+y)/2) ∈ J := by
    change (t,x) ∈ J at hx
    change (-t,y) ∈ J at hy
    have H := hc hx hy (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num : (1/2:ℝ)+1/2=1)
    have he : (1/2:ℝ) • (t,x) + (1/2:ℝ) • (-t,y) = (0,(x+y)/2) :=
      Prod.ext (by change 1/2*t+1/2*(-t) = 0; ring)
        (by change 1/2*x+1/2*y = (x+y)/2; ring)
    rwa [he] at H
  have hnegmem {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : -t ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hpair (t : ℝ) : F t + F (-t) ≤
      (Icc (-1:ℝ) 1).indicator (fun _ => ENNReal.ofReal (2*w)) t := by
    by_cases ht : t ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem ht]
      obtain ⟨a,ha,b,hb,hab,hs⟩ := hspan t ht
      obtain ⟨c,hc',d,hd,hcd,hs'⟩ := hspan (-t) (hnegmem ht)
      have H := hwidth _ _ (hmid t b d hb hd) (hmid t a c ha hc')
      calc
        _ ≤ _ := add_le_add hs hs'
        _ = ENNReal.ofReal ((b-a)+(d-c)) :=
          (ENNReal.ofReal_add (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith only [H])
    · have hnot : -t ∉ Icc (-1:ℝ) 1 := fun hh => ht (by simpa using hnegmem hh)
      have hzero (s : ℝ) (hs : s ∉ Icc (-1:ℝ) 1) : D s = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun x hx => hs (hband (s,x) hx)
      simp [F, hzero t ht, hzero (-t) hnot, ht]
  have hneg : (∫⁻ t : ℝ, F (-t)) = ∫⁻ t : ℝ, F t := by
    first
    | exact lintegral_neg_eq_self F
    | exact lintegral_neg_eq_self (μ := volume) F
    | exact (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hFm
    | exact (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hFm.aemeasurable
    | exact?
  let M := (volume.prod volume) J
  have hmass : (∫⁻ t : ℝ, F t) = M := (Measure.prod_apply hk.isClosed.measurableSet).symm
  have hlen : (volume : Measure ℝ) (Icc (-1:ℝ) 1) = 2 := by norm_num [Real.volume_Icc]
  have H : M+M ≤ ENNReal.ofReal (2*w) * 2 := by
    calc
      M+M = ∫⁻ t : ℝ, F t + F (-t) := by rw [lintegral_add_left hFm, hneg, hmass]
      _ ≤ _ := lintegral_mono hpair
      _ = _ := by
        simp only [lintegral_indicator measurableSet_Icc, lintegral_const,
          Measure.restrict_apply_univ, hlen]
  have hinv : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  calc
    M = (2 : ℝ≥0∞)⁻¹ * (M+M) := by rw [← two_mul, ← mul_assoc, hinv, one_mul]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2*w) * 2) := mul_le_mul_left' H _
    _ = _ := by rw [mul_comm (ENNReal.ofReal (2*w)) 2, ← mul_assoc, hinv, one_mul]

theorem coplanar_chart_half_shadow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set (ℝ × E)} (hk : IsCompact K) (hc : Convex ℝ K)
    (hband : ∀ z ∈ K, z.1 ∈ Icc (-1 : ℝ) 1)
    {p q : E} (hp : ((-1 : ℝ),p) ∈ K) (hq : ((1 : ℝ),q) ∈ K)
    {A : ℝ} (hA : 0 ≤ A)
    (hshadow : ∀ n : E, ‖n‖ = 1 → ENNReal.ofReal A ≤
      (volume.prod volume) ((fun z : ℝ × E => (z.1, inner ℝ n z.2)) '' K))
    {ι : Type*} [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (B : ι → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    (hcover : ∀ z ∈ K, ∃ i, (z.1, inner ℝ (u i) z.2) ∈ B i) :
    ENNReal.ofReal (A/2) ≤ ∑ i, (volume.prod volume) (B i) := by
  let Q : Set E := Prod.mk (0:ℝ) ⁻¹' K
  have hkQ : IsCompact Q := plank_compact_fiber hk 0
  have hnQ : Q.Nonempty := plank_fiber_nonempty hc hp hq (by norm_num [Set.mem_Icc])
  have hcQ : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    change ((0:ℝ),x) ∈ K at hx
    change ((0:ℝ),y) ∈ K at hy
    have H := hc hx hy ha hb hab
    have he : a • ((0:ℝ),x) + b • ((0:ℝ),y) = (0,a • x + b • y) :=
      Prod.ext (by change a*0+b*0 = 0; ring) rfl
    rwa [he] at H
  apply coplanar_midsection_price hc hkQ hcQ hnQ (fun _ hx => hx) hp hq
    (div_nonneg hA (by norm_num)) _ u hu B hB hcover
  intro n hn
  let L (z : ℝ × E) := (z.1, inner ℝ n z.2)
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hcv : Convex ℝ (L '' K) := by
    intro x hx y hy a b ha hb hab
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    refine ⟨a • x + b • y, hc hx hy ha hb hab, Prod.ext rfl ?_⟩
    change inner ℝ n (a • x.2 + b • y.2) = a * inner ℝ n x.2 + b * inner ℝ n y.2
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hcont : ContinuousOn (fun x : E => inner ℝ n x) Q := by fun_prop
  obtain ⟨a,ha,hmax⟩ := hkQ.exists_isMaxOn hnQ hcont
  obtain ⟨b,hb,hmin⟩ := hkQ.exists_isMinOn hnQ hcont
  have hmid (x y : ℝ) (hx : ((0:ℝ),x) ∈ L '' K) (hy : ((0:ℝ),y) ∈ L '' K) :
      x-y ≤ inner ℝ n a - inner ℝ n b := by
    obtain ⟨⟨s,X⟩, hX, eX⟩ := hx
    obtain ⟨⟨t,Y⟩, hY, eY⟩ := hy
    have hs : s = 0 := congrArg Prod.fst eX
    have ht : t = 0 := congrArg Prod.fst eY
    have ex : inner ℝ n X = x := congrArg Prod.snd eX
    have ey : inner ℝ n Y = y := congrArg Prod.snd eY
    subst s
    subst t
    rw [← ex, ← ey]
    exact sub_le_sub (hmax (show X ∈ Q from hX)) (hmin (show Y ∈ Q from hY))
  have H := plank_shadow_midwidth_upper (hk.image hL) hcv
    (by rintro _ ⟨z,hz,rfl⟩; exact hband z hz)
    (p := inner ℝ n p) (q := inner ℝ n q) ⟨(-1,p),hp,rfl⟩ ⟨(1,q),hq,rfl⟩ hmid
  have H' := ENNReal.toReal_mono (by simp) ((hshadow n hn).trans H)
  have hdiff : 0 ≤ inner ℝ n a - inner ℝ n b := sub_nonneg.mpr (hmin ha)
  rw [ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hdiff)] at H'
  refine ⟨a, ha, b, hb, ?_⟩
  rw [inner_sub_right]
  linarith only [H']
```
