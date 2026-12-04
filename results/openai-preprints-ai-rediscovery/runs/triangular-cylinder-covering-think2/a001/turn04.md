```lean
namespace CoplanarMidsection

private theorem open_planks
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hc : IsCompact Q) (hv : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hw : 0 < w)
    (hwidth : ∀ v : E, ‖v‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ v (a - b))
    {ι : Type} [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (b r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hcover : ∀ x ∈ Q, ∃ i, |inner ℝ (u i) x - b i| < r i) :
    w < ∑ i, 2 * r i := by
  classical
  obtain ⟨o, ho⟩ := hne
  let D : Set E := (fun p : E × E => p.1 - p.2) '' (Q ×ˢ Q)
  have hDc : IsCompact D := (hc.prod hc).image (continuous_fst.sub continuous_snd)
  have hDn : D.Nonempty := ⟨o - o, (o, o), ⟨ho, ho⟩, rfl⟩
  have hDv : Convex ℝ D := by
    rintro _ ⟨⟨a₁, a₂⟩, ha, rfl⟩ _ ⟨⟨b₁, b₂⟩, hb, rfl⟩ s t hs ht hst
    refine ⟨(s • a₁ + t • b₁, s • a₂ + t • b₂),
      ⟨hv ha.1 hb.1 hs ht hst, hv ha.2 hb.2 hs ht hst⟩, ?_⟩
    change (s • a₁ + t • b₁) - (s • a₂ + t • b₂) =
      s • (a₁ - a₂) + t • (b₁ - b₂)
    module
  have hchord (i : ι) : ∃ a ∈ Q, a + w • u i ∈ Q := by
    let z := w • u i
    have hz : ‖z‖ = w := by simp [z, norm_smul, hu, Real.norm_eq_abs, abs_of_pos hw]
    have hzin : z ∈ D := by
      by_contra hnot
      obtain ⟨d, hd, hm⟩ := hDc.exists_isMinOn hDn
        (f := fun a : E => ‖z - a‖) (by fun_prop)
      let g := z - d
      have hgd : z ≠ d := fun h => hnot (h.symm ▸ hd)
      have hg : 0 < ‖g‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hgd)
      have hunit : ‖‖g‖⁻¹ • g‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg),
          inv_mul_cancel₀ hg.ne']
      obtain ⟨a, ha, c, hcc, hspan⟩ := hwidth _ hunit
      rw [real_inner_smul_left] at hspan
      have h₁ := mul_le_mul_of_nonneg_left hspan hg.le
      rw [← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul] at h₁
      have h₂ : inner ℝ g z ≤ ‖g‖ * w := by
        simpa only [hz] using real_inner_le_norm g z
      have h₃ : inner ℝ g z - inner ℝ g d = ‖g‖ ^ 2 := by
        rw [← inner_sub_right]
        exact real_inner_self_eq_norm_sq _
      let e := (a - c) - d
      have he : 0 < inner ℝ g e := by
        dsimp only [e]
        rw [inner_sub_right]
        linarith only [h₁, h₂, h₃, pow_pos hg 2]
      let t := min 1 (inner ℝ g e / (‖e‖ ^ 2 + 1))
      have hden : 0 < ‖e‖ ^ 2 + 1 := by positivity
      have ht : 0 < t := lt_min (by norm_num) (div_pos he hden)
      have ht' : t ≤ 1 := min_le_left _ _
      have htcap : t * (‖e‖ ^ 2 + 1) ≤ inner ℝ g e :=
        (le_div_iff₀ hden).mp (min_le_right _ _)
      have hac : a - c ∈ D := ⟨(a, c), ⟨ha, hcc⟩, rfl⟩
      have hmem : d + t • e ∈ D := by
        have hrepr : d + t • e = (1-t) • d + t • (a-c) := by
          dsimp only [e]
          module
        rw [hrepr]
        exact hDv hd hac (sub_nonneg.mpr ht') ht.le (by ring)
      have hdist : ‖z - d‖ ≤ ‖z - (d + t • e)‖ := hm hmem
      have H : ‖g‖ ≤ ‖g - t • e‖ := by
        simpa only [g, sub_add_eq_sub_sub] using hdist
      have Hsq := pow_le_pow_left₀ (norm_nonneg g) H 2
      rw [norm_sub_sq_real g (t • e), real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht] at Hsq
      nlinarith only [Hsq, mul_le_mul_of_nonneg_left htcap ht.le,
        mul_pos ht he, sq_nonneg t]
    obtain ⟨⟨a, c⟩, hac, he⟩ := hzin
    change a - c = z at he
    refine ⟨c, hac.2, ?_⟩
    change c + z ∈ Q
    rw [← he, add_comm, sub_add_cancel]
    exact hac.1
  choose a ha ha' using hchord
  by_contra! hsmall
  let k (i : ι) := 2 * r i / w
  have hk (i : ι) : 0 ≤ k i :=
    div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hr i)) hw.le
  have hbudget : ∑ i, k i ≤ 1 := by
    dsimp only [k]
    rw [← Finset.sum_div]
    exact (div_le_one hw).mpr hsmall
  let p (s : ι → Bool) (i : ι) := if s i then a i + w • u i else a i
  let x (s : ι → Bool) :=
    (1 - ∑ j, k j) • o + ∑ j, k j • p s j
  have hx (s : ι → Bool) : x s ∈ Q := by
    let weight : Option ι → ℝ
      | none => 1 - ∑ j, k j
      | some j => k j
    let point : Option ι → E
      | none => o
      | some j => p s j
    have H : (∑ j, weight j • point j) ∈ Q := by
      apply hv.sum_mem
      · intro j _
        cases j with
        | none => exact sub_nonneg.mpr hbudget
        | some j => exact hk j
      · simp [Fintype.sum_option, weight]
      · intro j _
        cases j with
        | none => exact ho
        | some j =>
          change (if s j then a j + w • u j else a j) ∈ Q
          split <;> first | exact ha' j | exact ha j
    simpa only [Fintype.sum_option, weight, point, x] using H
  let q (s : ι → Bool) (j : ι) : ℝ := if s j then 2 * r j * b j else 0
  let F (s : ι → Bool) := ‖x s‖ ^ 2 - 2 * ∑ j, q s j
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (ι → Bool)) F Finset.univ_nonempty
  obtain ⟨i, hi⟩ := hcover _ (hx s)
  let s' := Function.update s i (!(s i))
  let d : ℝ := if s i then -(2 * r i) else 2 * r i
  have hreplace {M : Type} [AddCommGroup M] (f f' : ι → M)
      (h : ∀ j, j ≠ i → f j = f' j) :
      (∑ j, f j) - (∑ j, f' j) = f i - f' i := by
    have hh : ∑ j ∈ Finset.univ.erase i, f j = ∑ j ∈ Finset.univ.erase i, f' j :=
      Finset.sum_congr rfl fun j hj => h j (Finset.mem_erase.mp hj).1
    rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ f' (Finset.mem_univ i), hh]
    abel
  have hxd : x s' - x s = k i • p s' i - k i • p s i := by
    have H := hreplace (fun j => k j • p s' j) (fun j => k j • p s j)
      (fun j hj => by simp [p, s', Function.update_of_ne hj])
    dsimp only [x]
    rw [← H]
    abel
  have hkw : k i * w = 2 * r i := div_mul_cancel₀ _ hw.ne'
  have hshift : x s' = x s + d • u i := by
    have H : x s' - x s = d • u i := by
      cases hsi : s i <;>
        simpa [p, s', d, hsi, smul_add, smul_smul, hkw, sub_add_eq_sub_sub] using hxd
    exact (sub_eq_iff_eq_add.mp H).trans (add_comm _ _)
  have hprice : (∑ j, q s' j) - (∑ j, q s j) = d * b i := by
    have H := hreplace (q s') (q s) (fun j hj => by simp [q, s', Function.update_of_ne hj])
    cases hsi : s i <;> simpa [q, s', d, hsi] using H
  have hri : 0 < r i := (abs_nonneg _).trans_lt hi
  have hdabs : |d| = 2 * r i := by
    cases hsi : s i <;>
      simp [d, hsi, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hr i))]
  have H := hmax s' (Finset.mem_univ _)
  dsimp only [F] at H
  simp only [hshift, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, hu i, mul_one, hdabs] at H
  have hsym : inner ℝ (x s) (u i) = inner ℝ (u i) (x s) := real_inner_comm _ _
  rw [hsym] at H
  have hlin := neg_abs_le (d * (inner ℝ (u i) (x s) - b i))
  rw [abs_mul, hdabs] at hlin
  nlinarith only [H, hprice, hlin, mul_pos hri (sub_pos.mpr hi)]

open scoped ENNReal

private theorem interval_refinement
    {E ι : Type} [TopologicalSpace E] {Q : Set E} (hc : IsCompact Q)
    (f : ι → E → ℝ) (hf : ∀ i, Continuous (f i))
    (B : ι → Set ℝ) (budget : ι → ℝ≥0∞)
    (hbudget : ∀ i, volume (B i) < budget i)
    (hcover : ∀ x ∈ Q, ∃ i, f i x ∈ B i) :
    ∃ s : ι → Finset (ℝ × ℝ),
      (∀ i, ∀ p ∈ s i, p.1 < p.2) ∧
      (∀ x ∈ Q, ∃ i, ∃ p ∈ s i, f i x ∈ Ioo p.1 p.2) ∧
      (∀ i, ∑ p ∈ s i, ENNReal.ofReal (p.2 - p.1) < budget i) := by
  classical
  have hmajor (i : ι) :
      ∃ O : Set ℝ, B i ⊆ O ∧ IsOpen O ∧ volume O < budget i :=
    exists_isOpen_lt_of_lt (B i) (budget i) (hbudget i)
  choose O hBO hOo hOb using hmajor
  have hbound (i : ι) : ∃ l r : ℝ, ∀ x ∈ Q, f i x ∈ Ioo l r := by
    obtain ⟨a, ha⟩ := (hc.image (hf i)).bddBelow
    obtain ⟨b, hb⟩ := (hc.image (hf i)).bddAbove
    refine ⟨a - 1, b + 1, fun x hx => ?_⟩
    have hl : a ≤ f i x := ha ⟨x, hx, rfl⟩
    have hr : f i x ≤ b := hb ⟨x, hx, rfl⟩
    exact ⟨by linarith, by linarith⟩
  choose l r hlr using hbound
  let U (i : ι) := O i ∩ Ioo (l i) (r i)
  have hU (i : ι) : IsOpen (U i) := (hOo i).inter isOpen_Ioo
  let G (i : ι) (p : ℝ × ℝ) : Prop :=
    p.1 < p.2 ∧ Ioo p.1 p.2 ⊆ U i ∧ p.1 ∉ U i ∧ p.2 ∉ U i
  have hcomponent (i : ι) (v : ℝ) (hv : v ∈ U i) :
      ∃ p : ℝ × ℝ, G i p ∧ v ∈ Ioo p.1 p.2 := by
    let A := (U i)ᶜ ∩ Iic v
    let C := (U i)ᶜ ∩ Ici v
    have hAn : A.Nonempty :=
      ⟨l i, fun h => (lt_irrefl (l i)) h.2.1, hv.2.1.le⟩
    have hCn : C.Nonempty :=
      ⟨r i, fun h => (lt_irrefl (r i)) h.2.2, hv.2.2.le⟩
    have hAb : BddAbove A := ⟨v, fun _ h => h.2⟩
    have hCb : BddBelow C := ⟨v, fun _ h => h.2⟩
    have hAc : IsClosed A := (hU i).isClosed_compl.inter isClosed_Iic
    have hCc : IsClosed C := (hU i).isClosed_compl.inter isClosed_Ici
    have ha : sSup A ∈ A := hAc.csSup_mem hAn hAb
    have hb : sInf C ∈ C := hCc.csInf_mem hCn hCb
    have hav : sSup A < v :=
      lt_of_le_of_ne ha.2 (fun he => ha.1 (he.symm ▸ hv))
    have hvb : v < sInf C :=
      lt_of_le_of_ne hb.2 (fun he => hb.1 (he ▸ hv))
    refine ⟨(sSup A, sInf C), ⟨hav.trans hvb, ?_, ha.1, hb.1⟩, hav, hvb⟩
    intro y hy
    by_contra hn
    rcases le_total y v with h | h
    · exact (not_le_of_gt hy.1) (le_csSup hAb (show y ∈ A from ⟨hn, h⟩))
    · exact (not_le_of_gt hy.2) (csInf_le hCb (show y ∈ C from ⟨hn, h⟩))
  have huniq (i : ι) {p q : ℝ × ℝ} (hp : G i p) (hq : G i q)
      {v : ℝ} (hv : v ∈ Ioo p.1 p.2) (hv' : v ∈ Ioo q.1 q.2) : p = q := by
    apply Prod.ext
    · apply le_antisymm
      · exact le_of_not_gt fun h => hp.2.2.1 (hq.2.1 ⟨h, hv.1.trans hv'.2⟩)
      · exact le_of_not_gt fun h => hq.2.2.1 (hp.2.1 ⟨h, hv'.1.trans hv.2⟩)
    · apply le_antisymm
      · exact le_of_not_gt fun h => hq.2.2.2 (hp.2.1 ⟨hv.1.trans hv'.2, h⟩)
      · exact le_of_not_gt fun h => hp.2.2.2 (hq.2.1 ⟨hv'.1.trans hv.2, h⟩)
  let V (j : ι × ℝ × ℝ) : Set E :=
    if G j.1 j.2 then f j.1 ⁻¹' Ioo j.2.1 j.2.2 else ∅
  have hVo (j : ι × ℝ × ℝ) : IsOpen (V j) := by
    by_cases h : G j.1 j.2
    · simpa only [V, if_pos h] using isOpen_Ioo.preimage (hf j.1)
    · simp [V, h]
  have hQV : Q ⊆ ⋃ j, V j := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    obtain ⟨p, hp, hv⟩ := hcomponent i (f i x) ⟨hBO i hi, hlr i x hx⟩
    exact Set.mem_iUnion.mpr ⟨(i, p), by simpa [V, hp] using hv⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover V hVo hQV
  let s (i : ι) := (t.image Prod.snd).filter (G i)
  have hsG (i : ι) {p : ℝ × ℝ} (hp : p ∈ s i) : G i p :=
    (Finset.mem_filter.mp hp).2
  refine ⟨s, fun i p hp => (hsG i hp).1, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨hjt, hxj⟩ := Set.mem_iUnion.mp hj
    by_cases hg : G j.1 j.2
    · exact ⟨j.1, j.2, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j, hjt, rfl⟩, hg⟩, by simpa [V, hg] using hxj⟩
    · simp [V, hg] at hxj
  · intro i
    have hd : (↑(s i) : Set (ℝ × ℝ)).PairwiseDisjoint (fun p => Ioo p.1 p.2) := by
      intro p hp q hq hne
      exact Set.disjoint_left.mpr fun v hv hv' =>
        hne (huniq i (hsG i hp) (hsG i hq) hv hv')
    have hm : ∀ p ∈ s i, MeasurableSet (Ioo p.1 p.2) := fun _ _ => measurableSet_Ioo
    have he : volume (⋃ p ∈ s i, Ioo p.1 p.2) =
        ∑ p ∈ s i, volume (Ioo p.1 p.2) := by
      apply measure_biUnion_finset <;> assumption
    calc
      _ = ∑ p ∈ s i, volume (Ioo p.1 p.2) := by simp only [Real.volume_Ioo]
      _ = volume (⋃ p ∈ s i, Ioo p.1 p.2) := he.symm
      _ ≤ volume (O i) := measure_mono (by
        intro v hv
        obtain ⟨p, hvp⟩ := Set.mem_iUnion.mp hv
        obtain ⟨hp, hv'⟩ := Set.mem_iUnion.mp hvp
        exact ((hsG i hp).2.1 hv').1)
      _ < budget i := hOb i

theorem offset_plank_bound
    {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {Q : Set E} (hc : IsCompact Q) (hv : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hw : 0 < w)
    (hwidth : ∀ v : E, ‖v‖ = 1 → ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ v (a - b))
    (u : ι → E) (hu : ∀ i, ‖u i‖ = 1) (B : ι → Set ℝ)
    (hcover : ∀ x ∈ Q, ∃ i, inner ℝ (u i) x ∈ B i) :
    ENNReal.ofReal w ≤ ∑ i, volume (B i) := by
  classical
  by_contra! h
  have hfin : (∑ i, volume (B i)) ≠ ⊤ := (h.trans_le le_top).ne
  have hfi (i : ι) : volume (B i) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (Finset.single_le_sum
      (f := fun j => volume (B j)) (fun _ _ => zero_le _) (Finset.mem_univ i))
  let v (i : ι) := (volume (B i)).toReal
  have hv0 (i : ι) : 0 ≤ v i := ENNReal.toReal_nonneg
  have heq : ENNReal.ofReal (∑ i, v i) = ∑ i, volume (B i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hv0 i)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hfi i)
  have hgap : ∑ i, v i < w := by
    by_contra! hh
    apply h.not_ge
    rw [← heq]
    exact ENNReal.ofReal_le_ofReal hh
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i₀, _⟩ := hcover x₀ hx₀
  letI : Nonempty ι := ⟨i₀⟩
  have hN : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  let δ := (w - ∑ i, v i) / (Fintype.card ι : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hgap) hN
  have hmul : (Fintype.card ι : ℝ) * δ = w - ∑ i, v i := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hN.ne'
  have hb (i : ι) : volume (B i) < ENNReal.ofReal (v i + δ) := by
    calc
      _ = ENNReal.ofReal (v i) := (ENNReal.ofReal_toReal (hfi i)).symm
      _ < _ := by
        apply lt_of_le_of_ne (ENNReal.ofReal_le_ofReal (by linarith))
        intro hh
        have H := congrArg ENNReal.toReal hh
        rw [ENNReal.toReal_ofReal (hv0 i),
          ENNReal.toReal_ofReal (add_nonneg (hv0 i) hδ.le)] at H
        linarith
  obtain ⟨s, hs, hcov, hlen⟩ := interval_refinement hc
    (fun i x => inner ℝ (u i) x) (by intro i; fun_prop) B
    (fun i => ENNReal.ofReal (v i + δ)) hb hcover
  have hlen' (i : ι) : ∑ p ∈ s i, (p.2 - p.1) ≤ v i + δ := by
    have hp : ∀ p ∈ s i, 0 ≤ p.2 - p.1 := fun p hp => sub_nonneg.mpr (hs i p hp).le
    have H := (hlen i).le
    rw [← ENNReal.ofReal_sum_of_nonneg hp] at H
    have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg hp),
      ENNReal.toReal_ofReal (add_nonneg (hv0 i) hδ.le)] using H'
  let mid (j : Σ i, ↥(s i)) := (j.2.val.1 + j.2.val.2) / 2
  let rad (j : Σ i, ↥(s i)) := (j.2.val.2 - j.2.val.1) / 2
  have hrad (j : Σ i, ↥(s i)) : 0 ≤ rad j :=
    div_nonneg (sub_nonneg.mpr (hs j.1 _ j.2.property).le) (by norm_num)
  have hc' (x : E) (hx : x ∈ Q) :
      ∃ j : Σ i, ↥(s i), |inner ℝ (u j.1) x - mid j| < rad j := by
    obtain ⟨i, p, hp, hvp⟩ := hcov x hx
    refine ⟨⟨i, ⟨p, hp⟩⟩, abs_lt.mpr ⟨?_, ?_⟩⟩ <;>
      dsimp only [mid, rad] <;> linarith only [hvp.1, hvp.2]
  have H := open_planks hc hv ⟨x₀, hx₀⟩ hw hwidth
    (fun j : Σ i, ↥(s i) => u j.1) (fun j => hu j.1) mid rad hrad hc'
  have hdiam (j : Σ i, ↥(s i)) : 2 * rad j = j.2.val.2 - j.2.val.1 := by
    dsimp only [rad]
    ring
  have HH : w < ∑ i, ∑ p ∈ s i, (p.2 - p.1) := by
    simpa only [hdiam, Fintype.sum_sigma, Finset.sum_coe_sort] using H
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlen' i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hmul] at hsum
  linarith only [HH, hsum]

theorem horizontal_cover_midsection_price
    {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {K : Set (ℝ × E)} (hK : Convex ℝ K)
    {lo hi : E} (hlo : ((-1 : ℝ), lo) ∈ K) (hhi : ((1 : ℝ), hi) ∈ K)
    {Q : Set E} (hc : IsCompact Q) (hv : Convex ℝ Q) (hne : Q.Nonempty)
    (hmid : ∀ x ∈ Q, ((0 : ℝ), x) ∈ K)
    {w : ℝ} (hw : 0 < w)
    (hwidth : ∀ v : E, ‖v‖ = 1 → ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ v (a-b))
    (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (B : ι → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    (hcover : ∀ z ∈ K, ∃ i, (z.1, inner ℝ (u i) z.2) ∈ B i) :
    ENNReal.ofReal w ≤ ∑ i, (volume.prod volume) (B i) := by
  classical
  let f (t : ℝ) := w * (1 - |t|)
  have hpt (t : ℝ) :
      ENNReal.ofReal (f t) ≤ ∑ i, volume (Prod.mk t ⁻¹' B i) := by
    by_cases ht : |t| < 1
    · let a := 1 - |t|
      have ha : 0 < a := sub_pos.mpr ht
      let z : ℝ × E := if t < 0 then (-1, lo) else (1, hi)
      have hz : z ∈ K := by dsimp only [z]; split <;> assumption
      have htgeom : |t| * z.1 = t := by
        by_cases h : t < 0
        · simp [z, h, abs_of_neg h]
        · simp [z, h, abs_of_nonneg (le_of_not_gt h)]
      let F (x : E) := a • x + |t| • z.2
      have hF (x : E) (hx : x ∈ Q) : (t, F x) ∈ K := by
        have H := hK (hmid x hx) hz ha.le (abs_nonneg t)
          (show a + |t| = 1 by dsimp only [a]; ring)
        have hpair : a • ((0 : ℝ), x) + |t| • z = (t, F x) := by
          apply Prod.ext
          · change a * 0 + |t| * z.1 = t
            rw [mul_zero, zero_add, htgeom]
          · rfl
        rwa [hpair] at H
      have hFc : IsCompact (F '' Q) := hc.image (by dsimp only [F]; fun_prop)
      have hFv : Convex ℝ (F '' Q) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ b c hb hc' hbc
        refine ⟨b • x + c • y, hv hx hy hb hc' hbc, ?_⟩
        calc
          F (b • x + c • y) =
              a • (b • x + c • y) + (b+c) • (|t| • z.2) := by rw [hbc, one_smul]
          _ = b • F x + c • F y := by dsimp only [F]; module
      have hFw (v : E) (hv' : ‖v‖ = 1) :
          ∃ x ∈ F '' Q, ∃ y ∈ F '' Q, a*w ≤ inner ℝ v (x-y) := by
        obtain ⟨x, hx, y, hy, hxy⟩ := hwidth v hv'
        refine ⟨F x, ⟨x, hx, rfl⟩, F y, ⟨y, hy, rfl⟩, ?_⟩
        have H : F x - F y = a • (x-y) := by dsimp only [F]; module
        rw [H, real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left hxy ha.le
      have H := offset_plank_bound hFc hFv (hne.image F) (mul_pos ha hw) hFw
        u hu (fun i => Prod.mk t ⁻¹' B i) (by
          rintro _ ⟨x, hx, rfl⟩
          exact hcover (t, F x) (hF x hx))
      change ENNReal.ofReal (w*a) ≤ _
      rwa [mul_comm w a]
    · have hft : f t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw.le
          (sub_nonpos.mpr (le_of_not_gt ht))
      rw [ENNReal.ofReal_of_nonpos hft]
      exact zero_le _
  have hfc : Continuous f := by dsimp only [f]; fun_prop
  have hl : (∫ t : ℝ in (-1)..0, f t) = w/2 := by
    calc
      _ = (∫ t : ℝ in (-1)..0, w*(1+t^1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc (-1 : ℝ) 0 := by
          simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using ht
        simp [f, abs_of_nonpos ht'.2]
      _ = _ := by
        simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
          [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
           intervalIntegral.integral_const, smul_eq_mul, integral_pow] <;> norm_num <;> ring
  have hr : (∫ t : ℝ in 0..1, f t) = w/2 := by
    calc
      _ = (∫ t : ℝ in 0..1, w*(1-t^1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
        simp [f, abs_of_nonneg ht'.1]
      _ = _ := by
        simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
          [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
           intervalIntegral.integral_const, smul_eq_mul, integral_pow] <;> norm_num <;> ring
  have hval : (∫ t : ℝ in (-1)..1, f t) = w := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable (-1 : ℝ) 0) (hfc.intervalIntegrable 0 1), hl, hr]
    ring
  have hfi : IntegrableOn f (Ioc (-1 : ℝ) 1) := (hfc.intervalIntegrable _ _).1
  have hfn : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (-1 : ℝ) 1), 0 ≤ f t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc : MeasurableSet (Ioc (-1 : ℝ) 1))] with t ht
    exact mul_nonneg hw.le (sub_nonneg.mpr (abs_le.mpr ⟨ht.1.le, ht.2⟩))
  have hsec (i : ι) : Measurable (fun t : ℝ => volume (Prod.mk t ⁻¹' B i)) := by
    first
    | exact measurable_measure_prodMk_left (hB i)
    | exact measurable_measure_prodMk_left (volume : Measure ℝ) (hB i)
    | exact?
  have hsum (s : Finset ι) :
      (∫⁻ t : ℝ, ∑ i ∈ s, volume (Prod.mk t ⁻¹' B i)) =
        ∑ i ∈ s, (volume.prod volume) (B i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi' ih =>
      simp only [Finset.sum_insert hi']
      rw [lintegral_add_left (hsec i), ih, Measure.prod_apply (hB i)]
  calc
    ENNReal.ofReal w = ENNReal.ofReal (∫ t in Ioc (-1 : ℝ) 1, f t) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hval]
    _ = ∫⁻ t in Ioc (-1 : ℝ) 1, ENNReal.ofReal (f t) :=
      ofReal_integral_eq_lintegral_ofReal hfi hfn
    _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (f t) := by
      first
      | exact lintegral_mono' Measure.restrict_le_self le_rfl
      | exact lintegral_mono_measure Measure.restrict_le_self
      | exact?
    _ ≤ ∫⁻ t : ℝ, ∑ i, volume (Prod.mk t ⁻¹' B i) := lintegral_mono hpt
    _ = _ := hsum Finset.univ

end CoplanarMidsection
```
