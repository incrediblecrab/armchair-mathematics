```lean
open scoped ENNReal

private theorem plank_maximal_interval {B : Set ℝ} (hB : IsOpen B)
    (hfin : volume B ≠ ⊤) {x : ℝ} (hx : x ∈ B) :
    ∃ l r : ℝ, x ∈ Ioo l r ∧ Ioo l r ⊆ B ∧
      ∀ a b : ℝ, Ioo a b ⊆ B → (Ioo l r ∩ Ioo a b).Nonempty →
        l ≤ a ∧ b ≤ r := by
  let J : Set (ℝ × ℝ) := {p | x ∈ Ioo p.1 p.2 ∧ Ioo p.1 p.2 ⊆ B}
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp hB x hx
  have hj₀ : (x-e, x+e) ∈ J := by
    refine ⟨⟨sub_lt_self _ he, lt_add_of_pos_right _ he⟩, ?_⟩
    intro z hz
    change x-e < z ∧ z < x+e at hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hJ : J.Nonempty := ⟨_, hj₀⟩
  have hlen (p : ℝ × ℝ) (hp : p ∈ J) : p.2-p.1 ≤ (volume B).toReal := by
    have hp' : 0 ≤ p.2-p.1 := sub_nonneg.mpr (hp.1.1.trans hp.1.2).le
    simpa only [Real.volume_Ioo, ENNReal.toReal_ofReal hp'] using
      ENNReal.toReal_mono hfin (measure_mono hp.2)
  have hL : BddBelow (Prod.fst '' J) := by
    refine ⟨x-(volume B).toReal, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    linarith only [hlen p hp, hp.1.2]
  have hR : BddAbove (Prod.snd '' J) := by
    refine ⟨x+(volume B).toReal, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    linarith only [hlen p hp, hp.1.1]
  let l := sInf (Prod.fst '' J)
  let r := sSup (Prod.snd '' J)
  have bounds {p : ℝ × ℝ} (hp : p ∈ J) : l ≤ p.1 ∧ p.2 ≤ r :=
    ⟨csInf_le hL ⟨p, hp, rfl⟩, le_csSup hR ⟨p, hp, rfl⟩⟩
  have hxl : l < x := (bounds hj₀).1.trans_lt (sub_lt_self _ he)
  have hxr : x < r := (lt_add_of_pos_right _ he).trans_le (bounds hj₀).2
  have hsub : Ioo l r ⊆ B := by
    intro z hz
    rcases le_total z x with hz' | hz'
    · have h : ∃ p ∈ J, p.1 < z := by
        by_contra! hn
        apply hz.1.not_ge
        apply le_csInf (hJ.image Prod.fst)
        rintro _ ⟨p, hp, rfl⟩
        exact hn p hp
      obtain ⟨p, hp, hzp⟩ := h
      exact hp.2 ⟨hzp, hz'.trans_lt hp.1.2⟩
    · have h : ∃ p ∈ J, z < p.2 := by
        by_contra! hn
        apply hz.2.not_ge
        apply csSup_le (hJ.image Prod.snd)
        rintro _ ⟨p, hp, rfl⟩
        exact hn p hp
      obtain ⟨p, hp, hzp⟩ := h
      exact hp.2 ⟨hp.1.1.trans_le hz', hzp⟩
  refine ⟨l, r, ⟨hxl, hxr⟩, hsub, ?_⟩
  rintro a b hab ⟨t, ht, ht'⟩
  have hm : (min l a, max r b) ∈ J := by
    refine ⟨⟨(min_le_left _ _).trans_lt hxl, hxr.trans_le (le_max_left _ _)⟩, ?_⟩
    intro z hz
    change min l a < z ∧ z < max r b at hz
    rcases le_total z t with hzt | htz
    · rcases min_lt_iff.mp hz.1 with h | h
      · exact hsub ⟨h, hzt.trans_lt ht.2⟩
      · exact hab ⟨h, hzt.trans_lt ht'.2⟩
    · rcases lt_max_iff.mp hz.2 with h | h
      · exact hsub ⟨ht.1.trans_le htz, h⟩
      · exact hab ⟨ht'.1.trans_le htz, h⟩
  exact ⟨(bounds hm).1.trans (min_le_right _ _),
    (le_max_right _ _).trans (bounds hm).2⟩

theorem plank_compact_borel_to_finite_intervals
    {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    {K : Set X} (hK : IsCompact K)
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i))
    (D : ι → Set ℝ) (cap : ι → ℝ≥0∞)
    (hcap : ∀ i, volume (D i) < cap i)
    (hc : ∀ z ∈ K, ∃ i, f i z ∈ D i) :
    ∃ s : Finset (ι × ℝ × ℝ),
      (∀ z ∈ K, ∃ p ∈ s, f p.1 z ∈ Ioo p.2.1 p.2.2) ∧
      (∀ p ∈ s, p.2.1 < p.2.2) ∧
      ∀ i, (∑ p ∈ s.filter (fun p => p.1 = i),
        ENNReal.ofReal (p.2.2-p.2.1)) < cap i := by
  classical
  have hopen (i : ι) : ∃ O : Set ℝ, D i ⊆ O ∧ IsOpen O ∧ volume O < cap i :=
    exists_isOpen_lt_of_lt (D i) (cap i) (hcap i)
  choose O hDO hO hprice using hopen
  let good (p : ι × ℝ × ℝ) : Prop :=
    p.2.1 < p.2.2 ∧ Ioo p.2.1 p.2.2 ⊆ O p.1 ∧
    ∀ a b : ℝ, Ioo a b ⊆ O p.1 →
      (Ioo p.2.1 p.2.2 ∩ Ioo a b).Nonempty → p.2.1 ≤ a ∧ b ≤ p.2.2
  let Γ := {p : ι × ℝ × ℝ // good p}
  let U (g : Γ) : Set X := f g.val.1 ⁻¹' Ioo g.val.2.1 g.val.2.2
  have hU (g : Γ) : IsOpen (U g) := isOpen_Ioo.preimage (hf _)
  have hcov : K ⊆ ⋃ g : Γ, U g := by
    intro z hz
    obtain ⟨i, hi⟩ := hc z hz
    have hfin : volume (O i) ≠ ⊤ := ((hprice i).trans_le le_top).ne
    obtain ⟨a, b, hz', hsub, hmax⟩ :=
      plank_maximal_interval (hO i) hfin (hDO i hi)
    let g : Γ := ⟨(i, a, b), hz'.1.trans hz'.2, hsub, hmax⟩
    exact Set.mem_iUnion.mpr ⟨g, hz'⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover U hU hcov
  let s := T.image (fun g : Γ => g.val)
  have hs {p : ι × ℝ × ℝ} (hp : p ∈ s) : good p := by
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hp
    exact g.property
  refine ⟨s, ?_, fun p hp => (hs hp).1, ?_⟩
  · intro z hz
    obtain ⟨g, hg, hz'⟩ := Set.mem_iUnion₂.mp (hT hz)
    exact ⟨g.val, Finset.mem_image.mpr ⟨g, hg, rfl⟩, hz'⟩
  · intro i
    let v := s.filter (fun p => p.1 = i)
    have hidx {p} (hp : p ∈ v) : p.1 = i := (Finset.mem_filter.mp hp).2
    have hv {p} (hp : p ∈ v) : good p := hs (Finset.mem_filter.mp hp).1
    have hsub {p} (hp : p ∈ v) : Ioo p.2.1 p.2.2 ⊆ O i := by
      simpa only [← hidx hp] using (hv hp).2.1
    have hdis : (↑v : Set (ι × ℝ × ℝ)).PairwiseDisjoint
        (fun p => Ioo p.2.1 p.2.2) := by
      intro p hp q hq hne
      apply Set.disjoint_left.mpr
      intro x hxp hxq
      have h₁ := (hv hp).2.2 q.2.1 q.2.2
        (by rw [hidx hp]; exact hsub hq) ⟨x, hxp, hxq⟩
      have h₂ := (hv hq).2.2 p.2.1 p.2.2
        (by rw [hidx hq]; exact hsub hp) ⟨x, hxq, hxp⟩
      exact hne (Prod.ext ((hidx hp).trans (hidx hq).symm)
        (Prod.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₂.2 h₁.2)))
    calc
      _ = volume (⋃ p ∈ v, Ioo p.2.1 p.2.2) := by
        change (∑ p ∈ v, ENNReal.ofReal (p.2.2-p.2.1)) = _
        rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_Ioo)]
        simp only [Real.volume_Ioo]
      _ ≤ volume (O i) := measure_mono (by
        intro x hx
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
        exact hsub hp hxp)
      _ < cap i := hprice i

private theorem measurablePlank_cube_escape {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : E) (u : ι → E) (k t : ι → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hk : ∀ i, 0 ≤ k i) :
    ∃ s : Finset ι, ∀ i,
      k i / 2 ≤ |inner ℝ (u i) (b + ∑ j ∈ s, k j • u j) - t i| := by
  classical
  let X (s : Finset ι) := b + ∑ j ∈ s, k j • u j
  let J (s : Finset ι) := ‖X s‖ ^ 2 - 2 * ∑ j ∈ s, k j * t j
  obtain ⟨s, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Finset ι)) J Finset.univ_nonempty
  have hins (a : Finset ι) (i : ι) (hi : i ∉ a) :
      X (insert i a) = X a + k i • u i := by
    simp [X, Finset.sum_insert, hi, add_comm, add_left_comm]
  have hstep (a : Finset ι) (i : ι) (hi : i ∉ a) :
      J (insert i a) - J a =
        2 * k i * (inner ℝ (u i) (X a) - t i) + (k i)^2 := by
    simp only [J, hins a i hi, Finset.sum_insert hi, norm_add_sq_real,
      real_inner_smul_right, real_inner_comm (X a) (u i), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (hk i), hu i, mul_one]
    ring
  refine ⟨s, fun i => ?_⟩
  change k i / 2 ≤ |inner ℝ (u i) (X s) - t i|
  by_contra! hbad
  have hkpos : 0 < k i := by linarith [abs_nonneg (inner ℝ (u i) (X s) - t i)]
  obtain ⟨hl, hr⟩ := abs_lt.mp hbad
  by_cases hi : i ∈ s
  · let a := s.erase i
    have hna : i ∉ a := Finset.notMem_erase _ _
    have he : insert i a = s := Finset.insert_erase hi
    have hX := hins a i hna
    rw [he] at hX
    have hinner : inner ℝ (u i) (X s) = inner ℝ (u i) (X a) + k i := by
      rw [hX, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu i]
      ring
    have h := hstep a i hna
    rw [he] at h
    rw [hinner] at hr
    nlinarith only [h, hmax a (Finset.mem_univ _),
      mul_pos hkpos (sub_pos.mpr hr)]
  · have h := hstep s i hi
    nlinarith only [h, hmax (insert i s) (Finset.mem_univ _),
      mul_pos hkpos (sub_pos.mpr hl)]

private theorem measurablePlank_open_budget {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (hne : K.Nonempty)
    (u p : ι → E) (L r t : ι → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hL : ∀ i, 0 < L i) (hr : ∀ i, 0 ≤ r i)
    (hp : ∀ i, p i ∈ K) (hq : ∀ i, p i + L i • u i ∈ K)
    (hcover : ∀ x ∈ K, ∃ i, |inner ℝ (u i) x - t i| < r i) :
    1 ≤ ∑ i, 2 * r i / L i := by
  classical
  let a (i : ι) := 2 * r i / L i
  let S := ∑ i, a i
  have ha (i : ι) : 0 ≤ a i := div_nonneg (by linarith [hr i]) (hL i).le
  obtain ⟨o, ho⟩ := hne
  obtain ⟨j, hj⟩ := hcover o ho
  have hrj : 0 < r j := (abs_nonneg _).trans_lt hj
  have hS : 0 < S := calc
    0 < a j := div_pos (by linarith) (hL j)
    _ ≤ S := Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ j)
  change 1 ≤ S
  by_contra! hsmall
  let w (i : ι) := a i / S
  have hw (i : ι) : 0 ≤ w i := div_nonneg (ha i) hS.le
  have hsum : ∑ i, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hS.ne'
  let k (i : ι) := w i * L i
  let b := ∑ i, w i • p i
  obtain ⟨s, hs⟩ := measurablePlank_cube_escape b u k t hu
    (fun i => mul_nonneg (hw i) (hL i).le)
  have hmem : b + ∑ i ∈ s, k i • u i ∈ K := by
    let v (i : ι) := if i ∈ s then p i + L i • u i else p i
    have hv (i : ι) : v i ∈ K := by
      by_cases hi : i ∈ s
      · simpa [v, hi] using hq i
      · simpa [v, hi] using hp i
    have h := hK.sum_mem (fun i (_ : i ∈ Finset.univ) => hw i) hsum
      (fun i (_ : i ∈ Finset.univ) => hv i)
    have he (i : ι) : w i • v i =
        w i • p i + (if i ∈ s then k i • u i else 0) := by
      by_cases hi : i ∈ s <;> simp [v, hi, k, smul_add, smul_smul]
    simpa only [he, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, b] using h
  obtain ⟨i, hi⟩ := hcover _ hmem
  have haw : a i ≤ w i := (le_div_iff₀ hS).2 (by
    simpa using mul_le_mul_of_nonneg_left hsmall.le (ha i))
  have hlen := mul_le_mul_of_nonneg_right haw (hL i).le
  change (2 * r i / L i) * L i ≤ k i at hlen
  rw [div_mul_cancel₀ _ (hL i).ne'] at hlen
  linarith only [hs i, hi, hlen]

theorem plank_compact_outer_measure_chord_budget {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    (u p : ι → E) (L : ι → ℝ) (D : ι → Set ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hL : ∀ i, 0 < L i)
    (hp : ∀ i, p i ∈ K) (hq : ∀ i, p i + L i • u i ∈ K)
    (hfin : ∀ i, volume (D i) ≠ ⊤)
    (hc : ∀ z ∈ K, ∃ i, inner ℝ (u i) z ∈ D i) :
    1 ≤ ∑ i, (volume (D i)).toReal / L i := by
  classical
  let S := ∑ i, (volume (D i)).toReal / L i
  change 1 ≤ S
  by_contra! hbad
  let δ : ℝ := (1-S)/((Fintype.card ι : ℝ)+1)
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ)+1 := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hbad) hn
  have hδeq : δ * ((Fintype.card ι : ℝ)+1) = 1-S := div_mul_cancel₀ _ hn.ne'
  let cap (i : ι) := ENNReal.ofReal ((volume (D i)).toReal + δ * L i)
  have hpos (i : ι) : 0 ≤ (volume (D i)).toReal + δ * L i :=
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg hδ.le (hL i).le)
  have hcap (i : ι) : volume (D i) < cap i := by
    by_contra! h
    have H := ENNReal.toReal_mono (hfin i) h
    change (ENNReal.ofReal ((volume (D i)).toReal + δ * L i)).toReal ≤ _ at H
    rw [ENNReal.toReal_ofReal (hpos i)] at H
    linarith only [H, mul_pos hδ (hL i)]
  have hf (i : ι) : Continuous (fun z : E => inner ℝ (u i) z) := by fun_prop
  obtain ⟨s, hs, hl, hcost⟩ :=
    plank_compact_borel_to_finite_intervals hK _ hf D cap hcap hc
  let len (v : ι × ℝ × ℝ) := v.2.2-v.2.1
  let G (i : ι) := s.filter (fun v => v.1 = i)
  have hlen (i : ι) (v : ι × ℝ × ℝ) (hv : v ∈ G i) : 0 ≤ len v :=
    sub_nonneg.mpr (hl v (Finset.mem_filter.mp hv).1).le
  have price (i : ι) : (∑ v ∈ G i, len v) ≤ (volume (D i)).toReal + δ * L i := by
    have he : ENNReal.ofReal (∑ v ∈ G i, len v) ≤ cap i := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · exact (hcost i).le
      · exact hlen i
    have H := ENNReal.toReal_mono (show cap i ≠ ⊤ from ENNReal.ofReal_ne_top) he
    have hh : 0 ≤ ∑ v ∈ G i, len v := Finset.sum_nonneg (hlen i)
    simpa only [cap, ENNReal.toReal_ofReal hh, ENNReal.toReal_ofReal (hpos i)] using H
  have striped : ∀ z ∈ K, ∃ v : ↥s,
      |inner ℝ (u v.val.1) z - (v.val.2.1+v.val.2.2)/2| < len v.val/2 := by
    intro z hz
    obtain ⟨v, hv, hz'⟩ := hs z hz
    refine ⟨⟨v, hv⟩, ?_⟩
    have ha : v.2.1 < inner ℝ (u v.1) z := hz'.1
    have hb : inner ℝ (u v.1) z < v.2.2 := hz'.2
    change |inner ℝ (u v.1) z - (v.2.1+v.2.2)/2| < (v.2.2-v.2.1)/2
    exact abs_lt.mpr ⟨by linarith only [ha], by linarith only [hb]⟩
  have H := measurablePlank_open_budget hconv hne
    (fun v : ↥s => u v.val.1) (fun v => p v.val.1) (fun v => L v.val.1)
    (fun v => len v.val/2) (fun v => (v.val.2.1+v.val.2.2)/2)
    (fun v => hu v.val.1) (fun v => hL v.val.1)
    (fun v => div_nonneg (sub_nonneg.mpr (hl v.val v.property).le) (by norm_num))
    (fun v => hp v.val.1) (fun v => hq v.val.1) striped
  change 1 ≤ ∑ v : ↥s, 2 * (len v.val/2) / L v.val.1 at H
  have hdbl (v : ↥s) : 2 * (len v.val/2) = len v.val := by ring
  simp only [hdbl] at H
  have regroup : (∑ v : ↥s, len v.val / L v.val.1) =
      ∑ i, (∑ v ∈ G i, len v) / L i := by
    calc
      _ = ∑ v ∈ s, len v / L v.1 := by
        first
        | exact Finset.sum_attach s (fun v => len v / L v.1)
        | apply Finset.sum_bij (fun (v : ↥s) _ => v.val)
          · intro v _; exact v.property
          · intro v _ w _ h; exact Subtype.ext h
          · intro v hv; exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
          · intro v _; rfl
      _ = ∑ v ∈ s, ∑ i : ι, if v.1 = i then len v / L i else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        simp
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [G, Finset.sum_div, Finset.sum_filter]
  rw [regroup] at H
  have hfrac (i : ι) : (∑ v ∈ G i, len v) / L i ≤ (volume (D i)).toReal / L i + δ := by
    apply (div_le_iff₀ (hL i)).2
    rw [add_mul, div_mul_cancel₀ _ (hL i).ne']
    exact price i
  have H' : 1 ≤ S + (Fintype.card ι : ℝ)*δ := calc
    1 ≤ ∑ i, (∑ v ∈ G i, len v) / L i := H
    _ ≤ ∑ i, ((volume (D i)).toReal / L i + δ) := Finset.sum_le_sum fun i _ => hfrac i
    _ = _ := by simp [S, Finset.sum_add_distrib, nsmul_eq_mul]
  nlinarith only [H', hδeq, hδ]
```
