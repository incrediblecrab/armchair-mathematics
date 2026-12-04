```lean
open Set MeasureTheory
open scoped BigOperators

private noncomputable def meshWindow (c h : ℝ) : Set ℝ := Ico (c-h/2) (c+h/2)
private noncomputable def meshBand (c h : ℝ) := meshWindow 0 (h+1) \ meshWindow c h
private noncomputable def meshNeg (l t : ℝ) := meshWindow 0 t ×ˢ meshBand (-l) (1-t)
private noncomputable def meshPos (k t : ℝ) := meshBand k t ×ˢ meshWindow 0 (1-t)

private lemma meshWindow_meas (c h : ℝ) : MeasurableSet (meshWindow c h) := measurableSet_Ico
private lemma meshBand_meas (c h : ℝ) : MeasurableSet (meshBand c h) :=
  (meshWindow_meas ..).diff (meshWindow_meas ..)

private lemma meshWindow_vol (c h : ℝ) : volume (meshWindow c h) = ENNReal.ofReal h := by
  rw [meshWindow, Real.volume_Ico]
  congr 1
  ring

private lemma meshBand_vol {c h : ℝ} (hc : c ∈ Icc (-(1/2):ℝ) (1/2))
    (hh : 0 ≤ h) : volume (meshBand c h) = 1 := by
  have sub : meshWindow c h ⊆ meshWindow 0 (h+1) := by
    intro z hz
    change c-h/2 ≤ z ∧ z < c+h/2 at hz
    change 0-(h+1)/2 ≤ z ∧ z < 0+(h+1)/2
    constructor <;> linarith [hz.1,hz.2,hc.1,hc.2]
  rw [meshBand, measure_sdiff sub (meshWindow_meas ..).nullMeasurableSet
    (by rw [meshWindow_vol]; exact ENNReal.ofReal_ne_top),meshWindow_vol,meshWindow_vol,
    ← ENNReal.ofReal_sub _ hh]
  norm_num

private lemma mesh_pair_mass {k l t : ℝ} (hk : k ∈ Icc (-(1/2):ℝ) (1/2))
    (hl : l ∈ Icc (-(1/2):ℝ) (1/2)) (ht : t ∈ Icc (0:ℝ) 1) :
    volume (meshNeg l t) + volume (meshPos k t) = 1 := by
  have hn : -l ∈ Icc (-(1/2):ℝ) (1/2) := ⟨by linarith [hl.2],by linarith [hl.1]⟩
  rw [meshNeg,meshPos,Measure.volume_eq_prod,Measure.prod_prod,Measure.prod_prod,
    meshBand_vol hn (sub_nonneg.mpr ht.2),meshBand_vol hk ht.1,
    meshWindow_vol,meshWindow_vol,mul_one,one_mul,
    ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]
  norm_num

private lemma mesh_pair_disjoint {k₀ l₀ k l t : ℝ} (hd : k = k₀ ∨ l = l₀)
    {z : ℝ × ℝ} (hn : z ∈ meshNeg l₀ t) : z+(k,l) ∉ meshPos k₀ t := by
  rcases z with ⟨s,w⟩
  intro hp
  rcases hd with rfl | rfl
  · apply hp.1.2
    have H := hn.1
    change 0-t/2 ≤ s ∧ s < 0+t/2 at H
    change k-t/2 ≤ s+k ∧ s+k < k+t/2
    constructor <;> linarith [H.1,H.2]
  · apply hn.2.2
    have H := hp.2
    change 0-(1-t)/2 ≤ w+l ∧ w+l < 0+(1-t)/2 at H
    change -l-(1-t)/2 ≤ w ∧ w < -l+(1-t)/2
    constructor <;> linarith [H.1,H.2]

private lemma mesh_pair_mixed_cap {k₀ l₀ k l t : ℝ} (hd : k = k₀ ∨ l = l₀)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    volume (meshNeg l₀ t ∩ (fun z => z - (t-1) • (k,l)) ⁻¹' B) +
    volume (meshPos k₀ t ∩ (fun z => z - t • (k,l)) ⁻¹' B) ≤ volume B := by
  let v : ℝ × ℝ := (k,l)
  let hit (x : ℝ) (D : Set (ℝ × ℝ)) := D ∩ (fun z => z-x • v) ⁻¹' B
  let moved (x : ℝ) (D : Set (ℝ × ℝ)) := (fun z => z+x • v) ⁻¹' D ∩ B
  have move (x : ℝ) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
      volume (hit x D) = volume (moved x D) := by
    have H : MeasurePreserving (fun z : ℝ × ℝ => z+x • v) volume volume :=
      measurePreserving_add_right volume _
    have he : (fun z => z+x • v) ⁻¹' (hit x D) = moved x D := by
      ext z
      simp [hit,moved]
    have hm : MeasurableSet (hit x D) := hD.inter (hB.preimage (by fun_prop))
    rw [← he]
    exact (H.measure_preimage hm.nullMeasurableSet).symm
  have hn : MeasurableSet (meshNeg l₀ t) := (meshWindow_meas ..).prod (meshBand_meas ..)
  have hp : MeasurableSet (meshPos k₀ t) := (meshBand_meas ..).prod (meshWindow_meas ..)
  have hdis : Disjoint (moved (t-1) (meshNeg l₀ t)) (moved t (meshPos k₀ t)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have h₁ : z+(t-1) • v ∈ meshNeg l₀ t := hz.1
    have h₂ : z+t • v ∈ meshPos k₀ t := hz'.1
    apply mesh_pair_disjoint hd h₁
    have he : z+(t-1) • v+(k,l) = z+t • v := by
      change z+(t-1) • v+v = z+t • v
      rw [sub_smul,one_smul]
      abel
    rwa [he]
  have hm : MeasurableSet (moved t (meshPos k₀ t)) :=
    (hp.preimage (by fun_prop)).inter hB
  change volume (hit (t-1) _) + volume (hit t _) ≤ _
  rw [move _ hn,move _ hp,← measure_union hdis hm]
  exact measure_mono (union_subset inter_subset_right inter_subset_right)

private lemma mesh_rect_repair {m : ℕ} {I J A B : Set ℝ} (D : Fin m → Set (ℝ × ℝ))
    (hi : volume I ≤ 1) (hj : volume J ≤ 1)
    (hc : ∀ s ∈ I, ∀ w ∈ J, s ∈ A ∨ w ∈ B ∨ ∃ i, (s,w) ∈ D i) :
    volume (I ×ˢ J) ≤ volume A + volume B + ∑ i, volume ((I ×ˢ J) ∩ D i) := by
  let U := ⋃ i, (I ×ˢ J) ∩ D i
  have hsub : I ×ˢ J ⊆ ((A ×ˢ J) ∪ (I ×ˢ B)) ∪ U := by
    rintro ⟨s,w⟩ h
    rcases hc s h.1 w h.2 with ha | hb | ⟨i,hd⟩
    · exact Or.inl (Or.inl ⟨ha,h.2⟩)
    · exact Or.inl (Or.inr ⟨h.1,hb⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i,h,hd⟩)
  have hU : volume U ≤ ∑ i, volume ((I ×ˢ J) ∩ D i) := by
    simpa [U,tsum_fintype] using (measure_iUnion_le (μ := volume)
      (fun i => (I ×ˢ J) ∩ D i))
  have hs : volume (A ×ˢ J) ≤ volume A := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    calc
      _ ≤ volume A * 1 := by gcongr
      _ = _ := mul_one _
  have hw : volume (I ×ˢ B) ≤ volume B := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    calc
      _ ≤ 1 * volume B := by gcongr
      _ = _ := one_mul _
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hs hw)) hU))

private noncomputable def meshFiber (A : Set (ℝ × ℝ)) (x : ℝ) : ENNReal :=
  volume (Prod.mk x ⁻¹' A)

private lemma mesh_cross_pair_lower {m : ℕ} {k₀ l₀ : ℝ}
    (hk : k₀ ∈ Icc (-(1/2):ℝ) (1/2)) (hl : l₀ ∈ Icc (-(1/2):ℝ) (1/2))
    (v : Fin m → ℝ × ℝ) (hd : ∀ i, (v i).1 = k₀ ∨ (v i).2 = l₀)
    (A B : Set (ℝ × ℝ)) (D : Fin m → Set (ℝ × ℝ)) (hD : ∀ i, MeasurableSet (D i))
    (hc : ∀ x ∈ Icc (-1:ℝ) 1, ∀ s ∈ meshWindow 0 (1+x), ∀ w ∈ meshWindow 0 (1-x),
      (x,s) ∈ A ∨ (x,w) ∈ B ∨ ∃ i, (s,w) - x • v i ∈ D i)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    1 ≤ (meshFiber A (t-1) + meshFiber A t) + (meshFiber B (t-1) + meshFiber B t) +
      ∑ i, volume (D i) := by
  let hits (x : ℝ) (i : Fin m) := (fun z => z-x • v i) ⁻¹' D i
  have slice (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (I J : Set ℝ)
      (hi : volume I ≤ 1) (hj : volume J ≤ 1)
      (hsi : I ⊆ meshWindow 0 (1+x)) (hwj : J ⊆ meshWindow 0 (1-x)) :
      volume (I ×ˢ J) ≤ meshFiber A x + meshFiber B x + ∑ i, volume ((I ×ˢ J) ∩ hits x i) :=
    mesh_rect_repair (hits x) hi hj (fun s hs w hw => hc x hx s (hsi hs) w (hwj hw))
  have hn : -l₀ ∈ Icc (-(1/2):ℝ) (1/2) := ⟨by linarith [hl.2],by linarith [hl.1]⟩
  have h₁ := slice (t-1) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    (meshWindow 0 t) (meshBand (-l₀) (1-t))
    (by rw [meshWindow_vol]; exact_mod_cast ENNReal.ofReal_le_ofReal ht.2)
    (by rw [meshBand_vol hn (sub_nonneg.mpr ht.2)])
    (by rw [show 1+(t-1)=t by ring])
    (by rw [show 1-(t-1)=(1-t)+1 by ring]; exact sdiff_subset)
  have h₂ := slice t ⟨by linarith [ht.1],ht.2⟩ (meshBand k₀ t) (meshWindow 0 (1-t))
    (by rw [meshBand_vol hk ht.1])
    (by rw [meshWindow_vol]; simpa using ENNReal.ofReal_le_ofReal (show 1-t≤1 by linarith [ht.1]))
    (by rw [add_comm]; exact sdiff_subset) (Subset.rfl)
  have hadd := add_le_add h₁ h₂
  rw [← mesh_pair_mass hk hl ht]
  refine hadd.trans ?_
  have hsum : ∑ i, (volume (meshNeg l₀ t ∩ hits (t-1) i) + volume (meshPos k₀ t ∩ hits t i))
      ≤ ∑ i, volume (D i) := Finset.sum_le_sum (fun i _ => mesh_pair_mixed_cap (hd i) (hD i))
  rw [Finset.sum_add_distrib] at hsum
  change (_ + _ + ∑ i, volume (meshNeg l₀ t ∩ hits (t-1) i)) +
    (_ + _ + ∑ i, volume (meshPos k₀ t ∩ hits t i)) ≤ _
  calc
    _ = (meshFiber A (t-1) + meshFiber A t) + (meshFiber B (t-1) + meshFiber B t) +
        ((∑ i, volume (meshNeg l₀ t ∩ hits (t-1) i)) +
         ∑ i, volume (meshPos k₀ t ∩ hits t i)) := by ac_rfl
    _ ≤ _ := add_le_add le_rfl hsum

private lemma mesh_fiber_pair_integral {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    (∫⁻ t : ℝ in Ioc 0 1, meshFiber A (t-1) + meshFiber A t) ≤ volume A := by
  have hm : Measurable (meshFiber A) := measurable_measure_prodMk_left hA
  have hm' : Measurable (fun t : ℝ => meshFiber A (t-1)) := hm.comp (by fun_prop)
  have hg : MeasurePreserving (fun t : ℝ => t+(-1)) volume volume :=
    measurePreserving_add_right volume _
  have he : (fun t : ℝ => t+(-1)) ⁻¹' Ioc (-1:ℝ) 0 = Ioc 0 1 := by
    ext t
    change (-1 < t+(-1) ∧ t+(-1) ≤ 0) ↔ (0 < t ∧ t ≤ 1)
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  have H := hg.setLIntegral_comp_preimage (s := Ioc (-1:ℝ) 0) measurableSet_Ioc hm
  rw [he] at H
  have shift : (∫⁻ t : ℝ in Ioc 0 1, meshFiber A (t-1)) =
      ∫⁻ t : ℝ in Ioc (-1) 0, meshFiber A t := by
    simpa only [sub_eq_add_neg] using H
  have hdis : Disjoint (Ioc (-1:ℝ) 0) (Ioc 0 1) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy.1
  rw [lintegral_add_left hm',shift,← lintegral_union measurableSet_Ioc hdis,
    Measure.volume_eq_prod,Measure.prod_apply hA]
  exact setLIntegral_le_lintegral _ _

lemma mesh_cross_quotient_lower {m : ℕ} {k₀ l₀ : ℝ}
    (hk : k₀ ∈ Icc (-(1/2):ℝ) (1/2)) (hl : l₀ ∈ Icc (-(1/2):ℝ) (1/2))
    (v : Fin m → ℝ × ℝ) (hd : ∀ i, (v i).1 = k₀ ∨ (v i).2 = l₀)
    (A B : Set (ℝ × ℝ)) (D : Fin m → Set (ℝ × ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hD : ∀ i, MeasurableSet (D i))
    (hc : ∀ x ∈ Icc (-1:ℝ) 1, ∀ s ∈ Icc (-((1+x)/2)) ((1+x)/2),
      ∀ w ∈ Icc (-((1-x)/2)) ((1-x)/2),
      (x,s) ∈ A ∨ (x,w) ∈ B ∨ ∃ i, (s,w) - x • v i ∈ D i) :
    1 ≤ volume A + volume B + ∑ i, volume (D i) := by
  let g (R : Set (ℝ × ℝ)) (t : ℝ) := meshFiber R (t-1) + meshFiber R t
  have mg {R : Set (ℝ × ℝ)} (hr : MeasurableSet R) : Measurable (g R) := by
    have hm : Measurable (meshFiber R) := measurable_measure_prodMk_left hr
    exact (hm.comp (show Measurable (fun t : ℝ => t-1) by fun_prop)).add hm
  have win (h : ℝ) : meshWindow 0 h ⊆ Icc (-(h/2)) (h/2) := by
    intro z hz
    change 0-h/2 ≤ z ∧ z < 0+h/2 at hz
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  let c := ∑ i, volume (D i)
  have H : (∫⁻ _t : ℝ in Ioc 0 1, (1:ENNReal)) ≤
      ∫⁻ t : ℝ in Ioc 0 1, (g A t + g B t) + c := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with t ht
    exact mesh_cross_pair_lower hk hl v hd A B D hD
      (fun x hx s hs w hw => hc x hx s (win _ hs) w (win _ hw)) ⟨ht.1.le,ht.2⟩
  have hvol : volume (Ioc (0:ℝ) 1) = 1 := by norm_num [Real.volume_Ioc]
  have e₁ : (∫⁻ t : ℝ in Ioc 0 1, (g A t + g B t) + c) =
      (∫⁻ t : ℝ in Ioc 0 1, g A t + g B t) + ∫⁻ _t : ℝ in Ioc 0 1, c := by
    apply lintegral_add_left
    exact (mg hA).add (mg hB)
  have e₂ : (∫⁻ t : ℝ in Ioc 0 1, g A t + g B t) =
      (∫⁻ t : ℝ in Ioc 0 1, g A t) + ∫⁻ t : ℝ in Ioc 0 1, g B t := by
    apply lintegral_add_left
    exact mg hA
  rw [e₁,e₂] at H
  simp only [lintegral_const,Measure.restrict_apply_univ,hvol,mul_one] at H
  exact H.trans (add_le_add (add_le_add (mesh_fiber_pair_integral hA)
    (mesh_fiber_pair_integral hB)) le_rfl)
```
