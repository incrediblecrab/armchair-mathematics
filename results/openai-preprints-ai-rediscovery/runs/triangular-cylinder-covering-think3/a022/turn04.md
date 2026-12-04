```lean
open scoped ENNReal

namespace RailPair

def sizes {H X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (dx : Measure X) (dy : Measure Y) (R : H → Set X) (S : H → Set Y) :
    Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ ∃ t, ENNReal.ofReal z.1 ≤ dx (R t) ∧
    ENNReal.ofReal z.2 ≤ dy (S t)}

private def stairs (a b c d : ℝ) : Set (ℝ × ℝ) :=
  ((Ioc 0 a ×ˢ Ioc 0 (c+d)) ∪ (Ioc a b ×ˢ Ioc 0 d)) ∪
    (Ioc b (a+b) ×ˢ Ioc 0 (min c d))

private theorem sizes_subset_stairs
    {H X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (dx : Measure X) (dy : Measure Y)
    (R F₀ F₁ : H → Set X) (S G₀ G₁ : H → Set Y)
    (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hF₀ : ∀ t, dx (F₀ t) ≤ ENNReal.ofReal a)
    (hF₁ : ∀ t, dx (F₁ t) ≤ ENNReal.ofReal b)
    (hG₀ : ∀ t, dy (G₀ t) ≤ ENNReal.ofReal c)
    (hG₁ : ∀ t, dy (G₁ t) ≤ ENNReal.ofReal d)
    (hcov : ∀ t, ∀ x ∈ R t, ∀ y ∈ S t,
      (x ∈ F₀ t ∧ y ∈ G₀ t) ∨ (x ∈ F₁ t ∧ y ∈ G₁ t)) :
    sizes dx dy R S ⊆ stairs a b c d := by
  have hb := ha.trans hab
  have cmp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (h : ENNReal.ofReal x ≤ ENNReal.ofReal y) : x ≤ y := by
    simpa only [ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rintro ⟨p,q⟩ ⟨hp,hq,t,hpR,hqS⟩
  obtain ⟨x₀,hx₀⟩ : (R t).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hpR
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hp)) hpR
  obtain ⟨y₀,hy₀⟩ : (S t).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hqS
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hq)) hqS
  have hu : R t ⊆ F₀ t ∪ F₁ t := by
    intro x hx
    rcases hcov t x hx y₀ hy₀ with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hv : S t ⊆ G₀ t ∪ G₁ t := by
    intro y hy
    rcases hcov t x₀ hx₀ y hy with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  have hpab : p ≤ a+b := by
    apply cmp hp.le (add_nonneg ha hb)
    rw [ENNReal.ofReal_add ha hb]
    exact hpR.trans ((measure_mono hu).trans
      ((measure_union_le _ _).trans (add_le_add (hF₀ t) (hF₁ t))))
  have hqcd : q ≤ c+d := by
    apply cmp hq.le (add_nonneg hc hd)
    rw [ENNReal.ofReal_add hc hd]
    exact hqS.trans ((measure_mono hv).trans
      ((measure_union_le _ _).trans (add_le_add (hG₀ t) (hG₁ t))))
  by_cases hpa : p ≤ a
  · exact Or.inl (Or.inl ⟨⟨hp,hpa⟩,⟨hq,hqcd⟩⟩)
  have hmiss₀ : ¬ R t ⊆ F₀ t :=
    fun h => hpa (cmp hp.le ha (hpR.trans ((measure_mono h).trans (hF₀ t))))
  obtain ⟨x,hx,h₀⟩ := Set.not_subset.mp hmiss₀
  have hsub₁ : S t ⊆ G₁ t := fun y hy =>
    ((hcov t x hx y hy).resolve_left (fun h => h₀ h.1)).2
  have hqd := cmp hq.le hd (hqS.trans ((measure_mono hsub₁).trans (hG₁ t)))
  by_cases hpb : p ≤ b
  · exact Or.inl (Or.inr ⟨⟨lt_of_not_ge hpa,hpb⟩,⟨hq,hqd⟩⟩)
  have hmiss₁ : ¬ R t ⊆ F₁ t :=
    fun h => hpb (cmp hp.le hb (hpR.trans ((measure_mono h).trans (hF₁ t))))
  obtain ⟨x',hx',h₁⟩ := Set.not_subset.mp hmiss₁
  have hsub₀ : S t ⊆ G₀ t := fun y hy =>
    ((hcov t x' hx' y hy).resolve_right (fun h => h₁ h.1)).2
  have hqc := cmp hq.le hc (hqS.trans ((measure_mono hsub₀).trans (hG₀ t)))
  exact Or.inr ⟨⟨lt_of_not_ge hpb,hpab⟩,⟨hq,le_min hqc hqd⟩⟩

theorem two_repair_size_area
    {H X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (dx : Measure X) (dy : Measure Y)
    (R F₀ F₁ : H → Set X) (S G₀ G₁ : H → Set Y)
    (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hF₀ : ∀ t, dx (F₀ t) ≤ ENNReal.ofReal a)
    (hF₁ : ∀ t, dx (F₁ t) ≤ ENNReal.ofReal b)
    (hG₀ : ∀ t, dy (G₀ t) ≤ ENNReal.ofReal c)
    (hG₁ : ∀ t, dy (G₁ t) ≤ ENNReal.ofReal d)
    (hcov : ∀ t, ∀ x ∈ R t, ∀ y ∈ S t,
      (x ∈ F₀ t ∧ y ∈ G₀ t) ∨ (x ∈ F₁ t ∧ y ∈ G₁ t)) :
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) (sizes dx dy R S) ≤
      ENNReal.ofReal (a*c + b*d + a*min c d) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let T₀ := Ioc 0 a ×ˢ Ioc 0 (c+d)
  let T₁ := Ioc a b ×ˢ Ioc 0 d
  let T₂ := Ioc b (a+b) ×ˢ Ioc 0 (min c d)
  have sub := sizes_subset_stairs dx dy R F₀ F₁ S G₀ G₁ a b c d
    ha hab hc hd hF₀ hF₁ hG₀ hG₁ hcov
  have rect (l h k : ℝ) :
      μ (Ioc l h ×ˢ Ioc 0 k) = ENNReal.ofReal (h-l) * ENNReal.ofReal k := by
    simp [μ, Measure.prod_prod, Real.volume_Ioc]
  have h₀ : μ T₀ = ENNReal.ofReal a * ENNReal.ofReal (c+d) := by
    simpa [T₀] using rect 0 a (c+d)
  have h₁ : μ T₁ = ENNReal.ofReal (b-a) * ENNReal.ofReal d := rect a b d
  have h₂ : μ T₂ = ENNReal.ofReal a * ENNReal.ofReal (min c d) := by
    simpa [T₂] using rect b (a+b) (min c d)
  calc
    μ (sizes dx dy R S) ≤ μ ((T₀ ∪ T₁) ∪ T₂) := measure_mono sub
    _ ≤ μ T₀ + μ T₁ + μ T₂ :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = ENNReal.ofReal (a*c + b*d + a*min c d) := by
      rw [h₀,h₁,h₂, show a*c + b*d + a*min c d =
        a*(c+d) + (b-a)*d + a*min c d by ring]
      have hA := mul_nonneg ha (add_nonneg hc hd)
      have hB := mul_nonneg (sub_nonneg.mpr hab) hd
      rw [ENNReal.ofReal_add (add_nonneg hA hB) (mul_nonneg ha (le_min hc hd)),
        ENNReal.ofReal_add hA hB, ENNReal.ofReal_mul ha,
        ENNReal.ofReal_mul (sub_nonneg.mpr hab), ENNReal.ofReal_mul ha]

private def shearRect (v l h k : ℝ) : Set (ℝ × ℝ) :=
  {z | v*z.1 + z.2 ∈ Ioc l h ∧ z.2 ∈ Ioc 0 k}

private theorem shearRect_measurable (v l h k : ℝ) : MeasurableSet (shearRect v l h k) :=
  (measurableSet_Ioc.preimage
    (show Measurable (fun z : ℝ × ℝ => v*z.1+z.2) by fun_prop)).inter
    (measurableSet_Ioc.preimage measurable_snd)

private theorem shearRect_volume (v l h k : ℝ) (hv : 0 < v) (hlh : l ≤ h) :
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) (shearRect v l h k) =
      ENNReal.ofReal ((h-l)/v*k) := by
  classical
  calc
    _ = ∫⁻ y : ℝ, volume ((fun t : ℝ => (t,y)) ⁻¹' shearRect v l h k) := by
      first
      | exact Measure.prod_apply_symm (shearRect_measurable v l h k)
      | exact?
    _ = ∫⁻ y : ℝ, (Ioc 0 k).indicator
        (fun _ : ℝ => ENNReal.ofReal ((h-l)/v)) y := by
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ Ioc 0 k
      · have he : (fun t : ℝ => (t,y)) ⁻¹' shearRect v l h k =
            Ioc ((l-y)/v) ((h-y)/v) := by
          ext t
          change ((l < v*t+y ∧ v*t+y ≤ h) ∧ y ∈ Ioc 0 k) ↔
            ((l-y)/v < t ∧ t ≤ (h-y)/v)
          rw [and_iff_left hy, div_lt_iff₀ hv, le_div_iff₀ hv]
          constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
        rw [he, Real.volume_Ioc, Set.indicator_of_mem hy,
          show (h-y)/v-(l-y)/v = (h-l)/v by ring]
      · have he : (fun t : ℝ => (t,y)) ⁻¹' shearRect v l h k = ∅ := by
          ext t
          change (v*t+y ∈ Ioc l h ∧ y ∈ Ioc 0 k) ↔ False
          simp [hy]
        rw [he, measure_empty, Set.indicator_of_notMem hy]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioc,
        ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr hlh) hv.le)]
      simp [Real.volume_Ioc, mul_comm]

/-- The diagonal of slope one in dimension space detects the saving over the
cheaper full rail. For the tetrahedral sections of widths `1+t` and `1-t`,
two rectangular repairs can save at most half the area of their size staircase. -/
theorem two_repair_tetrahedron_saving
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (dx : Measure X) (dy : Measure Y)
    (R F₀ F₁ : ℝ → Set X) (S G₀ G₁ : ℝ → Set Y)
    (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hF₀ : ∀ t, dx (F₀ t) ≤ ENNReal.ofReal a)
    (hF₁ : ∀ t, dx (F₁ t) ≤ ENNReal.ofReal b)
    (hG₀ : ∀ t, dy (G₀ t) ≤ ENNReal.ofReal c)
    (hG₁ : ∀ t, dy (G₁ t) ≤ ENNReal.ofReal d)
    (hcov : ∀ t, ∀ x ∈ R t, ∀ y ∈ S t,
      (x ∈ F₀ t ∧ y ∈ G₀ t) ∨ (x ∈ F₁ t ∧ y ∈ G₁ t))
    (r s : ℝ → ℝ) (hr : ∀ t, 0 ≤ r t) (hs : ∀ t, 0 ≤ s t)
    (hR : ∀ t ∈ Icc (-1 : ℝ) 1, ENNReal.ofReal (1+t-r t) ≤ dx (R t))
    (hS : ∀ t ∈ Icc (-1 : ℝ) 1, ENNReal.ofReal (1-t-s t) ≤ dy (S t)) :
    (∫⁻ t : ℝ, ENNReal.ofReal (1-|t|-(r t+s t))) ≤
      ENNReal.ofReal ((a*c + b*d + a*min c d)/2) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let U := (shearRect 2 0 a (c+d) ∪ shearRect 2 a b d) ∪ shearRect 2 b (a+b) (min c d)
  have hU : MeasurableSet U := ((shearRect_measurable ..).union
    (shearRect_measurable ..)).union (shearRect_measurable ..)
  have hstairs := sizes_subset_stairs dx dy R F₀ F₁ S G₀ G₁ a b c d
    ha hab hc hd hF₀ hF₁ hG₀ hG₁ hcov
  have fiber (t : ℝ) :
      ENNReal.ofReal (1-|t|-(r t+s t)) ≤ volume (Prod.mk t ⁻¹' U) := by
    let g := 1-|t|-(r t+s t)
    change ENNReal.ofReal g ≤ _
    by_cases hg : 0 < g
    · have hlt : |t| < 1 := by dsimp [g] at hg; linarith [hr t, hs t]
      have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
      let o := max (-2*t) 0
      have hx₀ : 0 ≤ 2*t+o := by
        dsimp only [o]
        linarith only [le_max_left (-2*t) (0 : ℝ)]
      have hy₀ : 0 ≤ o := le_max_right _ _
      have hxy : 2*t+(o+g) ≤ 1+t-r t ∧ o+g ≤ 1-t-s t := by
        dsimp only [o,g]
        by_cases hp : 0 ≤ t
        · rw [max_eq_right (by linarith : -2*t ≤ 0), abs_of_nonneg hp]
          constructor <;> linarith [hr t, hs t]
        · have hn := (lt_of_not_ge hp).le
          rw [max_eq_left (by linarith : 0 ≤ -2*t), abs_of_nonpos hn]
          constructor <;> linarith [hr t, hs t]
      have sub : Ioc o (o+g) ⊆ Prod.mk t ⁻¹' U := by
        intro y hy
        obtain ⟨hl,hh⟩ := hy
        have hx : 2*t+y ≤ 1+t-r t := by linarith only [hh,hxy.1]
        have hm : (2*t+y,y) ∈ sizes dx dy R S :=
          ⟨by linarith only [hx₀,hl], by linarith only [hy₀,hl], t,
            (ENNReal.ofReal_le_ofReal hx).trans (hR t ht),
            (ENNReal.ofReal_le_ofReal (hh.trans hxy.2)).trans (hS t ht)⟩
        exact hstairs hm
      simpa [Real.volume_Ioc] using (measure_mono (μ := (volume : Measure ℝ)) sub)
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hg)]
      exact bot_le
  calc
    _ ≤ ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' U) := lintegral_mono fiber
    _ = μ U := (Measure.prod_apply hU).symm
    _ ≤ μ (shearRect 2 0 a (c+d)) + μ (shearRect 2 a b d) +
        μ (shearRect 2 b (a+b) (min c d)) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = _ := by
      dsimp only [μ]
      rw [shearRect_volume 2 0 a (c+d) (by norm_num) ha,
        shearRect_volume 2 a b d (by norm_num) hab,
        shearRect_volume 2 b (a+b) (min c d) (by norm_num) (by linarith),
        sub_zero, show a+b-b = a by ring]
      have hA : 0 ≤ a/2*(c+d) := by positivity
      have hB := mul_nonneg (div_nonneg (sub_nonneg.mpr hab) (by norm_num : (0:ℝ) ≤ 2)) hd
      have hC := mul_nonneg (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2)) (le_min hc hd)
      rw [← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_add (add_nonneg hA hB) hC]
      congr 1 <;> ring

end RailPair
```
