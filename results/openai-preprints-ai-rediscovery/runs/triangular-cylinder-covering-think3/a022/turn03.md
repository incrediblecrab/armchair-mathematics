```lean
open scoped ENNReal

namespace RailPair

/-- Dimension pairs attainable by residual row and column sets at a common height. -/
def sizes {H X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (dx : Measure X) (dy : Measure Y) (R : H → Set X) (S : H → Set Y) :
    Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ ∃ t, ENNReal.ofReal z.1 ≤ dx (R t) ∧
    ENNReal.ofReal z.2 ≤ dy (S t)}

/-- Two moving rectangular repairs of sizes `a × c` and `b × d`, with `a ≤ b`.
Even allowing completely arbitrary motion at each height, the area of all
attainable dimension pairs is at most the sum of the repair areas plus their
common size `a * min c d`. No disjointness of the repairs is required. -/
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
    ((volume : Measure ℝ).prod volume) (sizes dx dy R S) ≤
      ENNReal.ofReal (a*c + b*d + a*min c d) := by
  let T₀ := Ioc 0 a ×ˢ Ioc 0 (c+d)
  let T₁ := Ioc a b ×ˢ Ioc 0 d
  let T₂ := Ioc b (a+b) ×ˢ Ioc 0 (min c d)
  let μ := (volume : Measure ℝ).prod volume
  have hb := ha.trans hab
  have cmp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (h : ENNReal.ofReal x ≤ ENNReal.ofReal y) : x ≤ y := by
    simpa only [ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have sub : sizes dx dy R S ⊆ (T₀ ∪ T₁) ∪ T₂ := by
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

end RailPair
```
