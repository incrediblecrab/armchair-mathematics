```lean
namespace RectangularTiltRepair

open scoped ENNReal

abbrev Chart := ℝ × ℝ
abbrev Menu (n : ℕ) := Finset (Finset (Fin n))

variable {n : ℕ}

/-- At height `x` the body is `X_x × Y_x`. Tilt `i` covers the rectangle
`Uᵢ_x × Vᵢ_x`. The two additional rails have bases `R` and `C`. -/
def Repairs (X Y : Set Chart) (U V : Fin n → Set Chart) (R C : Set Chart) : Prop :=
  ∀ x s t : ℝ, (x,s) ∈ X → (x,t) ∈ Y →
    (x,s) ∈ R ∨ (x,t) ∈ C ∨ ∃ i, (x,s) ∈ U i ∧ (x,t) ∈ V i

private def rows (X : Set Chart) (U : Fin n → Set Chart) (F : Menu n) : Set Chart :=
  {p | p ∈ X ∧ ¬ ∃ S ∈ F, ∀ i ∈ S, p ∈ U i}

private def cols (Y : Set Chart) (V : Fin n → Set Chart) (F : Menu n) : Set Chart :=
  {p | p ∈ Y ∧ ∃ S ∈ F, ∀ i ∈ S, p ∉ V i}

noncomputable def width (B : Set Chart) (x : ℝ) : ℝ≥0∞ :=
  volume (Prod.mk x ⁻¹' B)

noncomputable def menuPrice (X Y : Set Chart) (U V : Fin n → Set Chart)
    (F : Menu n) (x : ℝ) : ℝ≥0∞ :=
  width (rows X U F) x + width (cols Y V F) x

private theorem rows_meas {X : Set Chart} {U : Fin n → Set Chart}
    (hX : MeasurableSet X) (hU : ∀ i, MeasurableSet (U i)) (F : Menu n) :
    MeasurableSet (rows X U F) := by
  classical
  have he : rows X U F = X \ ⋃ S : ↥F, ⋂ i : ↥(S.val), U i.val := by
    ext p
    simp [rows, Set.mem_iUnion, Set.mem_iInter, Subtype.exists, Subtype.forall]
  rw [he]
  exact hX.diff (MeasurableSet.iUnion fun S => MeasurableSet.iInter fun i => hU i.val)

private theorem cols_meas {Y : Set Chart} {V : Fin n → Set Chart}
    (hY : MeasurableSet Y) (hV : ∀ i, MeasurableSet (V i)) (F : Menu n) :
    MeasurableSet (cols Y V F) := by
  classical
  have he : cols Y V F = Y ∩ ⋃ S : ↥F, ⋂ i : ↥(S.val), (V i.val)ᶜ := by
    ext p
    simp [cols, Set.mem_iUnion, Set.mem_iInter, Subtype.exists, Subtype.forall]
  rw [he]
  exact hY.inter (MeasurableSet.iUnion fun S =>
    MeasurableSet.iInter fun i => (hV i.val).compl)

private theorem menu_repairs (X Y : Set Chart) (U V : Fin n → Set Chart) (F : Menu n) :
    Repairs X Y U V (rows X U F) (cols Y V F) := by
  classical
  intro x s t hx hy
  by_cases hr : (x,s) ∈ rows X U F
  · exact Or.inl hr
  right
  have hex : ∃ S ∈ F, ∀ i ∈ S, (x,s) ∈ U i := by
    by_contra hn
    exact hr ⟨hx, hn⟩
  obtain ⟨S,hS,hs⟩ := hex
  by_cases h : ∃ i ∈ S, (x,t) ∈ V i
  · obtain ⟨i,hi,hv⟩ := h
    exact Or.inr ⟨i,hs i hi,hv⟩
  · exact Or.inl ⟨hy,S,hS,fun i hi hv => h ⟨i,hi,hv⟩⟩

private theorem menu_dominates_slice {X Y R C : Set Chart} {U V : Fin n → Set Chart}
    (H : Repairs X Y U V R C) (x : ℝ) :
    ∃ F : Menu n,
      Prod.mk x ⁻¹' rows X U F ⊆ Prod.mk x ⁻¹' R ∧
      Prod.mk x ⁻¹' cols Y V F ⊆ Prod.mk x ⁻¹' C := by
  classical
  let sig (s : ℝ) := Finset.univ.filter fun i : Fin n => (x,s) ∈ U i
  have hsig (s : ℝ) (i : Fin n) : i ∈ sig s ↔ (x,s) ∈ U i := by simp [sig]
  let F : Menu n := Finset.univ.filter fun S =>
    ∃ s : ℝ, (x,s) ∈ X ∧ (x,s) ∉ R ∧ sig s = S
  refine ⟨F, ?_, ?_⟩
  · intro s hs
    change (x,s) ∈ rows X U F at hs
    change (x,s) ∈ R
    by_contra hn
    have hm : sig s ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,hs.1,hn,rfl⟩
    exact hs.2 ⟨sig s,hm,fun i hi => (hsig s i).mp hi⟩
  · intro t ht
    change (x,t) ∈ cols Y V F at ht
    obtain ⟨hy,S,hS,hn⟩ := ht
    obtain ⟨s,hx,hr,he⟩ := (Finset.mem_filter.mp hS).2
    rcases H x s t hx hy with h | h | ⟨i,hu,hv⟩
    · exact (hr h).elim
    · exact h
    · exact (hn i (he ▸ (hsig s i).mpr hu) hv).elim

private theorem width_meas {B : Set Chart} (hB : MeasurableSet B) :
    Measurable (width B) := by
  unfold width
  first
  | exact measurable_measure_prodMk_left hB
  | exact measurable_measure_prodMk_left (volume : Measure ℝ) hB
  | exact?

private theorem sum_width {A B : Set Chart} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    volume A + volume B = ∫⁻ x, width A x + width B x := by
  have ha : volume A = ∫⁻ x, width A x := Measure.prod_apply hA
  have hb : volume B = ∫⁻ x, width B x := Measure.prod_apply hB
  rw [ha,hb,lintegral_add_left (width_meas hA)]

private theorem finite_selector {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → ℝ → ℝ≥0∞) (hp : ∀ i, Measurable (p i)) :
    ∃ k : ℝ → ι, (∀ i, MeasurableSet {x | k x = i}) ∧
      ∀ x i, p (k x) x ≤ p i x := by
  classical
  let b : ι := Classical.choice ‹Nonempty ι›
  have aux (S : Finset ι) : ∃ k : ℝ → ι,
      (∀ i, MeasurableSet {x | k x = i}) ∧ Measurable (fun x => p (k x) x) ∧
      ∀ x i, i ∈ S → p (k x) x ≤ p i x := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => b, ?_, hp b, by simp⟩
      intro i
      by_cases h : b = i <;> simp [h]
    | @insert a S ha ih =>
      obtain ⟨k,hk,hp₀,hmin⟩ := ih
      let E := {x : ℝ | p a x ≤ p (k x) x}
      have hE : MeasurableSet E := measurableSet_le (hp a) hp₀
      let j (x : ℝ) := if x ∈ E then a else k x
      have he (x : ℝ) : p (j x) x = min (p a x) (p (k x) x) := by
        by_cases h : p a x ≤ p (k x) x
        · simp [j,E,h,min_eq_left h]
        · simp [j,E,h,min_eq_right (le_of_not_ge h)]
      refine ⟨j, ?_, ?_, ?_⟩
      · intro i
        have hconst : MeasurableSet {x : ℝ | a = i} := by
          by_cases h : a = i <;> simp [h]
        have hj : {x | j x = i} =
            (E ∩ {x : ℝ | a = i}) ∪ (Eᶜ ∩ {x | k x = i}) := by
          ext x
          by_cases h : x ∈ E <;> simp [j,h]
        rw [hj]
        exact (hE.inter hconst).union (hE.compl.inter (hk i))
      · simp only [he]
        exact (hp a).min hp₀
      · intro x i hi
        rw [he]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hmin x i hi)
  obtain ⟨k,hk,_,hmin⟩ := aux Finset.univ
  exact ⟨k,hk,fun x i => hmin x i (Finset.mem_univ i)⟩

/-- Exact cheapest two-rail completion of fixed rectangular tilted footprints.
In particular, choosing `U i` by an interval test on `s - kᵢ*x` and `V i`
by an interval test on `t - lᵢ*x` allows incompatible mixed tilts together.
The finite minimum inside the integral prices an attained, one-fold Borel
repair, not a fractional cover. -/
theorem optimal_two_rail_repair (X Y : Set Chart) (U V : Fin n → Set Chart)
    (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hU : ∀ i, MeasurableSet (U i)) (hV : ∀ i, MeasurableSet (V i)) :
    ∃ R C : Set Chart, MeasurableSet R ∧ MeasurableSet C ∧ Repairs X Y U V R C ∧
      volume R + volume C = (∫⁻ x, ⨅ F : Menu n, menuPrice X Y U V F x) ∧
      ∀ R' C' : Set Chart, MeasurableSet R' → MeasurableSet C' →
        Repairs X Y U V R' C' → volume R + volume C ≤ volume R' + volume C' := by
  classical
  have hp (F : Menu n) : Measurable (menuPrice X Y U V F) :=
    (width_meas (rows_meas hX hU F)).add (width_meas (cols_meas hY hV F))
  obtain ⟨k,hk,hmin⟩ := finite_selector (menuPrice X Y U V) hp
  let paste (B : Menu n → Set Chart) : Set Chart :=
    ⋃ F, (Prod.fst ⁻¹' {x | k x = F}) ∩ B F
  have hpaste (B : Menu n → Set Chart) (hB : ∀ F, MeasurableSet (B F)) :
      MeasurableSet (paste B) :=
    MeasurableSet.iUnion fun F => ((hk F).preimage measurable_fst).inter (hB F)
  have hmem (B : Menu n → Set Chart) (x s : ℝ) :
      (x,s) ∈ paste B ↔ (x,s) ∈ B (k x) := by
    constructor
    · intro h
      obtain ⟨F,hF⟩ := Set.mem_iUnion.mp h
      have he : k x = F := hF.1
      simpa only [he] using hF.2
    · exact fun h => Set.mem_iUnion.mpr ⟨k x,rfl,h⟩
  have hw (B : Menu n → Set Chart) (x : ℝ) :
      width (paste B) x = width (B (k x)) x :=
    congrArg (fun S : Set ℝ => volume S) (Set.ext fun y => hmem B x y)
  let R := paste (rows X U)
  let C := paste (cols Y V)
  have hR : MeasurableSet R := hpaste _ (rows_meas hX hU)
  have hC : MeasurableSet C := hpaste _ (cols_meas hY hV)
  have hcov : Repairs X Y U V R C := by
    intro x s t hx hy
    rcases menu_repairs X Y U V (k x) x s t hx hy with h | h | h
    · exact Or.inl ((hmem _ x s).mpr h)
    · exact Or.inr (Or.inl ((hmem _ x t).mpr h))
    · exact Or.inr (Or.inr h)
  have hval : volume R + volume C = ∫⁻ x, ⨅ F : Menu n, menuPrice X Y U V F x := by
    rw [sum_width hR hC]
    apply lintegral_congr
    intro x
    change width (paste (rows X U)) x + width (paste (cols Y V)) x = _
    rw [hw,hw]
    exact le_antisymm (le_iInf (hmin x)) (iInf_le _ (k x))
  refine ⟨R,C,hR,hC,hcov,hval,?_⟩
  intro R' C' hR' hC' H
  rw [hval,sum_width hR' hC']
  apply lintegral_mono
  intro x
  obtain ⟨F,hr,hc⟩ := menu_dominates_slice H x
  exact (iInf_le (fun G : Menu n => menuPrice X Y U V G x) F).trans
    (add_le_add (measure_mono hr) (measure_mono hc))

end RectangularTiltRepair
```
