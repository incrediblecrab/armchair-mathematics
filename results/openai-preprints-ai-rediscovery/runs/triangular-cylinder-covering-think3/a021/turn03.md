```lean
namespace RectangularRepair

abbrev Menu (n : ℕ) := Finset (Finset (Fin n))
abbrev Plane := ℝ × ℝ

def trigger {n : ℕ} (F : Fin n → Set Plane) (U : Menu n) : Set Plane :=
  {p | ∃ a ∈ U, ∀ i ∈ a, p ∈ F i}

def leftRail {n : ℕ} (X : Set Plane) (F : Fin n → Set Plane) (U : Menu n) :=
  X \ trigger F U

def rightRail {n : ℕ} (Y : Set Plane) (G : Fin n → Set Plane) (U : Menu n) :=
  Y ∩ trigger (fun i => (G i)ᶜ) U

private theorem trigger_measurable {n : ℕ} {F : Fin n → Set Plane}
    (hF : ∀ i, MeasurableSet (F i)) (U : Menu n) : MeasurableSet (trigger F U) := by
  have he : trigger F U = ⋃ a : ↥U, ⋂ i : ↥(a.val), F i.val := by
    ext p
    constructor
    · rintro ⟨a, ha, h⟩
      exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, Set.mem_iInter.mpr (fun i => h i.val i.property)⟩
    · intro hp
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hp
      exact ⟨a.val, a.property, fun i hi => Set.mem_iInter.mp ha ⟨i, hi⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iInter fun i => hF i.val

private theorem menu_covers {n : ℕ} (X Y : Set Plane) (F G : Fin n → Set Plane)
    (U : Menu n) (t s w : ℝ) (hs : (t,s) ∈ X) (hw : (t,w) ∈ Y) :
    (t,s) ∈ leftRail X F U ∨ (t,w) ∈ rightRail Y G U ∨
      ∃ i, (t,s) ∈ F i ∧ (t,w) ∈ G i := by
  classical
  by_cases h : (t,s) ∈ trigger F U
  · obtain ⟨a, ha, hfa⟩ := h
    by_cases hr : ∃ i, (t,s) ∈ F i ∧ (t,w) ∈ G i
    · exact Or.inr (Or.inr hr)
    · exact Or.inr (Or.inl ⟨hw, a, ha, fun i hi hg => hr ⟨i, hfa i hi, hg⟩⟩)
  · exact Or.inl ⟨hs, h⟩

private theorem menu_dominates {n : ℕ} (X Y : Set Plane) (F G : Fin n → Set Plane)
    (t : ℝ) (C D : Set ℝ)
    (h : ∀ s w : ℝ, (t,s) ∈ X → (t,w) ∈ Y →
      s ∈ C ∨ w ∈ D ∨ ∃ i, (t,s) ∈ F i ∧ (t,w) ∈ G i) :
    ∃ U : Menu n, Prod.mk t ⁻¹' leftRail X F U ⊆ C ∧
      Prod.mk t ⁻¹' rightRail Y G U ⊆ D := by
  classical
  let U : Menu n := Finset.univ.filter fun a =>
    ∃ s : ℝ, (t,s) ∈ X ∧ s ∉ C ∧ ∀ i, (t,s) ∈ F i → i ∈ a
  refine ⟨U, ?_, ?_⟩
  · intro s hs
    by_contra hn
    let a := Finset.univ.filter fun i => (t,s) ∈ F i
    have ha : a ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨s, hs.1, hn, fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩⟩
    exact hs.2 ⟨a, ha, fun i hi => (Finset.mem_filter.mp hi).2⟩
  · rintro w ⟨hw, a, ha, hmiss⟩
    obtain ⟨s, hs, hnot, hsub⟩ := (Finset.mem_filter.mp ha).2
    rcases h s w hs hw with hc | hd | ⟨i, hi, hg⟩
    · exact (hnot hc).elim
    · exact hd
    · exact (hmiss i (hsub i hi) hg).elim

open scoped ENNReal

private theorem section_cost_measurable {S : Set Plane} (hS : MeasurableSet S) :
    Measurable (fun t : ℝ => (volume : Measure ℝ) (Prod.mk t ⁻¹' S)) := by
  let f := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS
  have H : Measurable (fun t : ℝ => ∫⁻ y : ℝ, f (t,y)) := hf.lintegral_prod_right'
  have he (t : ℝ) : (∫⁻ y : ℝ, f (t,y)) = volume (Prod.mk t ⁻¹' S) := by
    let E := Prod.mk t ⁻¹' S
    have hE : MeasurableSet E := hS.preimage (measurable_const.prodMk measurable_id)
    have heq : (fun y : ℝ => f (t,y)) = E.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : (t,y) ∈ S
      · have hy' : y ∈ E := hy
        simp [f, hy, hy']
      · have hy' : y ∉ E := hy
        simp [f, hy, hy']
    rw [heq, lintegral_indicator hE]
    simp [E]
  simpa only [he] using H

private theorem measurable_menu_min {I : Type*} [Fintype I] [Nonempty I]
    (p : I → ℝ → ℝ≥0∞) (hp : ∀ i, Measurable (p i)) :
    ∃ f : ℝ → I, (∀ i, MeasurableSet {t | f t = i}) ∧ ∀ t i, p (f t) t ≤ p i t := by
  classical
  have aux (S : Finset I) : ∃ f : ℝ → I, (∀ i, MeasurableSet {t | f t = i}) ∧
      ∀ t i, i ∈ S → p (f t) t ≤ p i t := by
    induction S using Finset.induction_on with
    | empty =>
      let o : I := Classical.choice ‹Nonempty I›
      refine ⟨fun _ => o, ?_, by simp⟩
      intro i
      by_cases h : o = i <;> simp [h]
    | @insert a S _ ih =>
      obtain ⟨f, hf, hmin⟩ := ih
      let T := {t | p a t ≤ p (f t) t}
      have hT : MeasurableSet T := by
        have he : T = ⋃ i, {t | f t = i} ∩ {t | p a t ≤ p i t} := by
          ext t
          constructor
          · intro h
            exact Set.mem_iUnion.mpr ⟨f t, rfl, h⟩
          · intro h
            obtain ⟨i, hi, hle⟩ := Set.mem_iUnion.mp h
            change f t = i at hi
            simpa only [T, Set.mem_setOf_eq, hi] using hle
        rw [he]
        exact MeasurableSet.iUnion fun i => (hf i).inter (measurableSet_le (hp a) (hp i))
      let g (t : ℝ) := if t ∈ T then a else f t
      refine ⟨g, ?_, ?_⟩
      · intro i
        by_cases ha : a = i
        · subst i
          have he : {t | g t = a} = T ∪ {t | f t = a} := by
            ext t
            by_cases ht : t ∈ T <;> simp [g, ht]
          rw [he]
          exact hT.union (hf _)
        · have he : {t | g t = i} = Tᶜ ∩ {t | f t = i} := by
            ext t
            by_cases ht : t ∈ T <;> simp [g, ht, ha]
          rw [he]
          exact hT.compl.inter (hf _)
      · intro t i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · by_cases ht : t ∈ T
          · simp [g, ht]
          · exact (show p (f t) t ≤ p i t from le_of_not_ge ht) |> by simpa [g, ht]
        · by_cases ht : t ∈ T
          · simpa [g, ht] using (show p a t ≤ p (f t) t from ht).trans (hmin t i hi)
          · simpa [g, ht] using hmin t i hi
  obtain ⟨f, hf, h⟩ := aux Finset.univ
  exact ⟨f, hf, fun t i => h t i (Finset.mem_univ _)⟩

/-- At height `t` the body section is `X_t × Y_t` and the paid repairs are
`F_it × G_it`. In particular a rectangular base for slope `(1,k,l)` uses
`s-k*t ∈ I` and `w-l*t ∈ J`. The returned two Borel rails complete the cover
and have *minimum* weighted section cost, even against arbitrary rail sets. -/
theorem optimal_two_rail_completion {n : ℕ} (X Y : Set Plane) (F G : Fin n → Set Plane)
    (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hF : ∀ i, MeasurableSet (F i)) (hG : ∀ i, MeasurableSet (G i))
    (v₁ v₂ : ℝ≥0∞) :
    ∃ (pick : ℝ → Menu n) (A B : Set Plane), MeasurableSet A ∧ MeasurableSet B ∧
      (∀ t s, (t,s) ∈ A ↔ (t,s) ∈ leftRail X F (pick t)) ∧
      (∀ t w, (t,w) ∈ B ↔ (t,w) ∈ rightRail Y G (pick t)) ∧
      (∀ t s w, (t,s) ∈ X → (t,w) ∈ Y → (t,s) ∈ A ∨ (t,w) ∈ B ∨
        ∃ i, (t,s) ∈ F i ∧ (t,w) ∈ G i) ∧
      ∀ (t : ℝ) (C D : Set ℝ), (∀ s w, (t,s) ∈ X → (t,w) ∈ Y →
          s ∈ C ∨ w ∈ D ∨ ∃ i, (t,s) ∈ F i ∧ (t,w) ∈ G i) →
        v₁ * volume (Prod.mk t ⁻¹' A) + v₂ * volume (Prod.mk t ⁻¹' B) ≤
          v₁ * volume C + v₂ * volume D := by
  classical
  let L := leftRail X F
  let R := rightRail Y G
  have hL (U : Menu n) : MeasurableSet (L U) := hX.diff (trigger_measurable hF U)
  have hR (U : Menu n) : MeasurableSet (R U) :=
    hY.inter (trigger_measurable (fun i => (hG i).compl) U)
  let price (U : Menu n) (t : ℝ) :=
    v₁ * volume (Prod.mk t ⁻¹' L U) + v₂ * volume (Prod.mk t ⁻¹' R U)
  have hp (U : Menu n) : Measurable (price U) :=
    (measurable_const.mul (section_cost_measurable (hL U))).add
      (measurable_const.mul (section_cost_measurable (hR U)))
  obtain ⟨pick, hpick, hmin⟩ := measurable_menu_min price hp
  let glue (H : Menu n → Set Plane) : Set Plane :=
    ⋃ U, Prod.fst ⁻¹' {t | pick t = U} ∩ H U
  have hm (H : Menu n → Set Plane) (hH : ∀ U, MeasurableSet (H U)) :
      MeasurableSet (glue H) :=
    MeasurableSet.iUnion fun U => ((hpick U).preimage measurable_fst).inter (hH U)
  have hg (H : Menu n → Set Plane) (t x : ℝ) :
      (t,x) ∈ glue H ↔ (t,x) ∈ H (pick t) := by
    constructor
    · intro h
      obtain ⟨U, hu, hx⟩ := Set.mem_iUnion.mp h
      have he : pick t = U := hu
      rwa [he]
    · intro h
      exact Set.mem_iUnion.mpr ⟨pick t, rfl, h⟩
  refine ⟨pick, glue L, glue R, hm L hL, hm R hR, hg L, hg R, ?_, ?_⟩
  · intro t s w hs hw
    rw [hg, hg]
    exact menu_covers X Y F G (pick t) t s w hs hw
  · intro t C D hc
    obtain ⟨U, hu, hv⟩ := menu_dominates X Y F G t C D hc
    have he (H : Menu n → Set Plane) :
        Prod.mk t ⁻¹' glue H = Prod.mk t ⁻¹' H (pick t) := Set.ext (hg H t)
    rw [he, he]
    apply (hmin t U).trans
    unfold price
    exact add_le_add (mul_le_mul_of_nonneg_left (measure_mono hu) (by positivity))
      (mul_le_mul_of_nonneg_left (measure_mono hv) (by positivity))

end RectangularRepair
```
