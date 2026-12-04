```lean
namespace AffineChartThinning

private noncomputable def trimmed {ι κ : Type*} [Fintype κ]
    (s : κ → Finset ι) (c : κ → ℝ) (m : ℝ) (D : Finset ι) (x : Cube ι) : ℝ := by
  classical
  exact m + ∑ a, if (∀ j ∈ D, j ∉ s a) then c a * character (s a) x else 0

private theorem trim_pair {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (c : κ → ℝ) (m : ℝ) (D : Finset ι) (i : ι) (x : Cube ι) :
    trimmed s c m (insert i D) x =
      (trimmed s c m D x + trimmed s c m D (cutToggle i x)) / 2 := by
  classical
  let v (a : κ) (B : Finset ι) (y : Cube ι) : ℝ :=
    if (∀ j ∈ B, j ∉ s a) then c a * character (s a) y else 0
  have term (a : κ) :
      v a (insert i D) x + v a (insert i D) x =
        v a D x + v a D (cutToggle i x) := by
    dsimp only [v]
    simp only [Finset.forall_mem_insert, cut_toggle_char]
    by_cases h : ∀ j ∈ D, j ∉ s a <;> by_cases hi : i ∈ s a <;>
      simp [h, hi] <;> ring
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => term a)
  simp only [Finset.sum_add_distrib] at he
  change m + (∑ a, v a (insert i D) x) =
    ((m + ∑ a, v a D x) + (m + ∑ a, v a D (cutToggle i x))) / 2
  linarith only [he]

private theorem trim_jensen {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : κ → Finset ι) (c : κ → ℝ) (m : ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ u v : ℝ, φ ((u+v)/2) + φ ((u+v)/2) ≤ φ u + φ v)
    (D : Finset ι) :
    average (fun x => φ (trimmed s c m D x)) ≤
      average (fun x => φ (trimmed s c m ∅ x)) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact le_rfl
  | @insert i D _ ih =>
    let F (x : Cube ι) := φ (trimmed s c m D x)
    let G (x : Cube ι) := φ (trimmed s c m (insert i D) x)
    have pt (x : Cube ι) : G x + G x ≤ F x + F (cutToggle i x) := by
      simpa only [G, F, trim_pair s c m D i x] using
        hφ (trimmed s c m D x) (trimmed s c m D (cutToggle i x))
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pt x)
    simp only [Finset.sum_add_distrib, (cutToggle i).sum_comp F] at hh
    refine le_trans ?_ ih
    change average G ≤ average F
    unfold average
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hh]

/-- In a systematic affine chart, discard at most one independent coordinate per
nonconstant parity output. The remaining independent sum is a lower bound in
convex order for the full score, simultaneously for all coordinate weights.
In particular exponential tests can be used even for a cover of only one color. -/
theorem affine_chart_convex_minorant {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : κ → Finset ι) (hs : ∀ a, (s a).Nonempty) :
    ∃ D : Finset ι, D.card ≤ Fintype.card κ ∧
      ∀ (w : ι → ℝ) (c : κ → ℝ) (m : ℝ) (φ : ℝ → ℝ),
        (∀ u v : ℝ, φ ((u+v)/2) + φ ((u+v)/2) ≤ φ u + φ v) →
        average (fun x : Cube ι => φ (m + ∑ i ∈ Dᶜ, w i * sign (x i))) ≤
          average (fun x : Cube ι => φ (m + (∑ i, w i * sign (x i)) +
            ∑ a, c a * character (s a) x)) := by
  classical
  let pick (a : κ) : ι := Classical.choose (hs a)
  let D := Finset.univ.image pick
  refine ⟨D, ?_, ?_⟩
  · simpa only [D, Finset.card_univ] using
      (Finset.card_image_le : (Finset.univ.image pick).card ≤ (Finset.univ : Finset κ).card)
  intro w c m φ hφ
  let masks : ι ⊕ κ → Finset ι := Sum.elim (fun i => {i}) s
  let weights : ι ⊕ κ → ℝ := Sum.elim w c
  have hit (a : κ) : ¬ (∀ j ∈ D, j ∉ s a) := by
    intro h
    have hp : pick a ∈ D := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    exact h (pick a) hp (Classical.choose_spec (hs a))
  have keep (i : ι) : (∀ j ∈ D, j ∉ ({i} : Finset ι)) ↔ i ∉ D := by
    constructor
    · exact fun h hi => h i hi (Finset.mem_singleton_self i)
    · intro hi j hj hji
      have e : j = i := Finset.mem_singleton.mp hji
      exact hi (e ▸ hj)
  have outside (g : ι → ℝ) :
      (∑ i, if i ∉ D then g i else 0) = ∑ i ∈ Dᶜ, g i := by
    have he : Finset.univ.filter (fun i : ι => i ∉ D) = Dᶜ := by ext; simp
    rw [← he, Finset.sum_filter]
  have single (i : ι) (x : Cube ι) : character {i} x = sign (x i) := by
    simp [character]
  have clean (x : Cube ι) : trimmed masks weights m D x =
      m + ∑ i ∈ Dᶜ, w i * sign (x i) := by
    unfold trimmed
    rw [Fintype.sum_sum_type]
    change m + ((∑ i : ι, if (∀ j ∈ D, j ∉ ({i} : Finset ι)) then
        w i * character {i} x else 0) +
      (∑ a : κ, if (∀ j ∈ D, j ∉ s a) then c a * character (s a) x else 0)) = _
    simp only [keep, hit, ite_false, single, Finset.sum_const_zero, add_zero]
    exact congrArg (m + ·) (outside (fun i => w i * sign (x i)))
  have full (x : Cube ι) : trimmed masks weights m ∅ x =
      m + (∑ i, w i * sign (x i)) + ∑ a, c a * character (s a) x := by
    simp [trimmed, Fintype.sum_sum_type, masks, weights, single, add_assoc]
  simpa only [clean, full] using trim_jensen masks weights m φ hφ D

end AffineChartThinning
```
