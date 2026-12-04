```lean
namespace AffineChartThinning

private def live {ι : Type*} (D S : Finset ι) : Prop :=
  ∀ j ∈ D, j ∉ S

private noncomputable def piece {ι : Type*} (D S : Finset ι)
    (r : ℝ) (x : Cube ι) : ℝ := by
  classical
  exact if live D S then r * character S x else 0

private theorem piece_on {ι : Type*} {D S : Finset ι} (h : live D S)
    (r : ℝ) (x : Cube ι) : piece D S r x = r * character S x := by
  simp only [piece, if_pos h]

private theorem piece_off {ι : Type*} {D S : Finset ι} (h : ¬ live D S)
    (r : ℝ) (x : Cube ι) : piece D S r x = 0 := by
  simp only [piece, if_neg h]

private theorem live_insert {ι : Type*} [DecidableEq ι] {i : ι} {D S : Finset ι} :
    live (insert i D) S ↔ i ∉ S ∧ live D S := by
  simp only [live, Finset.forall_mem_insert]

private theorem piece_pair {ι : Type*} [DecidableEq ι] (D S : Finset ι)
    (i : ι) (r : ℝ) (x : Cube ι) :
    piece (insert i D) S r x + piece (insert i D) S r x =
      piece D S r x + piece D S r (cutToggle i x) := by
  by_cases h : live D S
  · by_cases hi : i ∈ S
    · have hn : ¬ live (insert i D) S := fun k => (live_insert.mp k).1 hi
      simp only [piece_off hn, piece_on h, cut_toggle_char, if_pos hi] <;> ring
    · have hk : live (insert i D) S := live_insert.mpr ⟨hi, h⟩
      simp only [piece_on hk, piece_on h, cut_toggle_char, if_neg hi, one_mul]
  · have hn : ¬ live (insert i D) S := fun k => h (live_insert.mp k).2
    simp only [piece_off hn, piece_off h]

private noncomputable def trimmed {ι κ : Type*} [Fintype κ]
    (s : κ → Finset ι) (c : κ → ℝ) (m : ℝ) (D : Finset ι) (x : Cube ι) : ℝ :=
  m + ∑ a, piece D (s a) (c a) x

private theorem trim_pair {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (c : κ → ℝ) (m : ℝ) (D : Finset ι) (i : ι) (x : Cube ι) :
    trimmed s c m (insert i D) x =
      (trimmed s c m D x + trimmed s c m D (cutToggle i x)) / 2 := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun a _ => piece_pair D (s a) i (c a) x)
  simp only [Finset.sum_add_distrib] at he
  unfold trimmed
  linarith only [he]

private theorem trim_jensen {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (c : κ → ℝ) (m : ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ u v : ℝ, φ ((u+v)/2) + φ ((u+v)/2) ≤ φ u + φ v)
    (D : Finset ι) :
    average (fun x => φ (trimmed s c m D x)) ≤
      average (fun x => φ (trimmed s c m ∅ x)) := by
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

theorem affine_chart_convex_minorant {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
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
  have hit (a : κ) : ¬ live D (s a) := by
    intro h
    have hp : pick a ∈ D := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    exact h (pick a) hp (Classical.choose_spec (hs a))
  have keep (i : ι) : live D ({i} : Finset ι) ↔ i ∉ D := by
    constructor
    · exact fun h hi => h i hi (Finset.mem_singleton_self i)
    · intro hi j hj hji
      exact hi ((Finset.mem_singleton.mp hji) ▸ hj)
  have outside (g : ι → ℝ) :
      (∑ i, if i ∉ D then g i else 0) = ∑ i ∈ Dᶜ, g i := by
    have he : Finset.univ.filter (fun i : ι => i ∉ D) = Dᶜ := by ext; simp
    rw [← he, Finset.sum_filter]
  have single (i : ι) (x : Cube ι) : character {i} x = sign (x i) := by
    simp [character]
  have leftTerm (i : ι) (x : Cube ι) : piece D {i} (w i) x =
      if i ∉ D then w i * sign (x i) else 0 := by
    by_cases h : i ∉ D
    · rw [if_pos h, piece_on ((keep i).mpr h), single]
    · rw [if_neg h, piece_off (fun k => h ((keep i).mp k))]
  have rightTerm (a : κ) (x : Cube ι) : piece D (s a) (c a) x = 0 :=
    piece_off (hit a) _ _
  have clean (x : Cube ι) : trimmed masks weights m D x =
      m + ∑ i ∈ Dᶜ, w i * sign (x i) := by
    unfold trimmed
    rw [Fintype.sum_sum_type]
    change m + ((∑ i : ι, piece D {i} (w i) x) +
      ∑ a : κ, piece D (s a) (c a) x) = _
    simp only [leftTerm, rightTerm, Finset.sum_const_zero, add_zero]
    exact congrArg (m + ·) (outside (fun i => w i * sign (x i)))
  have full (x : Cube ι) : trimmed masks weights m ∅ x =
      m + (∑ i, w i * sign (x i)) + ∑ a, c a * character (s a) x := by
    have emptyTerm (S : Finset ι) (r : ℝ) : piece ∅ S r x = r * character S x :=
      piece_on (by simp [live]) r x
    unfold trimmed
    rw [Fintype.sum_sum_type]
    change m + ((∑ i : ι, piece ∅ {i} (w i) x) +
      ∑ a : κ, piece ∅ (s a) (c a) x) = _
    simp only [emptyTerm, single, add_assoc]
  simpa only [clean, full] using trim_jensen masks weights m φ hφ D

end AffineChartThinning
```
