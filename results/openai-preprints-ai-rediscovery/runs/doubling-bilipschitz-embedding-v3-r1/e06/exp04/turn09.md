```lean
namespace BookBoundary

def Page (z R D x : ℝ) : Prop :=
  R ≤ |x| ∧ |x| ≤ D * R ∧ R ≤ |x - z| ∧ |x - z| ≤ D * R

theorem page_iff (z R D : ℝ) (hz : 0 ≤ z) (hR : 0 ≤ R) (hD : 1 ≤ D) :
    (∃ x, Page z R D x) ↔
      z ≤ (D - 1) * R ∨ (2 * R ≤ z ∧ z ≤ 2 * D * R) := by
  constructor
  · rintro ⟨x, h₁, h₂, h₃, h₄⟩
    by_cases h : x ≤ 0
    · left
      rw [abs_of_nonpos h] at h₁
      rw [abs_of_nonpos (show x - z ≤ 0 by linarith)] at h₄
      linarith
    rw [abs_of_nonneg (le_of_not_ge h)] at h₁ h₂
    by_cases h' : x ≤ z
    · rw [abs_of_nonpos (sub_nonpos.mpr h')] at h₃ h₄
      exact Or.inr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h'))] at h₃
      exact Or.inl (by linarith)
  · rintro (h | ⟨hl, hu⟩)
    · refine ⟨-R, ?_⟩
      unfold Page
      rw [abs_neg, abs_of_nonneg hR, abs_of_nonpos (show -R - z ≤ 0 by linarith)]
      have hh := mul_le_mul_of_nonneg_right hD hR
      exact ⟨le_rfl, by linarith, by linarith, by linarith⟩
    · refine ⟨z / 2, ?_⟩
      unfold Page
      rw [abs_of_nonneg (by linarith : 0 ≤ z / 2),
        abs_of_nonpos (by linarith : z / 2 - z ≤ 0)]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

def Fits {I : Type*} (R : I → ℝ) (D : ℝ) : Prop :=
  ∃ z : ℝ, 1 ≤ z ∧ z ≤ D ∧ ∃ f : I → ℝ, ∀ i, Page z (R i) D (f i)

theorem fits_iff {I : Type*} (R : I → ℝ) (D : ℝ) (hR : ∀ i, 0 ≤ R i) (hD : 1 ≤ D) :
    Fits R D ↔ ∃ z : ℝ, 1 ≤ z ∧ z ≤ D ∧
      ∀ i, z ≤ (D - 1) * R i ∨ (2 * R i ≤ z ∧ z ≤ 2 * D * R i) := by
  constructor
  · rintro ⟨z, h₁, h₂, f, hf⟩
    exact ⟨z, h₁, h₂, fun i =>
      (page_iff _ _ _ (by linarith) (hR i) hD).mp ⟨f i, hf i⟩⟩
  · rintro ⟨z, h₁, h₂, h⟩
    have hex (i : I) := (page_iff _ _ _ (by linarith : 0 ≤ z) (hR i) hD).mpr (h i)
    choose f hf using hex
    exact ⟨z, h₁, h₂, f, hf⟩

noncomputable def radius (N : ℕ) (i : Fin (2*N+1)) : ℝ :=
  ((N : ℝ) + (i.val : ℝ) + 1) / (2 * (N : ℝ))

theorem radius_half (N : ℕ) (hN : 0 < N) (i : Fin (2*N+1)) :
    1 / 2 ≤ radius N i := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  unfold radius
  apply (le_div_iff₀ (by positivity)).mpr
  have hi : (0 : ℝ) ≤ i.val := by positivity
  linarith

theorem grid_excludes (D : ℝ) (hD : 1 ≤ D) (h₃ : D < 3)
    (N : ℕ) (hN : 0 < N) (hgap : D - 1 < (3 - D) * (N : ℝ)) :
    ¬ Fits (radius N) D := by
  intro fit
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨z, hz, hz', hall⟩ := (fits_iff _ _
    (fun i => by linarith [radius_half N hN i]) hD).mp fit
  let j := ⌊(N : ℝ) * (z - 1)⌋₊
  have hlow : (j : ℝ) ≤ (N : ℝ) * (z - 1) :=
    Nat.floor_le (mul_nonneg hn.le (sub_nonneg.mpr hz))
  have hupp : (N : ℝ) * (z - 1) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have small : (j : ℝ) ≤ 2 * (N : ℝ) := by
    linarith only [hlow, mul_nonneg hn.le (show 0 ≤ 3 - z by linarith)]
  have hj : j ≤ 2*N := by exact_mod_cast small
  let i : Fin (2*N+1) := ⟨j, by omega⟩
  have eqR : 2 * (N : ℝ) * radius N i = (N : ℝ) + (j : ℝ) + 1 := by
    change 2 * (N : ℝ) * (((N : ℝ) + (j : ℝ) + 1) / (2 * (N : ℝ))) = _
    field_simp [ne_of_gt hn]
  rcases hall i with bad | ⟨bad, _⟩
  · have hh := mul_le_mul_of_nonneg_left bad (show 0 ≤ 2 * (N : ℝ) by positivity)
    have hp := mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hD)
    have hzn : (3 - D) * (N : ℝ) ≤ (3 - D) * ((N : ℝ) * z) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith only [mul_nonneg hn.le (sub_nonneg.mpr hz)]
    have he := congrArg (fun w : ℝ => (D - 1) * w) eqR
    linarith only [hh, hp, hgap, hzn, he]
  · have hh := mul_le_mul_of_nonneg_left bad hn.le
    linarith only [hh, eqR, hupp]

theorem grid_threshold (D : ℝ) (hD : 1 ≤ D) (N : ℕ) (hN : 0 < N) :
    Fits (radius N) D ↔ (3 - D) * (N : ℝ) ≤ D - 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · intro fit
    by_contra! hgap
    have hd : D < 3 := by
      by_contra! h
      have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hn.le
      linarith only [hgap, hh, hD]
    exact grid_excludes D hD hd N hN hgap fit
  · intro hc
    apply (fits_iff _ _ (fun i => by linarith [radius_half N hN i]) hD).mpr
    refine ⟨1, le_rfl, hD, fun i => Or.inl ?_⟩
    unfold radius
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hc, mul_nonneg (sub_nonneg.mpr hD)
      (show 0 ≤ (i.val : ℝ) by positivity)]

theorem rejection_count {I Z : Type*} [Fintype I] [Fintype Z]
    (R : I → ℝ) (D : ℝ) (hD : 1 ≤ D) (hR : ∀ i, 1/2 ≤ R i)
    (z : Z → ℝ) (hz : ∀ a, 1 ≤ z a ∧ z a ≤ D)
    (sep : ∀ a b, a ≠ b → ∀ i, (3-D)*R i ≤ |z a - z b|)
    (hbad : ¬ Fits R D) : Fintype.card Z ≤ Fintype.card I := by
  classical
  have reject (a : Z) : ∃ i, ¬ ∃ x, Page (z a) (R i) D x := by
    by_contra hn
    apply hbad
    have hex (i : I) : ∃ x, Page (z a) (R i) D x := by
      by_contra hx
      exact hn ⟨i, hx⟩
    choose f hf using hex
    exact ⟨z a, (hz a).1, (hz a).2, f, hf⟩
  choose f hf using reject
  have gap (a : Z) : (D-1)*R (f a) < z a ∧ z a < 2*R (f a) := by
    have H := (page_iff (z a) (R (f a)) D (by linarith [(hz a).1])
      (by linarith [hR (f a)]) hD).mpr
    have upper : z a ≤ 2*D*R (f a) := by
      have hh := mul_nonneg (show 0 ≤ D by linarith)
        (sub_nonneg.mpr (hR (f a)))
      linarith only [hh, (hz a).2]
    exact ⟨lt_of_not_ge (fun h => hf a (H (Or.inl h))),
      lt_of_not_ge (fun h => hf a (H (Or.inr ⟨h, upper⟩)))⟩
  apply Fintype.card_le_of_injective f
  intro a b hab
  by_contra hne
  obtain ⟨la, ua⟩ := gap a
  obtain ⟨lb, ub⟩ := gap b
  rw [← hab] at lb ub
  have hh : |z a - z b| < (3-D)*R (f a) :=
    abs_lt.mpr ⟨by linarith only [ub, la], by linarith only [ua, lb]⟩
  exact (not_lt_of_ge (sep a b hne (f a))) hh

theorem unbounded_page_witness (m : ℕ) (hm : 0 < m) :
    ∃ D : ℝ, 2 ≤ D ∧ D < 3 ∧ ¬ Fits (radius (4*m)) D ∧
      ∀ A : Finset (Fin (2*(4*m)+1)), A.card ≤ m →
        Fits (fun i : A => radius (4*m) i.val) D := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let e : ℝ := 1 / (2 * (m : ℝ))
  have he : 0 < e := by dsimp [e]; positivity
  have hem : e * (m : ℝ) = 1/2 := by
    dsimp [e]
    field_simp [ne_of_gt hm'] <;> ring
  have he1 : e ≤ 1 := by
    change 1 / (2 * (m : ℝ)) ≤ 1
    apply (div_le_iff₀ (by positivity)).mpr
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  have hD : 1 ≤ 3-e := by linarith
  have hN : 0 < 4*m := by omega
  have hcast : ((4*m : ℕ) : ℝ) = 4*(m : ℝ) := by push_cast <;> ring
  refine ⟨3-e, by linarith, by linarith, grid_excludes _ hD (by linarith) _ hN ?_, ?_⟩
  · rw [hcast]
    linarith only [hem, he]
  · intro A hA
    by_contra hbad
    let z (a : Fin (m+1)) : ℝ := 1 + (a.val : ℝ) / (m : ℝ)
    have hz (a : Fin (m+1)) : 1 ≤ z a ∧ z a ≤ 3-e := by
      have ha : (a.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show a.val ≤ m by omega)
      have hc : (a.val : ℝ)/(m : ℝ) ≤ 1 :=
        (div_le_iff₀ hm').mpr (by linarith only [ha])
      have hn : 0 ≤ (a.val : ℝ)/(m : ℝ) := by positivity
      dsimp only [z]
      constructor <;> linarith only [hn, hc, he1]
    have hR (i : A) : radius (4*m) i.val ≤ 2 := by
      unfold radius
      apply (div_le_iff₀ (by positivity)).mpr
      have hu : i.val.val + 1 ≤ 2*(4*m)+1 := i.val.isLt
      have hur : (i.val.val : ℝ) + 1 ≤ 2 * ((4*m : ℕ) : ℝ) + 1 := by exact_mod_cast hu
      have hh : (1 : ℝ) ≤ ((4*m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 4*m by omega)
      linarith only [hur, hh]
    have sep (a b : Fin (m+1)) (hne : a ≠ b) (i : A) :
        (3 - (3-e)) * radius (4*m) i.val ≤ |z a - z b| := by
      have hwidth : (3 - (3-e)) * radius (4*m) i.val ≤ 2*e := by
        calc
          _ = e * radius (4*m) i.val := by ring
          _ ≤ e * 2 := mul_le_mul_of_nonneg_left (hR i) he.le
          _ = _ := mul_comm ..
      apply hwidth.trans
      have g (a b : Fin (m+1)) (h : a.val < b.val) : 2*e ≤ z b - z a := by
        have hreal : (a.val : ℝ) + 1 ≤ b.val := by
          exact_mod_cast (show a.val + 1 ≤ b.val from h)
        have eq : z b - z a = ((b.val : ℝ) - a.val) / (m : ℝ) := by
          dsimp only [z]
          ring
        rw [eq, le_div_iff₀ hm']
        linarith only [hem, hreal]
      rcases lt_or_gt_of_ne hne with hab | hba
      · linarith only [g a b hab, neg_abs_le (z a - z b)]
      · exact (g b a hba).trans (le_abs_self _)
    have hcard := rejection_count (fun i : A => radius (4*m) i.val) (3-e) hD
      (fun i => radius_half _ hN i.val) z hz sep hbad
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega

end BookBoundary
```
