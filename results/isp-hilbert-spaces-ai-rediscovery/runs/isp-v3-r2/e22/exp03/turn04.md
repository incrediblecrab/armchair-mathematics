```lean
namespace PencilBlocks

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def Lower (A : X →L[ℂ] X) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ x, ‖x‖ ≤ k * ‖A x‖

theorem shift_sub_strict (S L A : X →L[ℂ] X)
    (hLS : ∀ x, L (S x) = x) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    (hc : ∃ c : X, c ≠ 0 ∧ L c = 0) (hA : ‖A‖ < 1) :
    Lower (S - A) ∧ ¬ Function.Surjective (S - A) := by
  have hd : 0 < 1 - ‖A‖ := sub_pos.mpr hA
  constructor
  · refine ⟨(1 - ‖A‖)⁻¹, inv_pos.mpr hd, fun x => ?_⟩
    have he : ‖x‖ ≤ ‖(S - A) x‖ + ‖A‖ * ‖x‖ := calc
      ‖x‖ = ‖L (S x)‖ := by rw [hLS]
      _ ≤ ‖S x‖ := hL _
      _ = ‖(S x - A x) + A x‖ := by rw [sub_add_cancel]
      _ ≤ ‖S x - A x‖ + ‖A x‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_left (A.le_opNorm x) _
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hd).mpr
    linarith
  · intro hs
    obtain ⟨c, hc0, hcL⟩ := hc
    obtain ⟨x, hx⟩ := hs c
    have hh := congrArg L hx
    change L (S x - A x) = L c at hh
    rw [map_sub, hLS, hcL, sub_eq_zero] at hh
    have hsmall : ‖x‖ ≤ ‖A‖ * ‖x‖ := calc
      ‖x‖ = ‖L (A x)‖ := congrArg norm hh
      _ ≤ _ := (hL _).trans (A.le_opNorm x)
    have hx0 : x = 0 := by
      by_contra hn
      linarith [mul_lt_mul_of_pos_right hA (norm_pos_iff.mpr hn)]
    exact hc0 (by simpa [hx0] using hx.symm)

noncomputable def diag (A : X →L[ℂ] X) (D : Y →L[ℂ] Y) :
    X × Y →L[ℂ] X × Y :=
  (A.comp (ContinuousLinearMap.fst ℂ X Y)).prod (D.comp (ContinuousLinearMap.snd ℂ X Y))

noncomputable def tri (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (D : Y →L[ℂ] Y) :
    X × Y →L[ℂ] X × Y :=
  (A.comp (ContinuousLinearMap.fst ℂ X Y) - B.comp (ContinuousLinearMap.snd ℂ X Y)).prod
    (D.comp (ContinuousLinearMap.snd ℂ X Y))

theorem block_product (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (D : Y →L[ℂ] Y) :
    (diag (ContinuousLinearMap.id ℂ X) D).comp (tri A B (ContinuousLinearMap.id ℂ Y))
      = tri A B D := by
  apply ContinuousLinearMap.ext
  intro p
  rfl

theorem block_commutes (S A : X →L[ℂ] X) (R D : Y →L[ℂ] Y) (B : Y →L[ℂ] X)
    (hA : ∀ x, S (A x) = A (S x)) (hD : ∀ y, R (D y) = D (R y))
    (hB : ∀ y, S (B y) = B (R y)) :
    (∀ p, diag S R (diag (ContinuousLinearMap.id ℂ X) D p) =
      diag (ContinuousLinearMap.id ℂ X) D (diag S R p)) ∧
    (∀ p, diag S R (tri A B (ContinuousLinearMap.id ℂ Y) p) =
      tri A B (ContinuousLinearMap.id ℂ Y) (diag S R p)) := by
  constructor
  · intro p
    exact Prod.ext rfl (hD p.2)
  · intro p
    apply Prod.ext
    · change S (A p.1 - B p.2) = A (S p.1) - B (R p.2)
      rw [map_sub, hA, hB]
    · rfl

private theorem lower_prod (F : X × Y →L[ℂ] X × Y) {a b : ℝ} (ha : 0 < a)
    (hx : ∀ p : X × Y, ‖p.1‖ ≤ a * ‖F p‖)
    (hy : ∀ p : X × Y, ‖p.2‖ ≤ b * ‖F p‖) : Lower F := by
  refine ⟨max a b, ha.trans_le (le_max_left _ _), fun p => ?_⟩
  exact max_le
    ((hx p).trans (mul_le_mul_of_nonneg_right (le_max_left a b) (norm_nonneg _)))
    ((hy p).trans (mul_le_mul_of_nonneg_right (le_max_right a b) (norm_nonneg _)))

theorem block_proper (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (D : Y →L[ℂ] Y)
    (hA : Lower A) (hD : Lower D)
    (hAn : ¬ Function.Surjective A) (hDn : ¬ Function.Surjective D) :
    let U := diag (ContinuousLinearMap.id ℂ X) D
    let V := tri A B (ContinuousLinearMap.id ℂ Y)
    (Lower U ∧ ¬ Function.Surjective U) ∧ (Lower V ∧ ¬ Function.Surjective V) := by
  let U := diag (ContinuousLinearMap.id ℂ X) D
  let V := tri A B (ContinuousLinearMap.id ℂ Y)
  change (Lower U ∧ ¬ Function.Surjective U) ∧ (Lower V ∧ ¬ Function.Surjective V)
  obtain ⟨a, ha, hax⟩ := hA
  obtain ⟨d, hd, hdy⟩ := hD
  have ux (p : X × Y) : ‖p.1‖ ≤ ‖U p‖ := le_max_left ‖p.1‖ ‖D p.2‖
  have uy (p : X × Y) : ‖D p.2‖ ≤ ‖U p‖ := le_max_right ‖p.1‖ ‖D p.2‖
  have vx (p : X × Y) : ‖A p.1 - B p.2‖ ≤ ‖V p‖ :=
    le_max_left ‖A p.1 - B p.2‖ ‖p.2‖
  have vy (p : X × Y) : ‖p.2‖ ≤ ‖V p‖ := le_max_right ‖A p.1 - B p.2‖ ‖p.2‖
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply lower_prod U (a := 1) (b := d) zero_lt_one
    · simpa only [one_mul] using ux
    · exact fun p => (hdy _).trans (mul_le_mul_of_nonneg_left (uy p) hd.le)
  · intro hs
    apply hDn
    intro y
    obtain ⟨p, hp⟩ := hs (0, y)
    exact ⟨p.2, congrArg Prod.snd hp⟩
  · have hb : 0 < 1 + ‖B‖ := by positivity
    apply lower_prod V (a := a * (1 + ‖B‖)) (b := 1) (mul_pos ha hb)
    · intro p
      have hh : ‖A p.1‖ ≤ (1 + ‖B‖) * ‖V p‖ := calc
        ‖A p.1‖ = ‖(A p.1 - B p.2) + B p.2‖ := by rw [sub_add_cancel]
        _ ≤ ‖A p.1 - B p.2‖ + ‖B p.2‖ := norm_add_le _ _
        _ ≤ ‖V p‖ + ‖B‖ * ‖V p‖ := add_le_add (vx p) ((B.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (vy p) (norm_nonneg _)))
        _ = _ := by ring
      rw [mul_assoc]
      exact (hax _).trans (mul_le_mul_of_nonneg_left hh ha.le)
    · simpa only [one_mul] using vy
  · intro hs
    apply hAn
    intro x
    obtain ⟨p, hp⟩ := hs (x, 0)
    have hp2 : p.2 = 0 := congrArg Prod.snd hp
    have hp1 : A p.1 - B p.2 = x := congrArg Prod.fst hp
    exact ⟨p.1, by simpa [hp2] using hp1⟩

end PencilBlocks
```
