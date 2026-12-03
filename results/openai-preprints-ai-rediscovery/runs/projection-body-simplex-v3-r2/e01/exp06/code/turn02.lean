import Mathlib

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Problem

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def simplex (d : ℕ) : Set (E d) :=
  convexHull ℝ (insert 0 (range fun i : Fin d => EuclideanSpace.single i (1 : ℝ)))

def IsConvexBody {d : ℕ} (K : Set (E d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def project {d : ℕ} (u : E d) : E d →L[ℝ] E d :=
  (ℝ ∙ u)ᗮ.starProjection

noncomputable def projectionVolume {d : ℕ} (K : Set (E d)) (u : E d) : ℝ :=
  (Measure.euclideanHausdorffMeasure (d - 1) (project u '' K)).toReal

def projectionBody {d : ℕ} (K : Set (E d)) : Set (E d) :=
  {x | ∀ u : E d, ‖u‖ = 1 → ⟪u, x⟫ ≤ projectionVolume K u}

noncomputable def bodyVolume {d : ℕ} (K : Set (E d)) : ℝ := (volume K).toReal

noncomputable def ratio {d : ℕ} (K : Set (E d)) : ℝ :=
  bodyVolume (projectionBody K) / bodyVolume K ^ (d - 1)

def P : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ K : Set (E d), IsConvexBody K → ratio K ≤ ratio (simplex d)


namespace ChainNClosure

open Matrix
open scoped BigOperators

abbrev Edge := Fin 81 ⊕ Fin 7

def src : Edge → ℕ :=
  Sum.elim (fun i : Fin 81 => i.val) ![81, 81, 82, 83, 83, 84, 85]

def dst : Edge → ℕ :=
  Sum.elim (fun i : Fin 81 => i.val + 1) ![82, 83, 84, 84, 85, 0, 0]

noncomputable def weight : Edge → ℝ :=
  Sum.elim (fun _ => 5) ![2, 3, 2, 1, 2, 3, 2]

noncomputable def incidence : Matrix Edge (Fin 85) ℝ := fun e j =>
  (if src e = j.val + 1 then 1 else 0) - (if dst e = j.val + 1 then 1 else 0)

theorem weight_nonneg (e : Edge) : 0 ≤ weight e := by
  rcases e with i | i
  · exact (by norm_num : (0 : ℝ) ≤ 5)
  · fin_cases i <;> first
      | exact (by norm_num : (0 : ℝ) ≤ 2)
      | exact (by norm_num : (0 : ℝ) ≤ 3)
      | exact zero_le_one

private theorem strict_bound {a b v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hv : v * a ^ 85 = 53760 * (5 : ℝ) ^ 80) :
    86 * b ^ 84 / a ^ 85 < v / (5 / b) ^ 84 := by
  apply (lt_div_iff₀ (pow_pos (div_pos (by norm_num : (0 : ℝ) < 5) hb) 84)).2
  rw [div_pow]
  calc
    (86 * b ^ 84 / a ^ 85) * (5 ^ 84 / b ^ 84) = 86 * 5 ^ 84 / a ^ 85 := by
      field_simp [ha.ne', hb.ne']
    _ < v := (div_lt_iff₀ (pow_pos ha 85)).2 (by rw [hv]; norm_num)

theorem notP_of_blueprint
    (brightness_gram_volume : ∀ {d : ℕ}, 2 ≤ d →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (K : Set (E d)) (B : Matrix ι (Fin d) ℝ) (w : ι → ℝ),
        (∀ e, 0 ≤ w e) →
        (∀ r : Fin d → ι, (B.submatrix r id).det = 0 ∨ |(B.submatrix r id).det| = 1) →
        (∀ u : E d, ‖u‖ = 1 → 2 * ((d - 1).factorial : ℝ) * projectionVolume K u =
          ∑ e, w e * |∑ j : Fin d, B e j * u j|) →
        bodyVolume (projectionBody K) * ((d - 1).factorial : ℝ) ^ d =
          (B.transpose * Matrix.diagonal w * B).det)
    (reduced_incidence_minors : ∀ {d : ℕ} {ι : Type} (s t : ι → ℕ),
      let B : Matrix ι (Fin d) ℝ := fun e j =>
        (if s e = j.val + 1 then 1 else 0) - (if t e = j.val + 1 then 1 else 0)
      ∀ r : Fin d → ι, (B.submatrix r id).det = 0 ∨ |(B.submatrix r id).det| = 1)
    (chainN_gram : (incidence.transpose * Matrix.diagonal weight * incidence).det =
      53760 * (5 : ℝ) ^ 80)
    (chainN_geometry : ∃ K : Set (E 85), IsConvexBody K ∧
      bodyVolume K = 5 / (Nat.factorial 85 : ℝ) ∧
      ∀ u : E 85, ‖u‖ = 1 → 2 * (Nat.factorial 84 : ℝ) * projectionVolume K u =
        ∑ e, weight e * |∑ j : Fin 85, incidence e j * u j|)
    (simplex_ratio : ∀ d : ℕ, 2 ≤ d → ratio (simplex d) =
      ((d : ℝ) + 1) * (d.factorial : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) ^ d) :
    ¬ P := by
  obtain ⟨K, hK, hvol, hbrightness⟩ := chainN_geometry
  have hv := brightness_gram_volume (by decide : 2 ≤ 85) K incidence weight
    weight_nonneg (reduced_incidence_minors (d := 85) src dst) hbrightness
  rw [chainN_gram] at hv
  intro hp
  have h := hp 85 (by decide) K hK
  rw [simplex_ratio 85 (by decide)] at h
  change bodyVolume (projectionBody K) / bodyVolume K ^ 84 ≤
    ((85 : ℝ) + 1) * (Nat.factorial 85 : ℝ) ^ 84 / (Nat.factorial 84 : ℝ) ^ 85 at h
  rw [hvol, show (85 : ℝ) + 1 = 86 by norm_num] at h
  have ha : (0 : ℝ) < Nat.factorial 84 := by exact_mod_cast Nat.factorial_pos 84
  have hb : (0 : ℝ) < Nat.factorial 85 := by exact_mod_cast Nat.factorial_pos 85
  exact (not_lt_of_ge h) (strict_bound ha hb hv)

end ChainNClosure



end Problem
