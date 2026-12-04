```lean
open scoped ENNReal

namespace BipyramidOverlap

def bary (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2, 1-p.1-p.2]

def edgeFan (a b : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc a 0 ∧ z.2 ∈ Icc ((z.1/a)*b) (1-z.1/a+(z.1/a)*b)}

def fanChart (i : Fin 3) (z : ℝ × ℝ) : ℝ × ℝ :=
  ![z, z.swap, (1-z.1-z.2,z.1)] i

private def second (i : Fin 3) : Fin 3 := ![1,0,0] i
private def third (i : Fin 3) : Fin 3 := ![2,2,1] i

def poleShadow (p : Fin 3 → ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ∀ i, t*p i ≤ bary z i}

def equator : Set (ℝ × ℝ) := {z | ∀ i, 0 ≤ bary z i}

private noncomputable def fanPiece (p : Fin 3 → ℝ) (i : Fin 3) : Set (ℝ × ℝ) :=
  if p i < 0 then fanChart i ⁻¹' edgeFan (p i) (p (second i)) else ∅

-- The two projected half-bipyramids share the equator. Charge it only once.
-- The auxiliary hypotheses are exactly the three lemmas checked in turn 12
-- and the equilateral-coordinate area computation (turn 9).
theorem two_pole_shadow_area (p q : Fin 3 → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hQ : volume equator = ENNReal.ofReal (1/2 : ℝ))
    (hvis : ∀ (P x : Fin 3 → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (∀ i, t*P i ≤ x i) → (∃ i, x i < 0) →
      ∃ i, P i < 0 ∧ ∃ s ∈ Icc (0 : ℝ) 1, x i = s*P i ∧ ∀ j, s*P j ≤ x j)
    (hfan : ∀ a b : ℝ, a < 0 → volume (edgeFan a b) = ENNReal.ofReal ((-a)/2))
    (hmeas : ∀ a b : ℝ, MeasurableSet (edgeFan a b))
    (hchart : ∀ (i : Fin 3) (S : Set (ℝ × ℝ)), MeasurableSet S →
      volume (fanChart i ⁻¹' S) = volume S) :
    volume (poleShadow p ∪ poleShadow q) ≤
      ENNReal.ofReal ((1 + ∑ i, max (-p i) 0 + ∑ i, max (-q i) 0)/2) := by
  classical
  have perm (P : Fin 3 → ℝ) (i : Fin 3) :
      P i + P (second i) + P (third i) = ∑ j, P j := by
    fin_cases i <;> simp [second, third, Fin.sum_univ_three] <;> ring
  have cover (P : Fin 3 → ℝ) (H : ∑ i, P i = 1) :
      poleShadow P ⊆ equator ∪ ⋃ i, fanPiece P i := by
    rintro z ⟨t, ht, htP⟩
    by_cases hz : z ∈ equator
    · exact Or.inl hz
    · change ¬ ∀ i, 0 ≤ bary z i at hz
      push_neg at hz
      obtain ⟨i, hi, s, hs, hsi, hrest⟩ := hvis P (bary z) t ht.1 ht.2 htP hz
      apply Or.inr
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rw [fanPiece, if_pos hi]
      change fanChart i z ∈ edgeFan (P i) (P (second i))
      have hc : fanChart i z = (bary z i, bary z (second i)) := by
        fin_cases i <;> rfl
      have hsum : ∑ j, bary z j = 1 := by simp [Fin.sum_univ_three, bary]
      have hratio : bary z i / P i = s := (div_eq_iff hi.ne).mpr hsi
      rw [hc]
      change bary z i ∈ Icc (P i) 0 ∧
        bary z (second i) ∈ Icc ((bary z i / P i)*P (second i))
          (1 - bary z i / P i + (bary z i / P i)*P (second i))
      rw [hratio]
      have hlow := mul_le_mul_of_nonpos_right hs.2 hi.le
      have hup := mul_nonpos_of_nonneg_of_nonpos hs.1 hi.le
      have hP := (perm P i).trans H
      have hzsum := (perm (bary z) i).trans hsum
      refine ⟨⟨by linarith only [hsi,hlow], by linarith only [hsi,hup]⟩, hrest _, ?_⟩
      nlinarith only [hsi, hzsum, hrest (third i), congrArg (fun u : ℝ => s*u) hP]
  have cost (P : Fin 3 → ℝ) (i : Fin 3) :
      volume (fanPiece P i) = ENNReal.ofReal (max (-P i) 0 / 2) := by
    rcases lt_or_ge (P i) 0 with hi | hi
    · rw [fanPiece, if_pos hi, hchart _ _ (hmeas _ _), hfan _ _ hi,
        max_eq_left (neg_nonneg.mpr hi.le)]
    · simp [fanPiece, not_lt.mpr hi, max_eq_right (neg_nonpos.mpr hi)]
  have sumcost (P : Fin 3 → ℝ) : volume (⋃ i, fanPiece P i) ≤
      ENNReal.ofReal ((∑ i, max (-P i) 0)/2) := by
    calc
      _ ≤ ∑ i, volume (fanPiece P i) := measure_iUnion_fintype_le _ _
      _ = _ := by
        simp_rw [cost]
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have sub : poleShadow p ∪ poleShadow q ⊆
      (equator ∪ ⋃ i, fanPiece p i) ∪ ⋃ i, fanPiece q i := by
    intro z hz
    rcases hz with h | h
    · exact Or.inl (cover p hp h)
    · rcases cover q hq h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  calc
    _ ≤ _ := measure_mono sub
    _ ≤ _ := measure_union_le _ _
    _ ≤ (volume equator + volume (⋃ i, fanPiece p i)) + volume (⋃ i, fanPiece q i) :=
      add_le_add_right (measure_union_le _ _) _
    _ ≤ (volume equator + ENNReal.ofReal ((∑ i, max (-p i) 0)/2)) +
        ENNReal.ofReal ((∑ i, max (-q i) 0)/2) :=
      add_le_add (add_le_add_left (sumcost p) _) (sumcost q)
    _ = _ := by
      rw [hQ, ← ENNReal.ofReal_add (by norm_num) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end BipyramidOverlap
```
