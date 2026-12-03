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


open scoped BigOperators

private def cnCell {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x | x ∈ Icc 0 1 ∧ StrictMono (x ∘ p)}

private theorem cnCellMeas {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurableSet (cnCell p) := by
  unfold cnCell
  simp only [Set.setOf_and, StrictMono, Set.setOf_forall]
  exact isClosed_Icc.measurableSet.inter
    (.iInter fun i => .iInter fun j => .iInter fun _ =>
      (isOpen_lt (continuous_apply (p i)) (continuous_apply (p j))).measurableSet)

private theorem cnInjAE (n : ℕ) :
    ∀ᵐ x : Fin n → ℝ, Function.Injective x := by
  have h (i j : Fin n) (hij : i ≠ j) :
      ∀ᵐ x : Fin n → ℝ, x i ≠ x j := by
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i - LinearMap.proj j
    have hk : LinearMap.ker L ≠ ⊤ := by
      intro he
      have hm : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := by rw [he]; trivial
      simpa [L, LinearMap.mem_ker, Pi.single_eq_of_ne hij.symm] using hm
    simpa [ae_iff, L, LinearMap.mem_ker, sub_eq_zero] using
      volume.addHaar_submodule _ hk
  have hh : ∀ᵐ x : Fin n → ℝ, ∀ i j : Fin n, ∀ _ : i ≠ j, x i ≠ x j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h i j)
  filter_upwards [hh] with x hx i j hij
  exact not_not.mp fun hn => hx i j hn hij

#check Tuple.eq_sort_iff
#check Tuple.eq_sort
#check Fin.strictMono_unique
#check Monotone.strictMono_of_injective
#check StrictMono.comp
#check StrictMono.lt_iff_lt
#check MeasurableEquiv.piCongrLeft_apply
#check Equiv.piCongrLeft_apply
#check MeasureTheory.volume_pi
#check MeasureTheory.measure_iUnion
#check MeasureTheory.measure_iUnion_fintype
#check ENNReal.toReal_sum
#check Set.mem_interior_iff_mem_nhds
#check IsOpen.mem_nhds
#check isOpen_iInter_of_finite
#check Set.interior_maximal
#check LinearMap.proj
#check Pi.single_eq_of_ne
#check PiLp.isCompact_closedBall



end Problem
