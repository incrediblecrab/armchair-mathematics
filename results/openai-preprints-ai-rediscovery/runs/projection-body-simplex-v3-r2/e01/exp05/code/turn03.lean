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
  simp only [Set.ofPred_and, StrictMono, Set.ofPred_forall]
  exact isClosed_Icc.measurableSet.inter
    (.iInter fun i => .iInter fun j => .iInter fun _ =>
      (isOpen_lt (continuous_apply (p i)) (continuous_apply (p j))).measurableSet)

private theorem cnInjAE (n : ℕ) :
    ∀ᵐ x : Fin n → ℝ, Function.Injective x := by
  have h (i j : Fin n) (hij : i ≠ j) :
      ∀ᵐ x : Fin n → ℝ, x i ≠ x j := by
    let l (k : Fin n) := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k
    let L := l i - l j
    have hk : LinearMap.ker L ≠ ⊤ := by
      intro he
      have hm : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := by rw [he]; trivial
      simpa [L, l, LinearMap.mem_ker, Pi.single_eq_of_ne hij.symm] using hm
    rw [ae_iff]
    apply measure_mono_null _ (volume.addHaar_submodule _ hk)
    intro x hx
    change ¬ x i ≠ x j at hx
    simpa [LinearMap.mem_ker, L, l, sub_eq_zero] using not_not.mp hx
  have hh : ∀ᵐ x : Fin n → ℝ, ∀ i j : Fin n, ∀ _ : i ≠ j, x i ≠ x j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h i j)
  filter_upwards [hh] with x hx i j hij
  exact not_not.mp fun hn => hx i j hn hij

private theorem cnCellDisj {n : ℕ} : Pairwise (Function.onFun Disjoint (@cnCell n)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro x hp hq
  have hs (r : Equiv.Perm (Fin n)) (hr : x ∈ cnCell r) : r = Tuple.sort x :=
    Tuple.eq_sort_iff.mpr ⟨hr.2.monotone, fun i j h e => ((hr.2 h).ne e).elim⟩
  exact hpq ((hs p hp).trans (hs q hq).symm)

private theorem cnCellEq {n : ℕ} (p : Equiv.Perm (Fin n)) :
    volume (cnCell p) = volume (cnCell (Equiv.refl (Fin n))) := by
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) p.symm
  have hf (x : Fin n → ℝ) (i : Fin n) : f x i = x (p i) := by
    simp [f, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hmp : MeasurePreserving f volume volume :=
    measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure ℝ)) p.symm
  rw [← hmp.measure_preimage (cnCellMeas (Equiv.refl _)).nullMeasurableSet]
  congr 1
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  have hc : f x ∈ Icc 0 1 ↔ x ∈ Icc 0 1 := by
    change ((∀ i, 0 ≤ f x i) ∧ (∀ i, f x i ≤ 1)) ↔
      ((∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1))
    simp only [hf, p.surjective.forall]
  rw [hc]
  exact and_congr_right fun _ => by
    change StrictMono (x ∘ p) ↔ StrictMono (f x)
    have hfx : f x = x ∘ p := funext (hf x)
    rw [hfx]

private theorem cnCellMass {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (volume (cnCell p)).toReal = 1 / (n.factorial : ℝ) := by
  have he : (⋃ p : Equiv.Perm (Fin n), cnCell p) =ᵐ[volume] Icc 0 1 := by
    filter_upwards [cnInjAE n] with x hx
    change (_ ∈ _) = (_ ∈ _)
    apply propext
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨p, hp⟩ => hp.1, fun h =>
      ⟨Tuple.sort x, h, (Tuple.monotone_sort x).strictMono_of_injective
        (hx.comp (Tuple.sort x).injective)⟩⟩
  have h := he.measure_eq
  rw [measure_iUnion cnCellDisj cnCellMeas, Real.volume_Icc_pi, tsum_fintype] at h
  simp_rw [cnCellEq] at h
  simp [nsmul_eq_mul, Fintype.card_perm] at h
  rw [cnCellEq, eq_div_iff (by positivity)]
  simpa [ENNReal.toReal_mul, mul_comm] using congrArg ENNReal.toReal h

#check finSumFinEquiv
#check Equiv.sumCongr
#check Fin.append
#check Fin.append_left
#check Fin.append_right
#check Fin.castAdd_lt_natAdd
#check Equiv.Perm.extendDomain
#check interior_maximal
#check isClosed_iInter
#check Convex.inter
#check convex_halfSpace_le
#check convex_halfspace_le
#check MeasureTheory.measure_biUnion_finset



end Problem
