import Mathlib

open Set MeasureTheory

namespace Problem

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsConvexBody (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def projection (u z : Space) : Space := z - (inner ℝ u z) • u

noncomputable def area (B : Set Space) : ℝ := (Measure.euclideanHausdorffMeasure 2 B).toReal

noncomputable def shadowArea (K : Set Space) (u : Space) : ℝ := area (projection u '' K)

noncomputable def minShadowArea (K : Set Space) : ℝ :=
  sInf {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}

structure Cylinder where
  axis : Space
  base : Set Space
  unit_axis : ‖axis‖ = 1
  perpendicular : ∀ z ∈ base, inner ℝ axis z = 0
  measurable : MeasurableSet base
  finite_area : Measure.euclideanHausdorffMeasure 2 base ≠ ⊤

def Cylinder.carrier (c : Cylinder) : Set Space :=
  {z | ∃ b ∈ c.base, ∃ r : ℝ, z = b + r • c.axis}

def Covers (K : Set Space) {m : ℕ} (c : Fin m → Cylinder) : Prop :=
  ∀ z ∈ K, ∃ i : Fin m, z ∈ (c i).carrier

noncomputable def totalArea {m : ℕ} (c : Fin m → Cylinder) : ℝ :=
  ∑ i : Fin m, area (c i).base

def P : Prop :=
  ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
    Covers K c → minShadowArea K / 2 ≤ totalArea c


namespace Coplanar

open scoped ENNReal

theorem open_fibers_of_finite_planks {ι : Type} [Fintype ι]
    {S : Set Space} (hS : IsCompact S) (f : ι → Space → ℝ) (hf : ∀ i, Continuous (f i))
    (w : ℝ≥0∞)
    (plank : ∀ (J : Type) (T : Finset J) (a : J → ι) (I : J → Set ℝ),
      (∀ j ∈ T, IsOpen (I j) ∧ IsPreconnected (I j)) →
      (∀ z ∈ S, ∃ j ∈ T, f (a j) z ∈ I j) →
      w ≤ ∑ j ∈ T, volume (I j))
    (O : ι → Set ℝ) (ho : ∀ i, IsOpen (O i))
    (cover : ∀ z ∈ S, ∃ i, f i z ∈ O i) :
    w ≤ ∑ i, volume (O i) := by
  classical
  let J := {j : ι × Set ℝ // ∃ y ∈ O j.1, j.2 = connectedComponentIn (O j.1) y}
  let a : J → ι := fun j => j.val.1
  let U : J → Set ℝ := fun j => j.val.2
  have prop (j : J) : IsOpen (U j) ∧ IsPreconnected (U j) ∧ U j ⊆ O (a j) := by
    obtain ⟨y, hy, he⟩ := j.property
    change IsOpen j.val.2 ∧ IsPreconnected j.val.2 ∧ j.val.2 ⊆ O j.val.1
    rw [he]
    have hopen := ho j.val.1
    refine ⟨?_, ?_, ?_⟩
    · first | exact hopen.connectedComponentIn | exact hopen.connectedComponentIn y | exact?
    · exact isPreconnected_connectedComponentIn
    · exact connectedComponentIn_subset _ _
  have sub : S ⊆ ⋃ j : J, f (a j) ⁻¹' U j := by
    intro z hz
    obtain ⟨i, hi⟩ := cover z hz
    let j : J := ⟨(i, connectedComponentIn (O i) (f i z)), f i z, hi, rfl⟩
    exact mem_iUnion.mpr ⟨j, mem_connectedComponentIn hi⟩
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover _ (fun j => (prop j).1.preimage (hf _)) sub
  have lower := plank J T a U (fun j _ => ⟨(prop j).1, (prop j).2.1⟩) (by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hT hz)
    obtain ⟨hjT, hh⟩ := mem_iUnion.mp hj
    exact ⟨j, hjT, hh⟩)
  have component_eq {i : ι} {j : J} (hj : a j = i) {x : ℝ} (hx : x ∈ U j) :
      U j = connectedComponentIn (O i) x := by
    obtain ⟨y, hy, he⟩ := j.property
    change U j = connectedComponentIn (O (a j)) y at he
    rw [hj] at he
    rw [he] at hx ⊢
    first | exact connectedComponentIn_eq hx | exact (connectedComponentIn_eq hx).symm | exact?
  have row (i : ι) : ∑ j ∈ T.filter (fun j => a j = i), volume (U j) ≤ volume (O i) := by
    let F := T.filter (fun j => a j = i)
    have key {j : J} (hj : j ∈ F) : a j = i := (Finset.mem_filter.mp hj).2
    have hd : (↑F : Set J).PairwiseDisjoint U := by
      intro j hj k hk hne
      apply Set.disjoint_left.mpr
      intro x hx hy
      apply hne
      apply Subtype.ext
      exact Prod.ext ((key hj).trans (key hk).symm)
        ((component_eq (key hj) hx).trans (component_eq (key hk) hy).symm)
    have hm (j : J) (_ : j ∈ F) : MeasurableSet (U j) := (prop j).1.measurableSet
    have he : volume (⋃ j ∈ F, U j) = ∑ j ∈ F, volume (U j) := by
      first | exact measure_biUnion_finset hd hm | exact measure_biUnion_finset F hd hm | exact?
    change ∑ j ∈ F, volume (U j) ≤ _
    rw [← he]
    apply measure_mono
    intro x hx
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hj, hx⟩ := mem_iUnion.mp hx
    simpa only [key hj] using (prop j).2.2 hx
  calc
    w ≤ ∑ j ∈ T, volume (U j) := lower
    _ = ∑ j ∈ T, ∑ i : ι, if a j = i then volume (U j) else 0 := by simp
    _ = ∑ i : ι, ∑ j ∈ T.filter (fun j => a j = i), volume (U j) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => row i)

#check measure_biUnion_finset
#check IsOpen.connectedComponentIn
#check isPreconnected_connectedComponentIn
#check connectedComponentIn_eq
#check Set.exists_isOpen_lt_of_lt
#check MeasureTheory.exists_isOpen_lt_of_lt
#check ENNReal.le_of_forall_pos_le_add
#check ENNReal.toReal_sum
#check ENNReal.ofReal_lt_ofReal_iff_of_nonneg
#check ENNReal.lt_ofReal_iff_toReal_lt
#check IsOpen.exists_isOpen_lt_of_lt

example (B : Set ℝ) (q : ℝ≥0∞) (h : volume B < q) :
    ∃ O : Set ℝ, B ⊆ O ∧ IsOpen O ∧ volume O < q := by exact?

end Coplanar



end Problem
