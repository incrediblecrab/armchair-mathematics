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
    exact ⟨(ho j.val.1).connectedComponentIn, isPreconnected_connectedComponentIn,
      connectedComponentIn_subset _ _⟩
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
    exact connectedComponentIn_eq hx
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
    have he : volume (⋃ j ∈ F, U j) = ∑ j ∈ F, volume (U j) :=
      measure_biUnion_finset hd hm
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

theorem fibers_of_finite_planks {ι : Type} [Fintype ι]
    {S : Set Space} (hS : IsCompact S) (f : ι → Space → ℝ) (hf : ∀ i, Continuous (f i))
    (w : ℝ≥0∞)
    (plank : ∀ (J : Type) (T : Finset J) (a : J → ι) (I : J → Set ℝ),
      (∀ j ∈ T, IsOpen (I j) ∧ IsPreconnected (I j)) →
      (∀ z ∈ S, ∃ j ∈ T, f (a j) z ∈ I j) →
      w ≤ ∑ j ∈ T, volume (I j))
    (B : ι → Set ℝ) (cover : ∀ z ∈ S, ∃ i, f i z ∈ B i) :
    w ≤ ∑ i, volume (B i) := by
  classical
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfinite
  let δ : ℝ := (ε : ℝ) / ((Fintype.card ι : ℝ) + 1)
  have he : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hden : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have hd : 0 < δ := div_pos he hden
  have hBi (i : ι) : volume (B i) ≠ ⊤ := by
    have hle : volume (B i) ≤ ∑ j : ι, volume (B j) :=
      Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)
    exact (lt_of_le_of_lt hle hfinite).ne
  have outer (i : ι) : ∃ O ⊇ B i, IsOpen O ∧
      volume O < ENNReal.ofReal ((volume (B i)).toReal + δ) := by
    apply Set.exists_isOpen_lt_of_lt
    apply (ENNReal.lt_ofReal_iff_toReal_lt (hBi i)).2
    linarith only [hd]
  choose O hBO hO hsmall using outer
  have hs : ∑ _ : ι, δ ≤ (ε : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have H : δ * ((Fintype.card ι : ℝ) + 1) = (ε : ℝ) :=
      div_mul_cancel₀ _ hden.ne'
    nlinarith only [H, hd]
  have budget : ∑ _ : ι, ENNReal.ofReal δ ≤ (ε : ℝ≥0∞) := by
    calc
      _ = ENNReal.ofReal (∑ _ : ι, δ) := by
        symm
        exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => hd.le)
      _ ≤ _ := by simpa using ENNReal.ofReal_le_ofReal hs
  calc
    w ≤ ∑ i, volume (O i) := open_fibers_of_finite_planks hS f hf w plank O hO (by
      intro z hz
      obtain ⟨i, hi⟩ := cover z hz
      exact ⟨i, hBO i hi⟩)
    _ ≤ ∑ i : ι, (volume (B i) + ENNReal.ofReal δ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [ENNReal.ofReal_add ENNReal.toReal_nonneg hd.le, ENNReal.ofReal_toReal (hBi i)]
        using (hsmall i).le
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (le_refl _) budget

theorem bang_sum_update {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    (f : ι → Bool → G) (e : ι → Bool) (i : ι) (k : Bool) :
    (∑ j, f j (Function.update e i k j)) = (∑ j, f j (e j)) + (f i k - f i (e i)) := by
  have heq (j : ι) : f j (Function.update e i k j) = f j (e j) +
      (if j = i then f i k - f i (e i) else 0) := by
    by_cases hj : j = i
    · subst j
      simp <;> abel
    · simp [Function.update, hj]
  simp_rw [heq]
  simp [Finset.sum_add_distrib]

theorem bang_vertex {ι : Type} [Fintype ι] (p : Space) (v : ι → Space)
    (hv : ∀ i, inner ℝ (v i) (v i) = 1) (a d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ e : ι → Bool, ∀ i,
      inner ℝ (v i) (p + ∑ j, if e j then d j • v j else 0) ∉ Ioo (a i) (a i + d i) := by
  classical
  let step (j : ι) (k : Bool) : Space := if k then d j • v j else 0
  let cost (j : ι) (k : Bool) : ℝ := if k then (2*a j + d j)*d j else 0
  let X (e : ι → Bool) := p + ∑ j, step j (e j)
  let Y (e : ι → Bool) := ∑ j, cost j (e j)
  let E (e : ι → Bool) := inner ℝ (X e) (X e) - Y e
  obtain ⟨e, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ι → Bool))
    E Finset.univ_nonempty
  refine ⟨e, ?_⟩
  intro i
  change inner ℝ (v i) (X e) ∉ Ioo (a i) (a i + d i)
  rintro ⟨hlo, hhi⟩
  have hX (k : Bool) : X (Function.update e i k) = X e + (step i k - step i (e i)) := by
    unfold X
    rw [bang_sum_update]
    abel
  have hY (k : Bool) : Y (Function.update e i k) = Y e + (cost i k - cost i (e i)) :=
    bang_sum_update cost e i k
  have cmp (k : Bool) :
      inner ℝ (X e + (step i k - step i (e i))) (X e + (step i k - step i (e i))) -
        (Y e + (cost i k - cost i (e i))) ≤ inner ℝ (X e) (X e) - Y e := by
    rw [← hX, ← hY]
    exact hmax _ (Finset.mem_univ _)
  cases he : e i with
  | false =>
    have H := cmp true
    simp [step, cost, he, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm (X e) (v i), hv i] at H
    nlinarith only [H, mul_pos (hd i) (sub_pos.mpr hlo)]
  | true =>
    have H := cmp false
    simp [step, cost, he, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (X e) (v i), hv i] at H
    nlinarith only [H, mul_pos (hd i) (sub_pos.mpr hhi)]

end Coplanar



end Problem
