import Mathlib

namespace Problem

noncomputable def averageDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

def P : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ)


namespace Occupancy

theorem local_score {D Z K : ℝ} {m : ℕ}
    (hD : 1 ≤ D) (hZ : 1 ≤ Z) (hsize : Z ≤ (2 : ℝ) ^ m)
    (hmean : (m : ℝ) * Z ≤ 12 * K) :
    (1 + Z) * Real.log D ≤ 24 * (D + K) := by
  have hpD : 0 < D := by linarith
  have hpZ : 0 < Z := by linarith
  have hlZ : Real.log Z ≤ (m : ℝ) := calc
    _ ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log hpZ hsize
    _ = (m : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ (m : ℝ) * 1 := by
      exact mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
        (Nat.cast_nonneg _)
    _ = _ := mul_one _
  have ht := Real.log_le_sub_one_of_pos (div_pos hpD hpZ)
  rw [Real.log_div hpD.ne' hpZ.ne'] at ht
  have ha := mul_le_mul_of_nonneg_right ht hpZ.le
  rw [sub_mul, div_mul_cancel₀ _ hpZ.ne', one_mul] at ha
  have hb := mul_le_mul_of_nonneg_right hlZ hpZ.le
  have hc := mul_le_mul_of_nonneg_right hZ (Real.log_nonneg hD)
  nlinarith only [ha, hb, hc, hmean, hpZ, hpD]

def Independent {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

noncomputable def choices {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    Finset (Finset V) := by
  classical
  exact S.powerset.filter (Independent G)

@[simp] theorem mem_choices {V : Type*} {G : SimpleGraph V} {s S : Finset V} :
    s ∈ choices G S ↔ s ⊆ S ∧ Independent G s := by
  classical
  simp [choices]

noncomputable def available {V : Type*} (G : SimpleGraph V) (N o : Finset V) :
    Finset V := by
  classical
  exact N.filter (fun x => ∀ y ∈ o, ¬ G.Adj x y)

@[simp] theorem mem_available {V : Type*} {G : SimpleGraph V} {N o : Finset V} {x : V} :
    x ∈ available G N o ↔ x ∈ N ∧ ∀ y ∈ o, ¬ G.Adj x y := by
  classical
  simp [available]

noncomputable def fiber {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (N o : Finset V) : Finset (Finset V) := by
  classical
  exact (choices G Finset.univ).filter (fun t => t \ insert v N = o)

@[simp] theorem mem_fiber {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v : V} {N o t : Finset V} :
    t ∈ fiber G v N o ↔ Independent G t ∧ t \ insert v N = o := by
  classical
  simp [fiber]

theorem fiber_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (N o : Finset V) (hN : ∀ x, x ∈ N ↔ G.Adj v x)
    (ho : Independent G o) (hsep : ∀ x ∈ o, x ≠ v ∧ x ∉ N) :
    fiber G v N o = insert (insert v o)
      ((choices G (available G N o)).image (fun j => j ∪ o)) := by
  classical
  have strip (t : Finset V) (he : t \ insert v N = o) (x : V) :
      x ∈ o ↔ x ∈ t ∧ x ≠ v ∧ x ∉ N := by
    rw [← he]
    simp [not_or, and_assoc]
  ext t
  rw [mem_fiber, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨ht, he⟩
    by_cases hv : v ∈ t
    · left
      ext x
      rw [Finset.mem_insert]
      have hn (hx : x ∈ t) (hxn : x ∈ N) := ht v hv x hx ((hN x).mp hxn)
      have hh := strip t he x
      by_cases h : x = v
      · subst x; tauto
      · tauto
    · right
      refine ⟨t ∩ N, mem_choices.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨hxt, hxn⟩ := Finset.mem_inter.mp hx
        exact mem_available.mpr ⟨hxn, fun y hy => ht x hxt y ((strip t he y).mp hy).1⟩
      · intro x hx y hy
        exact ht x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
      · ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        have hh := strip t he x
        by_cases h : x = v
        · subst x; tauto
        · tauto
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · constructor
      · intro a ha b hb
        rcases Finset.mem_insert.mp ha with ha | ha <;>
          rcases Finset.mem_insert.mp hb with hb | hb
        · simp [ha, hb]
        · subst a
          exact fun h => (hsep b hb).2 ((hN b).mpr h)
        · subst b
          exact fun h => (hsep a ha).2 ((hN a).mpr h.symm)
        · exact ho a ha b hb
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        have hh := hsep x
        tauto
    · obtain ⟨hjs, hji⟩ := mem_choices.mp hj
      have hit (x : V) (hx : x ∈ j) :
          x ∈ N ∧ ∀ y ∈ o, ¬ G.Adj x y := mem_available.mp (hjs hx)
      constructor
      · intro a ha b hb
        rcases Finset.mem_union.mp ha with ha | ha <;>
          rcases Finset.mem_union.mp hb with hb | hb
        · exact hji a ha b hb
        · exact (hit a ha).2 b hb
        · exact fun h => (hit b hb).2 a ha h.symm
        · exact ho a ha b hb
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
        have hh := hsep x
        have hn := fun hx : x ∈ j => (hit x hx).1
        tauto

end Occupancy



end Problem
