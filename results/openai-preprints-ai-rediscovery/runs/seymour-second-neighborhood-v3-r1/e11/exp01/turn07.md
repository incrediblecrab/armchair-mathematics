```lean
namespace PairRepairCharge

open _root_.Problem.Problem
open _root_.Problem.Problem.PrivateCut
attribute [local instance] Classical.propDecidable

variable {V : Type}

def clean (r : V → V → Prop) (d s : V) : Prop :=
  r d s ∧ ¬ ∃ k, r s k ∧ r k d

def hole (r : V → V → Prop) (d j : V) : Prop :=
  ¬ r d j ∧ ¬ r j d ∧ ∃ k, r d k ∧ r k j

def triArc (r : V → V → Prop) (d s : V) : Prop :=
  r d s ∧ ∃ k, r s k ∧ r k d

noncomputable def mark (p : Prop) : ℚ := if p then 1 else 0

variable [Fintype V] {r : V → V → Prop}

noncomputable def mass (E : V → V → Prop) (w : V → ℚ) (i : V) : ℚ :=
  ∑ j, mark (E i j) * w j

noncomputable def gap (r : V → V → Prop) (w : V → ℚ) (i : V) : ℚ :=
  ∑ j, (signedNeighbor r i j : ℚ) * w j

theorem decompose (hr : IsOriented r) (i j : V) :
    (signedNeighbor r i j : ℚ) =
      mark (clean r i j) - mark (hole r i j) +
      mark (triArc r i j) - mark (triArc r j i) := by
  by_cases he : j = i
  · subst j
    have hn : ¬ ∃ k, r i k ∧ r k i := by
      rintro ⟨k, hik, hki⟩
      exact hr.asymmetric hik hki
    simp [signedNeighbor, firstNeighbors, secondNeighbors, clean, hole, triArc, mark,
      hr.loopless i, hn]
  · by_cases ha : r i j
    · have hb := hr.asymmetric ha
      by_cases hg : ∃ k, r j k ∧ r k i <;>
        simp [signedNeighbor, firstNeighbors, secondNeighbors, clean, hole, triArc, mark,
          ha, hb, hg]
    · by_cases hb : r j i <;> by_cases hf : ∃ k, r i k ∧ r k j <;>
        simp [signedNeighbor, firstNeighbors, secondNeighbors, clean, hole, triArc, mark,
          ha, hb, hf, he]

theorem row_identity (hr : IsOriented r) (w : V → ℚ) (i : V) :
    gap r w i = mass (clean r) w i - mass (hole r) w i +
      mass (triArc r) w i - mass (fun a b => triArc r b a) w i := by
  simp only [gap, mass, decompose hr, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

private theorem balance (E : V → V → Prop) (w : V → ℚ) :
    (∑ i, w i * mass E w i) = ∑ i, w i * mass (fun a b => E b a) w i := by
  simp only [mass, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- At one tail, the excess of clean successor weight over all nonadjacent
second-neighbor weight is at least the tail's original gap. In particular
the excess is at least one at the normalized weights. -/
theorem exists_tail [Nonempty V] (hr : IsOriented r) (w : V → ℚ) (hw : ∀ i, 0 < w i) :
    ∃ d, gap r w d ≤ mass (clean r) w d - mass (hole r) w d := by
  classical
  have hex : ∃ d, mass (triArc r) w d ≤ mass (fun a b => triArc r b a) w d := by
    by_contra! hh
    let a : V := Classical.choice ‹Nonempty V›
    have hlt :
        (∑ i, w i * mass (fun u v => triArc r v u) w i) <
        ∑ i, w i * mass (triArc r) w i :=
      Finset.sum_lt_sum
        (fun i _ => mul_le_mul_of_nonneg_left (hh i).le (hw i).le)
        ⟨a, Finset.mem_univ _, mul_lt_mul_of_pos_left (hh a) (hw a)⟩
    exact hlt.ne (balance (triArc r) w).symm
  obtain ⟨d, hd⟩ := hex
  refine ⟨d, ?_⟩
  rw [row_identity hr]
  linarith

omit [Fintype V] in
theorem novel_is_hole {d s j : V} (hs : clean r d s) (hj : r s j) (hn : ¬ r d j) :
    hole r d j :=
  ⟨hn, fun h => hs.2 ⟨j, hj, h⟩, s, hs.1, hj⟩

/-- For *all* candidate replacements of a clean pair `d → s` at a fixed
tail `d`, pool the new targets that were not even reached before deletion.
When the incoming vertex pointed to `d`, this entire pool fits in `hole d`.
Targets reached before deletion are instead covered by the lost-seconds credit. -/
theorem pooled_novel (d : V) :
    (Finset.univ.filter fun j =>
      ∃ s i, clean r d s ∧ r i d ∧ r s j ∧ j ∉ cover r (firstNeighbors r i)) ⊆
      Finset.univ.filter (hole r d) := by
  classical
  intro j hj
  obtain ⟨s, i, hs, hid, hsj, hn⟩ := (Finset.mem_filter.mp hj).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, novel_is_hole hs hsj ?_⟩
  intro hdj
  apply hn
  simp only [cover, firstNeighbors, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨d, hid, hdj⟩

private theorem mass_eq (E : V → V → Prop) (w : V → ℚ) (d : V) :
    mass E w d = (Finset.univ.filter (E d)).sum w := by
  classical
  simp only [mass, mark, ite_mul, one_mul, zero_mul, Finset.sum_filter]

/-- A necessary obstruction to any failed-pair argument that would charge
each clean head's full weight to its genuinely new targets with no overload. -/
theorem pooled_shortfall [Nonempty V] (hr : IsOriented r) (w : V → ℚ)
    (hw : ∀ i, 0 < w i) (unit : ∀ i, 1 ≤ gap r w i) :
    ∃ d, 1 + (Finset.univ.filter fun j =>
      ∃ s i, clean r d s ∧ r i d ∧ r s j ∧ j ∉ cover r (firstNeighbors r i)).sum w
      ≤ (Finset.univ.filter (clean r d)).sum w := by
  obtain ⟨d, hd⟩ := exists_tail hr w hw
  have h := Finset.sum_le_sum_of_subset_of_nonneg (pooled_novel (r := r) d)
    (fun j _ _ => (hw j).le)
  rw [mass_eq, mass_eq] at hd
  exact ⟨d, by linarith [unit d]⟩

end PairRepairCharge
```
