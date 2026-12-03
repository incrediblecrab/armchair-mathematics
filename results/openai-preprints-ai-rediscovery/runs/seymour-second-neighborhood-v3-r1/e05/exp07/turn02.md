```lean
namespace DeletionCirculation

open _root_.Problem.Problem

def cut {V : Type} (r : V → V → Prop) (d a b : V) : Prop :=
  a ≠ d ∧ b ≠ d ∧ r a b

noncomputable def privateSet {V : Type} [Fintype V] (r : V → V → Prop) (d i : V) :
    Finset V := by
  classical
  exact (secondNeighbors r i).filter (fun j => j ≠ d ∧ j ∉ secondNeighbors (cut r d) i)

variable {V : Type} [Fintype V] {r : V → V → Prop} {d i j : V}

theorem mem_first : j ∈ firstNeighbors r i ↔ r i j := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem mem_second : j ∈ secondNeighbors r i ↔
    j ≠ i ∧ ¬ r i j ∧ ∃ a, r i a ∧ r a j := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem mem_private : j ∈ privateSet r d i ↔
    j ∈ secondNeighbors r i ∧ j ≠ d ∧ j ∉ secondNeighbors (cut r d) i := by
  classical
  exact Finset.mem_filter

theorem private_iff (hi : i ≠ d) :
    j ∈ privateSet r d i ↔ j ∈ secondNeighbors r i ∧ j ≠ d ∧
      ∀ a, r i a → r a j → a = d := by
  rw [mem_private]
  constructor
  · rintro ⟨hs, hj, hn⟩
    obtain ⟨hji, hij, _⟩ := mem_second.mp hs
    refine ⟨hs, hj, fun a hia haj => ?_⟩
    by_contra ha
    exact hn (mem_second.mpr
      ⟨hji, fun h => hij h.2.2, a, ⟨hi, ha, hia⟩, ha, hj, haj⟩)
  · rintro ⟨hs, hj, hall⟩
    refine ⟨hs, hj, fun hc => ?_⟩
    obtain ⟨_, _, a, hia, haj⟩ := mem_second.mp hc
    exact hia.2.1 (hall a hia.2.2 haj.2.2)

theorem private_arcs (hi : i ≠ d) (hp : j ∈ privateSet r d i) :
    r i d ∧ r d j := by
  obtain ⟨hs, _, hall⟩ := (private_iff hi).mp hp
  obtain ⟨_, _, a, hia, haj⟩ := mem_second.mp hs
  obtain rfl := hall a hia haj
  exact ⟨hia, haj⟩

theorem cut_second_sub (h : j ∈ secondNeighbors (cut r d) i) :
    j ∈ secondNeighbors r i := by
  obtain ⟨hji, hn, a, hia, haj⟩ := mem_second.mp h
  exact mem_second.mpr ⟨hji, fun hij => hn ⟨hia.1, haj.2.1, hij⟩,
    a, hia.2.2, haj.2.2⟩

noncomputable def ind (p : Prop) : ℚ := by
  classical
  exact if p then 1 else 0

theorem signed_eq (r : V → V → Prop) (i j : V) :
    (signedNeighbor r i j : ℚ) = ind (r i j) - ind (j ∈ secondNeighbors r i) := by
  classical
  by_cases hf : r i j <;> by_cases hs : j ∈ secondNeighbors r i <;>
    simp [signedNeighbor, mem_first, ind, hf, hs]

theorem entry (hi : i ≠ d) (j : V) :
    (signedNeighbor r i j : ℚ) = (signedNeighbor (cut r d) i j : ℚ) +
      ind (j = d) * (signedNeighbor r i d : ℚ) - ind (j ∈ privateSet r d i) := by
  classical
  by_cases hj : j = d
  · subst j
    have hc : (signedNeighbor (cut r d) i d : ℚ) = 0 := by
      simp [signed_eq, ind, mem_second, cut]
    simp [hc, ind, mem_private]
  · have hf : cut r d i j ↔ r i j := by simp [cut, hi, hj]
    by_cases ht : j ∈ secondNeighbors (cut r d) i
    · have hs := cut_second_sub ht
      simp [signed_eq, ind, hf, hj, mem_private, hs, ht]
    · by_cases hs : j ∈ secondNeighbors r i <;>
        simp [signed_eq, ind, hf, hj, mem_private, hs, ht]

noncomputable def gap (r : V → V → Prop) (w : V → ℚ) (i : V) : ℚ :=
  ∑ j, (signedNeighbor r i j : ℚ) * w j

theorem row_identity (hi : i ≠ d) (w : V → ℚ) :
    gap r w i = gap (cut r d) w i + signedNeighbor r i d * w d -
      (privateSet r d i).sum w := by
  classical
  have he (j : V) : (signedNeighbor r i j : ℚ) * w j =
      (signedNeighbor (cut r d) i j : ℚ) * w j +
      (if j = d then (signedNeighbor r i d : ℚ) * w j else 0) -
      (if j ∈ privateSet r d i then w j else 0) := by
    conv_lhs => rw [entry hi j]
    by_cases hj : j = d <;> by_cases hp : j ∈ privateSet r d i <;>
      simp only [ind, if_pos, if_neg, hj, hp, zero_mul, one_mul] <;> ring
  have hs : (∑ j : V, if j ∈ privateSet r d i then w j else 0) =
      (privateSet r d i).sum w := by
    rw [← Finset.sum_filter]
    have e : Finset.univ.filter (fun j : V => j ∈ privateSet r d i) = privateSet r d i := by
      ext j
      simp
    rw [e]
  unfold gap
  calc
    _ = _ := Finset.sum_congr rfl (fun j _ => he j)
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]; simp

theorem arc_budget (h : cut r d i j) :
    ind (r j d) - ind (d ∈ secondNeighbors r i) ≤ ind (r i d ∧ r j d) := by
  classical
  by_cases hj : r j d
  · by_cases hi : r i d
    · by_cases hs : d ∈ secondNeighbors r i <;> simp [ind, hi, hj, hs]
    · have hs : d ∈ secondNeighbors r i :=
        mem_second.mpr ⟨Ne.symm h.1, hi, j, h.2.2, hj⟩
      simp [ind, hi, hj, hs]
  · by_cases hs : d ∈ secondNeighbors r i <;> simp [ind, hj, hs]

end DeletionCirculation
```
