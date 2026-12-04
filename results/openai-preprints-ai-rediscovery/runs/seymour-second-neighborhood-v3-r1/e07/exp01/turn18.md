```lean
namespace Problem
namespace MinimalInsertion

open Matrix

noncomputable def mat {V : Type} [Fintype V] (r : V → V → Prop) : Matrix V V ℚ :=
  Matrix.of (fun i j => CloneFloor.coeff r i j)

def strict {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∃ x : V → ℚ, (∀ i, 0 < x i) ∧ ∀ i, 0 < ((mat r) *ᵥ x) i

def noBoundary {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ x : V → ℚ, (∀ i, 0 ≤ x i) → (∃ i, x i = 0) →
    ¬ (∀ i, 0 < ((mat r) *ᵥ x) i)

def obstruction (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (r : V → V → Prop),
    Fintype.card V = n ∧ IsOriented r ∧ strict r

theorem minimal_order (hn : ¬ P) :
    ∃ n, obstruction n ∧ ∀ m < n, ¬ obstruction m := by
  classical
  have hex : ∃ n, obstruction n := by
    by_contra! h
    apply hn
    intro V _ _ r hr
    by_contra! bad
    apply h (Fintype.card V)
    refine ⟨V, inferInstance, inferInstance, r, rfl, hr, fun _ => 1,
      fun _ => one_pos, fun i => ?_⟩
    have hz : (0 : ℤ) < ∑ j, signedNeighbor r i j := by
      rw [signedNeighbor_row, sub_pos]
      exact_mod_cast bad i
    change 0 < ∑ j, (signedNeighbor r i j : ℚ) * 1
    simp only [mul_one]
    exact_mod_cast hz
  exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩

-- This applies also to the graph AFTER either insertion: it requires
-- minimal order globally, not minimality of the inserted graph's arc count.
theorem boundary_of_minimal_order {V : Type} [Fintype V] [Nonempty V]
    {r : V → V → Prop} (hr : IsOriented r)
    (hmin : ∀ m < Fintype.card V, ¬ obstruction m) : noBoundary r := by
  classical
  intro x hx hzero hg
  obtain ⟨d,hd⟩ := hzero
  let s := Finset.univ.filter (fun i : V => 0 < x i)
  have mem (i : V) : i ∈ s ↔ 0 < x i := by simp [s]
  have hne : s.Nonempty := by
    by_contra h
    have he (i : V) : x i = 0 := by
      apply le_antisymm _ (hx i)
      exact le_of_not_gt (fun hi => h ⟨i, (mem i).mpr hi⟩)
    have h0 : x = 0 := funext he
    simpa [h0] using hg d
  letI : Nonempty (↥s) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hlt : Fintype.card (↥s) < Fintype.card V := by
    have hss : s ⊂ (Finset.univ : Finset V) := by
      apply lt_of_le_of_ne (Finset.subset_univ s)
      intro he
      have hh := (mem d).mp (he ▸ Finset.mem_univ d)
      exact hh.ne' hd
    simpa using Finset.card_lt_card hss
  let p : (↥s) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let R (a b : ↥s) := r (p a) (p b)
  have hR : IsOriented R :=
    ⟨fun a => hr.loopless (p a), fun {_ _} h => hr.asymmetric h⟩
  apply hmin (Fintype.card (↥s)) hlt
  refine ⟨↥s, inferInstance, inferInstance, R, rfl, hR, fun a => x (p a),
    fun a => (mem _).mp a.property, fun a => ?_⟩
  let f (j : V) := CloneFloor.coeff r (p a) j * x j
  have hcut : (∑ j ∈ s, f j) = ∑ j : V, f j := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro j _ hj
    have h0 : x j = 0 := le_antisymm (le_of_not_gt fun h => hj ((mem j).mpr h)) (hx j)
    simp [f, h0]
  have hattach : (∑ j : ↥s, f (p j)) = ∑ j ∈ s, f j := by
    change (∑ j ∈ s.attach, f j.val) = _
    exact Finset.sum_attach s f
  calc
    0 < ∑ j : V, f j := hg (p a)
    _ = ∑ j : ↥s, f (p j) := hcut.symm.trans hattach.symm
    _ ≤ ((mat R) *ᵥ (fun j => x (p j))) a := by
      apply Finset.sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_right _ (hx (p b))
      have hh := PooledGlue.surviving_entry p r R (fun _ _ h => h) a b (fun _ h => h)
      exact_mod_cast hh

end MinimalInsertion
end Problem
```
