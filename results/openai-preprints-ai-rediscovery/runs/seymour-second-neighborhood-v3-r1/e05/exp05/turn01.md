```lean
namespace ModuleReduction

variable {V : Type} [Fintype V]

abbrev induced (r : V → V → Prop) (K : Finset V) (a b : ↥K) : Prop :=
  r a.val b.val

def UniformIn (r : V → V → Prop) (K : Finset V) : Prop :=
  ∀ a, a ∉ K → ∀ i ∈ K, ∀ j ∈ K, r a i ↔ r a j

noncomputable def keep (K : Finset V) (t : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun j => j ∉ K ∨ j = t)

@[simp] theorem mem_keep {K : Finset V} {t j : V} :
    j ∈ keep K t ↔ j ∉ K ∨ j = t := by
  classical
  simp [keep]

noncomputable def collapse (K : Finset V) (t j : V) : ↥(keep K t) := by
  classical
  exact if h : j ∈ K then ⟨t, mem_keep.mpr (Or.inr rfl)⟩
    else ⟨j, mem_keep.mpr (Or.inl h)⟩

theorem collapse_in (K : Finset V) (t : V) {j : V} (hj : j ∈ K) :
    (collapse K t j).val = t := by
  classical
  simp [collapse, hj]

theorem collapse_out (K : Finset V) (t : V) {j : V} (hj : j ∉ K) :
    (collapse K t j).val = j := by
  classical
  simp [collapse, hj]

theorem mem_second_iff {r : V → V → Prop} {a b : V} :
    b ∈ secondNeighbors r a ↔ b ≠ a ∧ ¬r a b ∧ ∃ c, r a c ∧ r c b := by
  classical
  simp [secondNeighbors]

theorem signed_mono {W : Type} [Fintype W]
    {r : V → V → Prop} {s : W → W → Prop} {i j : V} {a b : W}
    (hf : r i j ↔ s a b)
    (hs : b ∈ secondNeighbors s a → j ∈ secondNeighbors r i) :
    signedNeighbor r i j ≤ signedNeighbor s a b := by
  classical
  simp only [signedNeighbor, firstNeighbors, Finset.mem_filter,
    Finset.mem_univ, true_and, hf]
  by_cases hn : b ∈ secondNeighbors s a
  · rw [if_pos hn, if_pos (hs hn)]
  · by_cases ho : j ∈ secondNeighbors r i <;> simp [hn, ho] <;> omega

theorem restrict_entry (r : V → V → Prop) (K : Finset V) (a b : ↥K) :
    signedNeighbor r a.val b.val ≤ signedNeighbor (induced r K) a b := by
  refine signed_mono Iff.rfl ?_
  intro hb
  obtain ⟨hne, hn, c, hac, hcb⟩ := mem_second_iff.mp hb
  exact mem_second_iff.mpr ⟨fun e => hne (Subtype.ext e), hn, c.val, hac, hcb⟩

theorem outsider_entry {r : V → V → Prop} {K : Finset V}
    (hu : UniformIn r K) {t : V} (ht : t ∈ K)
    (a : ↥(keep K t)) (ha : a.val ∉ K) (j : V) :
    signedNeighbor r a.val j ≤
      signedNeighbor (induced r (keep K t)) a (collapse K t j) := by
  classical
  by_cases hj : j ∈ K
  · have hf := hu a.val ha j hj t ht
    refine signed_mono (by simpa only [induced, collapse_in K t hj] using hf) ?_
    intro hb
    obtain ⟨_, hn, c, hac, hcb⟩ := mem_second_iff.mp hb
    change ¬ r a.val (collapse K t j).val at hn
    change r c.val (collapse K t j).val at hcb
    rw [collapse_in K t hj] at hn hcb
    have hc : c.val ∉ K := fun h => hn ((hu a.val ha c.val h t ht).mp hac)
    exact mem_second_iff.mpr
      ⟨fun e => ha (e ▸ hj), fun h => hn (hf.mp h), c.val, hac,
        (hu c.val hc j hj t ht).mpr hcb⟩
  · simpa only [collapse_out K t hj] using
      restrict_entry r (keep K t) a (collapse K t j)

theorem signed_diag {r : V → V → Prop} (hr : IsOriented r) (v : V) :
    signedNeighbor r v v = 0 := by
  classical
  simp [signedNeighbor, firstNeighbors, mem_second_iff, hr.loopless]

theorem induced_oriented {r : V → V → Prop} (hr : IsOriented r) (K : Finset V) :
    IsOriented (induced r K) :=
  ⟨fun a => hr.loopless a.val, fun {_ _} h => hr.asymmetric h⟩

end ModuleReduction
```
