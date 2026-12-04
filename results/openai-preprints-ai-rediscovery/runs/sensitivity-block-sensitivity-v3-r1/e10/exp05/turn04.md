```lean
namespace SharedAddress

abbrev V := Fin 4 → ZMod 2

def addr {I : Type} [Fintype I] (L : I → V) (x : I → Bool) : V :=
  ∑ j, if x j then L j else 0

def Marks {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (i : I) (L : I → V) (b : V) : Prop :=
  ∀ y, f (flip y {i}) ≠ f y ↔ addr L y = b

def Sole {I : Type} (L : I → V) (v : V) (C : Finset I) : Prop :=
  ∀ A ⊆ C, (∑ j ∈ A, L j) = v ↔ A = C

theorem addr_flip {I : Type} [Fintype I] (L : I → V) (x : I → Bool)
    (A : Finset I) : addr L (flip x A) = addr L x + ∑ j ∈ A, L j := by
  classical
  have two (j : I) : L j + L j = 0 := by
    funext p
    exact (by decide : ∀ z : ZMod 2, z + z = 0) (L j p)
  have filterSum : (∑ j : I, if j ∈ A then L j else 0) = ∑ j ∈ A, L j := by
    simp [← Finset.sum_filter]
  rw [← filterSum, addr, addr, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ∈ A <;> cases hx : x j <;> simp [flip, h, hx, two]

theorem fixed_map {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    {i : I} {L : I → V} {b : V} (flat : Marks f i L b)
    (x : I → Bool) (A : Finset I) :
    f (flip (flip x A) {i}) ≠ f (flip x A) ↔
      (∑ j ∈ A, L j) = b - addr L x := by
  rw [flat, addr_flip, eq_sub_iff_add_eq, add_comm]

private theorem commute {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [flip, ha, hb]

theorem donor {I : Type} [Fintype I] [DecidableEq I] {f : (I → Bool) → Bool}
    {i : I} {L : I → V} {b : V} (flat : Marks f i L b) (x : I → Bool)
    (D : Finset I) (hi : i ∈ D)
    (tight : ∀ A ⊆ D, f (flip x A) ≠ f x ↔ A = D) :
    Sole L (b - addr L x) (D.erase i) := by
  classical
  intro A hA
  have ni : i ∉ A := fun h => Finset.notMem_erase i D (hA h)
  have same : f (flip x A) = f x := by
    by_contra hn
    have e := (tight A (hA.trans (Finset.erase_subset _ _))).mp hn
    exact ni (e.symm ▸ hi)
  have step : flip (flip x A) {i} = flip x (insert i A) := by
    funext j
    by_cases h : j = i
    · subst j; simp [flip, ni]
    · simp [flip, h]
  rw [← fixed_map flat, same, step,
    tight _ (Finset.insert_subset hi (hA.trans (Finset.erase_subset _ _)))]
  constructor
  · intro h
    rw [← h, Finset.erase_insert ni]
  · rintro rfl
    exact Finset.insert_erase hi

theorem loser {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    {i : I} {L : I → V} {b : V} (flat : Marks f i L b) (x : I → Bool)
    (C : Finset I) (tight : ∀ A ⊆ C, f (flip x A) ≠ f x ↔ A = C)
    (neutral : f (flip x {i}) = f x)
    (lost : _root_.Problem.Problem.N60Loss.Lost f x i C) :
    Sole L (b - addr L x) C := by
  classical
  intro A hA
  have same : f (flip (flip x A) {i}) = f x := by
    rw [commute]
    rcases A.eq_empty_or_nonempty with h | h
    · simpa [h, flip] using neutral
    · exact (lost A hA h).trans neutral
  rw [← fixed_map flat, same, ne_comm, tight A hA]

theorem no_zero_subsum {I : Type} {L : I → V} {v : V} {C : Finset I}
    (h : Sole L v C) {T : Finset I} (sub : T ⊆ C)
    (zero : (∑ j ∈ T, L j) = 0) : T = ∅ := by
  classical
  have hc := (h C Finset.Subset.rfl).2 rfl
  have eq := Finset.sum_sdiff sub (f := L)
  rw [zero, add_zero, hc] at eq
  have e := (h _ Finset.sdiff_subset).1 eq
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have mem : j ∈ C \ T := e.symm ▸ sub hj
  exact (Finset.mem_sdiff.mp mem).2 hj

end SharedAddress
```
