```lean
namespace BallFive

noncomputable def row (s : ℕ → ℕ → Prop) (n i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (s i)

noncomputable def targets (s : ℕ → ℕ → Prop) (n i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun z => ¬ s i z ∧
    ∃ u ∈ Finset.range n, s i u ∧ s u z)

theorem transport {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (S : Finset V) (n : ℕ) (f : ℕ → V)
    (himage : (Finset.range n).image f = S)
    (hinj : Set.InjOn f (↑(Finset.range n) : Set ℕ)) :
    let s := fun i j => r (f i) (f j)
    let D := fun x => firstNeighbors r x ∩ S
    ∀ i, (row s n i).card = (D (f i)).card ∧
      (targets s n i).card = (((D (f i)).biUnion D) \ D (f i)).card := by
  classical
  intro s D
  have range_iff (z : V) : z ∈ S ↔ ∃ k ∈ Finset.range n, f k = z := by
    rw [← himage, Finset.mem_image]
  have fd (x z : V) : z ∈ D x ↔ r x z ∧ z ∈ S := by simp [D, firstNeighbors]
  have lift_card (U : Finset ℕ) (hU : U ⊆ Finset.range n) (T : Finset V)
      (hT : U.image f = T) : U.card = T.card := by
    rw [← hT]
    exact (Finset.card_image_of_injOn
      (fun i hi j hj h => hinj (hU hi) (hU hj) h)).symm
  intro i
  constructor
  · apply lift_card _ (Finset.filter_subset _ _) _
    ext z
    constructor
    · rintro hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hk, h⟩ := Finset.mem_filter.mp hk
      exact (fd _ _).2 ⟨h, (range_iff _).2 ⟨k, hk, rfl⟩⟩
    · intro hz
      obtain ⟨hr, hzS⟩ := (fd _ _).1 hz
      obtain ⟨k, hk, rfl⟩ := (range_iff _).1 hzS
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hr⟩, rfl⟩
  · apply lift_card _ (Finset.filter_subset _ _) _
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hk, hn, u, hu, hiu, huk⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
        ⟨f u, (fd _ _).2 ⟨hiu, (range_iff _).2 ⟨u, hu, rfl⟩⟩,
          (fd _ _).2 ⟨huk, (range_iff _).2 ⟨k, hk, rfl⟩⟩⟩,
        fun h => hn ((fd _ _).1 h).1⟩
    · intro hz
      obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨y, hiy, hyz⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨h₁, hy⟩ := (fd _ _).1 hiy
      obtain ⟨h₂, hz⟩ := (fd _ _).1 hyz
      obtain ⟨u, hu, rfl⟩ := (range_iff _).1 hy
      obtain ⟨k, hk, rfl⟩ := (range_iff _).1 hz
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
        ⟨hk, fun h => hn ((fd _ _).2 ⟨h, (range_iff _).2 ⟨k, hk, rfl⟩⟩),
          u, hu, h₁, h₂⟩, rfl⟩

set_option pp.proofs true in
theorem checkMethod (x y : BitVec 2) : x * y = y * x := by
  show_term bv_decide (config := { solverMode := .proof })

end BallFive
```
