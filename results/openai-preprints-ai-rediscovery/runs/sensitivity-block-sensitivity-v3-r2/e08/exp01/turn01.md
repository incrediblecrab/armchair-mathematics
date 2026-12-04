```lean
namespace MenuProjection

variable {I K : Type} [DecidableEq I] [Fintype K]

noncomputable def up (U : Finset I) (f : Finset I → Bool) (S : Finset I) : ℕ :=
  (U.filter fun j => j ∉ S ∧ f (insert j S) ≠ f S).card

noncomputable def down (U : Finset I) (f : Finset I → Bool) (S : Finset I) : ℕ :=
  (U.filter fun j => j ∈ S ∧ f (S.erase j) ≠ f S).card

def Menu (p q : ℕ) (U : Finset I) (f : Finset I → Bool) : Prop :=
  ∀ S ⊆ U, q * up U f S + p * down U f S ≤ if f S then 3*p else 3*q

-- Indexing the packing allows projected blocks to coincide without losing mass.
structure Witness (p q : ℕ) (U : Finset I) (f : Finset I → Bool)
    (B : K → Finset I) (w : K → ℝ) : Prop where
  origin : f ∅ = false
  menu : Menu p q U f
  rows : ∀ a, B a ⊆ U ∧ (B a).Nonempty ∧ f (B a) = true ∧ 0 < w a
  loads : ∀ j ∈ U, (∑ a : K, if j ∈ B a then w a else 0) ≤ 1

theorem menu_fix_one {p q : ℕ} {U : Finset I} {f : Finset I → Bool}
    (hm : Menu p q U f) {i : I} (hi : i ∈ U) :
    Menu p q (U.erase i) (fun S => f (insert i S)) := by
  intro S hS
  have hu : up (U.erase i) (fun T => f (insert i T)) S ≤ up U f (insert i S) := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hjU, hjS, hcross⟩ := Finset.mem_filter.mp hj
    obtain ⟨hji, hjU'⟩ := Finset.mem_erase.mp hjU
    exact Finset.mem_filter.mpr ⟨hjU', by simp [hji, hjS],
      by simpa only [Finset.insert_comm] using hcross⟩
  have hd : down (U.erase i) (fun T => f (insert i T)) S ≤ down U f (insert i S) := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hjU, hjS, hcross⟩ := Finset.mem_filter.mp hj
    obtain ⟨hji, hjU'⟩ := Finset.mem_erase.mp hjU
    have he : (insert i S).erase j = insert i (S.erase j) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_insert]
      grind
    exact Finset.mem_filter.mpr ⟨hjU', Finset.mem_insert_of_mem hjS, by rwa [he]⟩
  exact (Nat.add_le_add (Nat.mul_le_mul_left q hu) (Nat.mul_le_mul_left p hd)).trans
    (hm (insert i S) (Finset.insert_subset hi (hS.trans (Finset.erase_subset _ _))))

theorem project_one {p q : ℕ} {U : Finset I} {f : Finset I → Bool}
    {B : K → Finset I} {w : K → ℝ} (H : Witness p q U f B w)
    {i : I} (hi : i ∈ U) (hz : f {i} = false)
    (hext : ∀ a, i ∉ B a → f (insert i (B a)) = true) :
    Witness p q (U.erase i) (fun S => f (insert i S)) (fun a => (B a).erase i) w := by
  refine ⟨by simpa using hz, menu_fix_one H.menu hi, ?_, ?_⟩
  · intro a
    have ha : f (insert i ((B a).erase i)) = true := by
      by_cases hib : i ∈ B a
      · rw [Finset.insert_erase hib]
        exact (H.rows a).2.2.1
      · simpa [Finset.erase_eq_of_notMem hib] using hext a hib
    refine ⟨?_, ?_, ha, (H.rows a).2.2.2⟩
    · intro j hj
      obtain ⟨hji, hjB⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_erase.mpr ⟨hji, (H.rows a).1 hjB⟩
    · apply Finset.nonempty_iff_ne_empty.mpr
      intro hempty
      simpa [hempty, hz] using ha
  · intro j hj
    obtain ⟨hji, hjU⟩ := Finset.mem_erase.mp hj
    simpa [Finset.mem_erase, hji] using H.loads j hjU

theorem obstruction_of_min_dimension {p q : ℕ} {U : Finset I} {f : Finset I → Bool}
    {B : K → Finset I} {w : K → ℝ} (H : Witness p q U f B w)
    (hmin : ∀ (V : Finset I) (g : Finset I → Bool) (C : K → Finset I),
      Witness p q V g C w → U.card ≤ V.card)
    {i : I} (hi : i ∈ U) (hz : f {i} = false) :
    ∃ a, i ∉ B a ∧ f (insert i (B a)) = false := by
  by_contra hn
  have hext (a : K) (ha : i ∉ B a) : f (insert i (B a)) = true := by
    cases hv : f (insert i (B a)) with
    | false => exact (hn ⟨a, ha, hv⟩).elim
    | true => rfl
  have hle := hmin _ _ _ (project_one H hi hz hext)
  have hc := Finset.card_erase_of_mem hi
  have hp := Finset.card_pos.mpr ⟨i, hi⟩
  omega

end MenuProjection
```
