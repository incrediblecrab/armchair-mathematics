```lean
namespace ClassRepair

open _root_.Problem.Problem.N60Repair

def Same {I : Type} (f : (I → Bool) → Bool) (i j : I) : Prop :=
  ∀ z, f (flip z {i}) = f (flip z {j})

theorem commute {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [flip, ha, hb]

theorem same_at {I : Type} {f : (I → Bool) → Bool} {i j : I}
    (h : Same f i j) (x : I → Bool) (A : Finset I) :
    f (flip (flip x {i}) A) = f (flip (flip x {j}) A) := by
  rw [commute x {i} A, commute x {j} A]
  exact h _

theorem cancel_insert {I : Type} [DecidableEq I] (x : I → Bool) (B : Finset I)
    {i : I} (hi : i ∉ B) :
    flip (flip x {i}) (insert i B) = flip x B := by
  funext z
  by_cases h : z = i
  · subst z; simp [flip, hi]
  · simp [flip, h]

noncomputable def losses {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (y : I → Bool) (W : K → Finset I) : Finset K :=
  Finset.univ.filter fun k => ∀ A ⊆ W k, f (flip y A) = f y

theorem mem_losses {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (y : I → Bool) (W : K → Finset I) (k : K) :
    k ∈ losses f y W ↔ ∀ A ⊆ W k, f (flip y A) = f y := by
  classical
  simp [losses]

set_option maxHeartbeats 800000 in
theorem simultaneous {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (p : I) (neutral : f (flip x {p}) = f x)
    (D : Finset K) (u : ↥D → I) (hu : ∀ d, u d ∈ W d.val)
    (copies : ∀ d, Same f p (u d)) :
    D.card ≤ (losses f (flip x {p}) W).card := by
  classical
  let y := flip x {p}
  let L := losses f y W
  change D.card ≤ L.card
  by_contra! small
  have le : Fintype.card ↥L ≤ Fintype.card ↥D := by simpa using small.le
  let t : ↥L ↪ ↥D := (Fintype.equivFin ↥L).toEmbedding.trans
    ((Fin.castLEEmb le).trans (Fintype.equivFin ↥D).symm.toEmbedding)
  let core (k : K) := if h : k ∈ D then (W k).erase (u ⟨k,h⟩) else W k
  have sub (k : K) : core k ⊆ W k := by
    by_cases h : k ∈ D
    · simpa [core, h] using Finset.erase_subset (u ⟨k,h⟩) (W k)
    · simp [core, h]
  have fresh (k : K) (d : ↥D) : u d ∉ core k := by
    by_cases h : k = d.val
    · subst k; simp [core, d.property]
    · exact fun hz => Finset.disjoint_left.mp (pack.1 h) (sub k hz) (hu d)
  have inj : Function.Injective u := by
    intro d e h
    apply Subtype.ext
    by_contra ne
    exact Finset.disjoint_left.mp (pack.1 ne) (hu d) (h.symm ▸ hu e)
  have donor (k : K) (h : k ∈ D) : f (flip y (core k)) ≠ f y := by
    dsimp only [y]
    rw [same_at (copies ⟨k,h⟩), neutral]
    simp only [core, dif_pos h]
    rw [shift_erase x (W k) (hu ⟨k,h⟩)]
    exact pack.2 k
  let V (k : K) := if h : k ∈ L then insert (u (t ⟨k,h⟩)) (core k) else core k
  have incl (k : K) : core k ⊆ V k := by
    by_cases h : k ∈ L
    · simpa [V, h] using Finset.subset_insert (u (t ⟨k,h⟩)) (core k)
    · simp [V, h]
  have parts (k : K) (z : I) (hz : z ∈ V k) :
      z ∈ core k ∨ ∃ h : k ∈ L, z = u (t ⟨k,h⟩) := by
    by_cases h : k ∈ L
    · simp only [V, dif_pos h, Finset.mem_insert] at hz
      exact hz.elim (fun e => Or.inr ⟨h,e⟩) Or.inl
    · exact Or.inl (by simpa [V, h] using hz)
  have sep : Pairwise fun k j => Disjoint (V k) (V j) := by
    intro k j ne
    apply Finset.disjoint_left.mpr
    intro z hk hj
    rcases parts k z hk with a | ⟨h,e⟩ <;> rcases parts j z hj with b | ⟨h',e'⟩
    · exact Finset.disjoint_left.mp (pack.1 ne) (sub k a) (sub j b)
    · exact fresh k _ (e' ▸ a)
    · exact fresh j _ (e ▸ b)
    · exact ne (congrArg Subtype.val (t.injective (inj (e.symm.trans e'))))
  have alive (k : K) : ∃ A ⊆ V k, f (flip y A) ≠ f y := by
    by_cases hd : k ∈ D
    · exact ⟨core k, incl k, donor k hd⟩
    have ck : core k = W k := by simp [core, hd]
    by_cases hl : k ∈ L
    · let d := t ⟨k,hl⟩
      have fr : u d ∉ W k := ck ▸ fresh k d
      refine ⟨V k, Finset.Subset.rfl, ?_⟩
      change f (flip (flip x {p}) (V k)) ≠ f (flip x {p})
      rw [same_at (copies d), neutral]
      simp only [V, dif_pos hl, ck]
      rw [cancel_insert x (W k) fr]
      exact pack.2 k
    · have hnot : ¬ (∀ A ⊆ W k, f (flip y A) = f y) :=
        fun h => hl ((mem_losses f y W k).mpr h)
      push_neg at hnot
      simpa [V, hl, ck] using hnot
  choose Z hZ hit using alive
  have low := floor y Z ⟨fun {a b} h => (sep h).mono (hZ a) (hZ b), hit⟩
  have bound : (∑ k, (Z k).card) ≤ ∑ k, (V k).card :=
    Finset.sum_le_sum fun k _ => Finset.card_le_card (hZ k)
  have trim (k : K) : (core k).card + (if k ∈ D then 1 else 0) = (W k).card := by
    by_cases h : k ∈ D
    · simpa [core, h] using Finset.card_erase_add_one (hu ⟨k,h⟩)
    · simp [core, h]
  have grow (k : K) : (V k).card = (core k).card + (if k ∈ L then 1 else 0) := by
    by_cases h : k ∈ L
    · simp [V, h, fresh]
    · simp [V, h]
  have eq₁ : (∑ k, (core k).card) + D.card = ∑ k, (W k).card := by
    simpa [Finset.sum_add_distrib] using
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => trim k)
  have eq₂ : (∑ k, (V k).card) = (∑ k, (core k).card) + L.card := by
    simpa [Finset.sum_add_distrib] using
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => grow k)
  omega

end ClassRepair
```
