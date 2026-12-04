```lean
theorem good_of_tripartite_with_at_most_one_arc_in_one_direction
    {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop}
    (hr : IsOriented r) (c : V → Fin 3)
    (proper : ∀ {x y}, r x y → c x ≠ c y)
    (b a : V)
    (rare : ∀ {x y}, r x y → c x = 0 → c y = 1 → x = b ∧ y = a) :
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card := by
  have palette : ∀ i j k s : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      s = i ∨ s = j ∨ s = k := by decide
  classical
  let d (x : V) := (firstNeighbors r x).card
  change ∃ v, d v ≤ (secondNeighbors r v).card
  by_contra! hbad
  have memF (x y : V) : y ∈ firstNeighbors r x ↔ r x y := by
    simp [firstNeighbors]
  have two {x y z : V} (hxy : r x y) (hyz : r y z) (hn : ¬ r x z) :
      z ∈ secondNeighbors r x := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hn, y, hxy, hyz⟩
    rintro rfl
    exact hr.asymmetric hxy hyz
  have common {x y : V} (hxy : r x y) (hd : d x ≤ d y) :
      ∃ z, r x z ∧ r y z := by
    by_contra hn
    have sub : firstNeighbors r y ⊆ secondNeighbors r x := by
      intro z hz
      have hyz := (memF y z).mp hz
      exact two hxy hyz (fun hxz => hn ⟨z, hxz, hyz⟩)
    exact (not_lt_of_ge hd) ((Finset.card_le_card sub).trans_lt (hbad x))
  obtain ⟨v, _, mv⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have hF : (firstNeighbors r v).Nonempty :=
    Finset.card_pos.mp ((Nat.zero_le _).trans_lt (hbad v))
  obtain ⟨u, hu, mu⟩ := Finset.exists_min_image (firstNeighbors r v) d hF
  let U := {y : V // r v y}
  have internal (y : U) : ∃ z : U, r y.val z.val := by
    obtain ⟨z, hz, hy⟩ := common y.property (mv y.val (Finset.mem_univ _))
    exact ⟨⟨z, hz⟩, hy⟩
  choose f hf using internal
  let q : ℕ → U := Nat.rec (motive := fun _ => U)
    ⟨u, (memF v u).mp hu⟩ (fun _ t => f t)
  let p (n : ℕ) : V := (q n).val
  have root (n : ℕ) : r v (p n) := (q n).property
  have step (n : ℕ) : r (p n) (p (n+1)) := hf (q n)
  have baseMin (n : ℕ) : d (p 0) ≤ d (p n) :=
    mu (p n) ((memF _ _).mpr (root n))
  have pal (n : ℕ) (s : Fin 3) :
      s = c v ∨ s = c (p n) ∨ s = c (p (n+1)) :=
    palette _ _ _ _ (proper (root n)) (proper (step n)) (proper (root (n+1)))
  have hits (s : Fin 3) (hs : s ≠ c v) (n : ℕ) :
      c (p n) = s ∨ c (p (n+1)) = s := by
    rcases (pal n s).resolve_left hs with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have noStar (z : V) (h : ∀ n, p n = z ∨ p (n+1) = z) : False := by
    have skip (n : ℕ) : p n ≠ p (n+2) := by
      intro e
      apply hr.asymmetric (step n)
      rw [e]
      exact step (n+1)
    by_cases h1 : p 1 = z
    · rcases h 2 with h2 | h3
      · exact (proper (step 1)) (congrArg c (h1.trans h2.symm))
      · exact skip 1 (h1.trans h3.symm)
    · have h0 : p 0 = z := (h 0).resolve_right h1
      have h2 : p 2 = z := (h 1).resolve_left h1
      exact skip 0 (h0.trans h2.symm)
  by_cases hv0 : c v = 0
  · apply noStar a
    intro n
    rcases hits 1 (by rw [hv0]; decide) n with h | h
    · exact Or.inl (rare (root n) hv0 h).2
    · exact Or.inr (rare (root (n+1)) hv0 h).2
  by_cases hv1 : c v = 1
  · have shared {n : ℕ} {z : V} (hx : r (p n) z) (hy : r (p (n+1)) z) :
        z = a ∧ (p n = b ∨ p (n+1) = b) := by
      have hz : c z = 1 := by
        rcases pal n (c z) with e | e | e
        · exact e.trans hv1
        · exact ((proper hx) e.symm).elim
        · exact ((proper hy) e.symm).elim
      rcases hits 0 (Ne.symm hv0) n with h | h
      · obtain ⟨hb, ha⟩ := rare hx h hz
        exact ⟨ha, Or.inl hb⟩
      · obtain ⟨hb, ha⟩ := rare hy h hz
        exact ⟨ha, Or.inr hb⟩
    have descend (n : ℕ) : d (p (n+1)) ≤ d (p n) := by
      have sub : firstNeighbors r (p (n+1)) ⊆ insert a (secondNeighbors r (p n)) := by
        intro z hz
        have hy := (memF _ _).mp hz
        by_cases hx : r (p n) z
        · exact Finset.mem_insert.mpr (Or.inl (shared hx hy).1)
        · exact Finset.mem_insert.mpr (Or.inr (two (step n) hy hx))
      calc
        d (p (n+1)) ≤ (insert a (secondNeighbors r (p n))).card :=
          Finset.card_le_card sub
        _ ≤ (secondNeighbors r (p n)).card + 1 := by
          by_cases h : a ∈ secondNeighbors r (p n) <;> simp [h]
        _ ≤ d (p n) := Nat.succ_le_of_lt (hbad (p n))
    have top (n : ℕ) : d (p n) ≤ d (p 0) := by
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact (descend n).trans ih
    apply noStar b
    intro n
    obtain ⟨z, hx, hy⟩ := common (step n) ((top n).trans (baseMin (n+1)))
    exact (shared hx hy).2
  · have tail_eq (n : ℕ) (hn : c (p n) = 0) : p n = b := by
      rcases hits 1 (Ne.symm hv1) n with h | h
      · exact ((by decide : (0 : Fin 3) ≠ 1) (hn.symm.trans h)).elim
      · exact (rare (step n) hn h).1
    apply noStar b
    intro n
    exact (hits 0 (Ne.symm hv0) n).imp (tail_eq n) (tail_eq (n+1))
```
