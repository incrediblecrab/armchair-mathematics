```lean
section
open Classical
open scoped BigOperators

/-- Exact blocker-count profile on an oriented edge. On the left, all `j` occupied
neighbors of `u` are also neighbors of `x`. Removing them leaves `T`; inserting
`u` into `T` then gives an independent set containing `u`. The predicate `Q`
can retain both the total size of `T` and the number of remaining blockers of `x`.
On the reverse switch, *every* choice of `j` available common neighbors works. -/
theorem exposed_edge_blocker_profile {V : Type} [Fintype V] (G : SimpleGraph V)
    (hf : G.CliqueFree 4) {u x : V} (hux : G.Adj u x)
    (j : ℕ) (Q : Finset V → Prop) :
    let N : V → Finset V := fun v => Finset.univ.filter (G.Adj v)
    let stable : Finset V → Prop := fun S => ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b
    let outside := (Finset.univ.erase u) \ N u
    let avail := fun T : Finset V =>
      (N u ∩ N x).filter (fun a => ∀ b ∈ T, ¬ G.Adj a b)
    ((Finset.univ : Finset (Finset V)).filter (fun I =>
      stable I ∧ u ∉ I ∧ I ∩ N u ⊆ N x ∧ (I ∩ N u).card = j ∧ Q (I \ N u))).card =
      ∑ T ∈ outside.powerset.filter (fun T => stable T ∧ Q T),
        (avail T).card.choose j := by
  classical
  intro N stable outside avail
  have hN {a b : V} : b ∈ N a ↔ G.Adj a b := by simp [N]
  have neAdj {a b : V} (h : G.Adj a b) : a ≠ b := by
    rintro rfl
    simpa using h
  have rev {a b : V} (h : G.Adj a b) : G.Adj b a := by
    first | exact h.symm | exact G.symm h | exact G.adj_symm h
  have common : stable (N u ∩ N x) := by
    intro a ha b hb hab
    have hua := hN.mp (Finset.mem_inter.mp ha).1
    have hxa := hN.mp (Finset.mem_inter.mp ha).2
    have hub := hN.mp (Finset.mem_inter.mp hb).1
    have hxb := hN.mp (Finset.mem_inter.mp hb).2
    apply hf ({u, x, a, b} : Finset V)
    constructor
    · intro v hv w hw hvw
      change v ∈ ({u, x, a, b} : Finset V) at hv
      change w ∈ ({u, x, a, b} : Finset V) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with h | h | h | h <;> subst v <;>
        rcases hw with h | h | h | h <;> subst w <;>
        first | exact (hvw rfl).elim | assumption | exact rev (by assumption)
    · simp [neAdj hux, neAdj hua, neAdj hub, neAdj hxa, neAdj hxb, neAdj hab]
  have recover (I : Finset V) : (I \ N u) ∪ (I ∩ N u) = I := by
    ext a
    by_cases ha : a ∈ N u <;> simp [ha]
  have splitParts {T S : Finset V} (hT : T ⊆ outside) (hS : S ⊆ avail T) :
      (T ∪ S) \ N u = T ∧ (T ∪ S) ∩ N u = S := by
    have ht {a : V} (ha : a ∈ T) : a ∉ N u := (Finset.mem_sdiff.mp (hT ha)).2
    have hs {a : V} (ha : a ∈ S) : a ∈ N u :=
      (Finset.mem_inter.mp (Finset.mem_filter.mp (hS ha)).1).1
    constructor
    · ext a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.elim id (fun ha => (h.2 (hs ha)).elim),
        fun ha => ⟨Or.inl ha, ht ha⟩⟩
    · ext a
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun h => h.1.elim (fun ha => (ht ha h.2).elim) id,
        fun ha => ⟨Or.inr ha, hs ha⟩⟩
  let src := (Finset.univ : Finset (Finset V)).filter (fun I =>
    stable I ∧ u ∉ I ∧ I ∩ N u ⊆ N x ∧ (I ∩ N u).card = j ∧ Q (I \ N u))
  let roots := outside.powerset.filter (fun T => stable T ∧ Q T)
  let dst : Finset (Σ _ : Finset V, Finset V) :=
    roots.sigma (fun T => (avail T).powersetCard j)
  have hc : dst.card = ∑ T ∈ roots, (avail T).card.choose j := by
    simp only [dst, Finset.card_sigma, Finset.card_powersetCard]
  change src.card = ∑ T ∈ roots, (avail T).card.choose j
  rw [← hc]
  let enc (I : Finset V) : Σ _ : Finset V, Finset V := ⟨I \ N u, I ∩ N u⟩
  apply Finset.card_bij (fun I _ => enc I)
  · intro I hi
    obtain ⟨hI, hu, hx, hj, hQ⟩ := (Finset.mem_filter.mp hi).2
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, ?_, hQ⟩
      · intro a ha
        obtain ⟨haI, han⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
          ⟨fun e => hu (e ▸ haI), Finset.mem_univ a⟩, han⟩
      · intro a ha b hb
        exact hI a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
    · apply Finset.mem_powersetCard.mpr
      refine ⟨?_, hj⟩
      intro a ha
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).2, hx ha⟩,
          fun b hb => hI a (Finset.mem_inter.mp ha).1 b (Finset.mem_sdiff.mp hb).1⟩
  · intro I _ J _ he
    have h₁ : I \ N u = J \ N u := congrArg Sigma.fst he
    have h₂ : I ∩ N u = J ∩ N u :=
      congrArg (fun p : Σ _ : Finset V, Finset V => p.2) he
    simpa only [recover] using congrArg₂ (fun A B : Finset V => A ∪ B) h₁ h₂
  · rintro ⟨T, S⟩ hTS
    obtain ⟨hT, hS⟩ := Finset.mem_sigma.mp hTS
    obtain ⟨hTo, hstab, hQ⟩ := Finset.mem_filter.mp hT
    have hOut := Finset.mem_powerset.mp hTo
    obtain ⟨hAv, hj⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨eT, eS⟩ := splitParts hOut hAv
    have hm {a : V} (ha : a ∈ S) :
        a ∈ N u ∩ N x ∧ ∀ b ∈ T, ¬ G.Adj a b := Finset.mem_filter.mp (hAv ha)
    refine ⟨T ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · constructor
      · intro a ha b hb
        rcases Finset.mem_union.mp ha with ha | ha <;>
          rcases Finset.mem_union.mp hb with hb | hb
        · exact hstab a ha b hb
        · exact fun h => (hm hb).2 a ha (rev h)
        · exact (hm ha).2 b hb
        · exact common a (hm ha).1 b (hm hb).1
      · rw [eS, eT]
        refine ⟨?_, fun _ ha => (Finset.mem_inter.mp (hm ha).1).2, hj, hQ⟩
        intro hu
        rcases Finset.mem_union.mp hu with ht | hs
        · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hOut ht)).1).1 rfl
        · exact neAdj (hN.mp (Finset.mem_inter.mp (hm hs).1).1) rfl
    · change (⟨(T ∪ S) \ N u, (T ∪ S) ∩ N u⟩ : Σ _ : Finset V, Finset V) = ⟨T, S⟩
      rw [eT, eS]

end
```
