```lean
/-- Count a surviving block by adding `j` of its live vertices and marking
one of the additions. Unlike a majority-of-the-trace bound, this works when
`j ≤ k`: an output `W` pays at most `a * W.card` marked incidences. -/
theorem joint_survival_layer_incidence {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A C : Finset V)
    (B : V → Finset V)
    (hsub : ∀ u ∈ C, B u ⊆ A)
    (hind : ∀ u ∈ C, ∀ x ∈ B u, ∀ y ∈ B u, ¬ G.Adj x y)
    (a k t j : ℕ)
    (hcap : ∀ x ∈ A, (C.filter (fun u => x ∈ B u)).card ≤ a) :
    let Ω := A.powerset.filter (fun K => ∀ x ∈ K, ∀ y ∈ K, ¬ G.Adj x y)
    let live := fun u (J : Finset V) => (B u).filter (fun x => ∀ y ∈ J, ¬ G.Adj x y)
    let good := fun u => Ω.filter (fun J =>
      J.card ≤ k ∧ Disjoint J (B u) ∧ t ≤ (live u J).card)
    let layer := Ω.filter (fun W => j ≤ W.card ∧ W.card ≤ k + j)
    j * (t.choose j * ∑ u ∈ C, (good u).card) ≤ a * ∑ W ∈ layer, W.card := by
  intro Ω live good layer
  have memΩ {W : Finset V} :
      W ∈ Ω ↔ W ⊆ A ∧ ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y := by
    simp only [Ω, Finset.mem_filter, Finset.mem_powerset]
  let target := fun u => layer.filter (fun W => (W ∩ B u).card = j)
  have per (u : V) (hu : u ∈ C) :
      t.choose j * (good u).card ≤ (target u).card := by
    let F := (good u).sigma (fun J => (live u J).powersetCard j)
    have pack {J L : Finset V} (hg : J ∈ good u) (hl : L ∈ (live u J).powersetCard j) :
        J ∪ L ∈ target u ∧ (J ∪ L) \ B u = J ∧ (J ∪ L) ∩ B u = L := by
      obtain ⟨hJ, hk, hd, _⟩ := Finset.mem_filter.mp hg
      obtain ⟨hJA, hJI⟩ := memΩ.mp hJ
      obtain ⟨hL, hc⟩ := Finset.mem_powersetCard.mp hl
      have hb : L ⊆ B u := fun _ hx => (Finset.mem_filter.mp (hL hx)).1
      have hf {x : V} (hx : x ∈ L) : ∀ y ∈ J, ¬ G.Adj x y :=
        (Finset.mem_filter.mp (hL hx)).2
      have hi : (J ∪ L) ∩ B u = L := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hy⟩
          · exact (Finset.disjoint_left.mp hd hx hy).elim
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, hb hx⟩
      have ho : (J ∪ L) \ B u = J := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hy⟩
          · exact hx
          · exact (hy (hb hx)).elim
        · intro hx
          exact ⟨Or.inl hx, Finset.disjoint_left.mp hd hx⟩
      have hm : J ∪ L ∈ Ω := by
        apply memΩ.mpr
        refine ⟨Finset.union_subset hJA (fun _ hx => hsub u hu (hb hx)), ?_⟩
        intro x hx y hy
        rcases Finset.mem_union.mp hx with hx | hx <;>
          rcases Finset.mem_union.mp hy with hy | hy
        · exact hJI x hx y hy
        · exact fun h => hf hy x hx h.symm
        · exact hf hx y hy
        · exact hind u hu x (hb hx) y (hb hy)
      have hlo := Finset.card_le_card
        (show L ⊆ J ∪ L from fun _ hx => Finset.mem_union.mpr (Or.inr hx))
      have hhi := Finset.card_union_le J L
      have hw : J ∪ L ∈ layer := Finset.mem_filter.mpr ⟨hm, by omega, by omega⟩
      exact ⟨Finset.mem_filter.mpr ⟨hw, hi ▸ hc⟩, ho, hi⟩
    calc
      t.choose j * (good u).card = ∑ _J ∈ good u, t.choose j := by simp [Nat.mul_comm]
      _ ≤ ∑ J ∈ good u, ((live u J).powersetCard j).card := by
        apply Finset.sum_le_sum
        intro J hJ
        rw [Finset.card_powersetCard]
        have ht : t ≤ (live u J).card := (Finset.mem_filter.mp hJ).2.2.2
        first | exact Nat.choose_le_choose j ht | exact Nat.choose_le_choose ht j | exact?
      _ = F.card := by simp [F, Finset.card_sigma]
      _ ≤ (target u).card := by
        apply Finset.card_le_card_of_injOn
          (fun p : Sigma (fun _ : Finset V => Finset V) => p.1 ∪ p.2)
        · rintro ⟨J, L⟩ hp
          obtain ⟨hg, hl⟩ := Finset.mem_sigma.mp hp
          exact (pack hg hl).1
        · rintro ⟨J, L⟩ hp ⟨K, M⟩ hq he
          change J ∪ L = K ∪ M at he
          obtain ⟨hg, hl⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hg', hl'⟩ := Finset.mem_sigma.mp hq
          obtain ⟨_, hJ, hL⟩ := pack hg hl
          obtain ⟨_, hK, hM⟩ := pack hg' hl'
          have h₁ : J = K :=
            hJ.symm.trans ((congrArg (fun W : Finset V => W \ B u) he).trans hK)
          have h₂ : L = M :=
            hL.symm.trans ((congrArg (fun W : Finset V => W ∩ B u) he).trans hM)
          cases h₁
          cases h₂
          rfl
  have count (T : Finset V) (p : V → Prop) [DecidablePred p] :
      (T.filter p).card = ∑ x ∈ T, (if p x then 1 else 0 : ℕ) := by
    calc
      _ = ∑ _x ∈ T.filter p, (1 : ℕ) := by simp
      _ = _ := by rw [Finset.sum_filter]
  have cost (W : Finset V) (hW : W ∈ layer) :
      (∑ u ∈ C, if (W ∩ B u).card = j then j else 0) ≤ a * W.card := by
    calc
      _ ≤ ∑ u ∈ C, (W ∩ B u).card := by
        apply Finset.sum_le_sum
        intro u _
        split_ifs with h
        · exact h.ge
        · exact Nat.zero_le _
      _ = ∑ u ∈ C, ∑ x ∈ W, (if x ∈ B u then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro u _
        have e : W ∩ B u = W.filter (fun x => x ∈ B u) := by ext x; simp
        rw [e]
        exact count W _
      _ = ∑ x ∈ W, ∑ u ∈ C, (if x ∈ B u then 1 else 0 : ℕ) := Finset.sum_comm
      _ ≤ ∑ _x ∈ W, a := by
        apply Finset.sum_le_sum
        intro x hx
        rw [← count]
        exact hcap x ((memΩ.mp (Finset.mem_filter.mp hW).1).1 hx)
      _ = a * W.card := by simp [Nat.mul_comm]
  calc
    j * (t.choose j * ∑ u ∈ C, (good u).card) =
        ∑ u ∈ C, j * (t.choose j * (good u).card) := by simp only [Finset.mul_sum]
    _ ≤ ∑ u ∈ C, j * (target u).card :=
      Finset.sum_le_sum (fun u hu => Nat.mul_le_mul_left j (per u hu))
    _ = ∑ u ∈ C, ∑ W ∈ layer, if (W ∩ B u).card = j then j else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      calc
        _ = ∑ _W ∈ target u, j := by simp [Nat.mul_comm]
        _ = _ := by rw [target, Finset.sum_filter]
    _ = ∑ W ∈ layer, ∑ u ∈ C, if (W ∩ B u).card = j then j else 0 := Finset.sum_comm
    _ ≤ ∑ W ∈ layer, a * W.card := Finset.sum_le_sum cost
    _ = _ := by rw [Finset.mul_sum]
```
