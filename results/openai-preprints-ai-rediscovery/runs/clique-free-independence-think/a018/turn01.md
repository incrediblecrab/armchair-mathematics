```lean
private theorem jointBook_swap {A B : Type*} (X : Finset A) (Y : Finset B)
    (p : A → B → Prop) [∀ a b, Decidable (p a b)] :
    (∑ a ∈ X, (Y.filter (fun b => p a b)).card) =
      ∑ b ∈ Y, (X.filter (fun a => p a b)).card := by
  have count {C : Type*} (S : Finset C) (q : C → Prop) [DecidablePred q] :
      (S.filter q).card = ∑ c ∈ S, if q c then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [count]
  exact Finset.sum_comm

private theorem jointBook_subsets {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (B : Finset V) :
    (((Finset.univ : Finset V).powersetCard k).filter (fun T => T ⊆ B)) =
      B.powersetCard k := by
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  tauto

private theorem jointBook_extensions {V : Type*} [DecidableEq V]
    (B T : Finset V) (m : ℕ) :
    ((B.powersetCard m).filter (fun U => T ⊆ U)).card ≤
      B.card.choose (m - T.card) := by
  classical
  let S := (B.powersetCard m).filter (fun U => T ⊆ U)
  have hm : ∀ U ∈ S, U \ T ∈ B.powersetCard (m - T.card) := by
    intro U hU
    obtain ⟨hmU, htU⟩ := Finset.mem_filter.mp hU
    obtain ⟨hub, huc⟩ := Finset.mem_powersetCard.mp hmU
    exact Finset.mem_powersetCard.mpr
      ⟨fun _ hz => hub (Finset.mem_sdiff.mp hz).1, by
        rw [Finset.card_sdiff_of_subset htU, huc]⟩
  have hi : Set.InjOn (fun U : Finset V => U \ T) (↑S : Set (Finset V)) := by
    intro U hu W hw he
    have htu : T ⊆ U := (Finset.mem_filter.mp (show U ∈ S from hu)).2
    have htw : T ⊆ W := (Finset.mem_filter.mp (show W ∈ S from hw)).2
    change U \ T = W \ T at he
    ext x
    by_cases hx : x ∈ T
    · exact ⟨fun _ => htw hx, fun _ => htu hx⟩
    · simpa [Finset.mem_sdiff, hx] using (Finset.ext_iff.mp he x)
  simpa only [Finset.card_powersetCard, S] using
    (Finset.card_le_card_of_injOn (fun U : Finset V => U \ T) hm hi)

/-- Take `F` to be rich clique spines, `B e` a trimmed book of independent
pages of spine `e`, and `N x` the neighborhood of `x`. The extracted subbook
has simultaneous control of all its `t`-sets: their joint neighborhoods
contain more than `L` spines per vertex, not merely many common vertices. -/
theorem joint_book_extraction {V E : Type*} [Fintype V] [DecidableEq V]
    (X : Finset V) (F : Finset E) (N : V → Finset V) (B : E → Finset V)
    (b m t L : ℕ) (hb : ∀ e ∈ F, (B e).card = b)
    (hbudget : L * (∑ x ∈ X, ((N x).card).choose t) * b.choose (m - t) <
      F.card * b.choose m) :
    ∃ e ∈ F, ∃ U ⊆ B e, U.card = m ∧
      ∀ T ⊆ U, T.card = t →
        L * (X.filter (fun x => T ⊆ N x)).card <
          (F.filter (fun f => T ⊆ B f)).card := by
  classical
  let W := (Finset.univ : Finset V).powersetCard t
  let roots (T : Finset V) := (X.filter (fun x => T ⊆ N x)).card
  let spines (T : Finset V) := (F.filter (fun e => T ⊆ B e)).card
  let bad := W.filter (fun T => spines T ≤ L * roots T)
  let inside (e : E) := bad.filter (fun T => T ⊆ B e)
  have hroot : (∑ T ∈ W, roots T) = ∑ x ∈ X, ((N x).card).choose t := by
    calc
      _ = ∑ x ∈ X, (W.filter (fun T => T ⊆ N x)).card :=
        jointBook_swap W X (fun T x => T ⊆ N x)
      _ = _ := by simp only [W, jointBook_subsets, Finset.card_powersetCard]
  have hmass : (∑ T ∈ bad, spines T) ≤ L * ∑ x ∈ X, ((N x).card).choose t := by
    calc
      _ ≤ ∑ T ∈ bad, L * roots T :=
        Finset.sum_le_sum (fun T hT => (Finset.mem_filter.mp hT).2)
      _ = L * ∑ T ∈ bad, roots T := by rw [Finset.mul_sum]
      _ ≤ L * ∑ T ∈ W, roots T := by
        apply Nat.mul_le_mul_left
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intros
        exact Nat.zero_le _
      _ = _ := by rw [hroot]
  by_contra hn
  have hcost (e : E) (he : e ∈ F) :
      b.choose m ≤ (inside e).card * b.choose (m - t) := by
    let S := (B e).powersetCard m
    have hhit (U : Finset V) (hu : U ∈ S) :
        1 ≤ ((inside e).filter (fun T => T ⊆ U)).card := by
      apply Finset.card_pos.mpr
      by_contra hmiss
      apply hn
      obtain ⟨hub, huc⟩ := Finset.mem_powersetCard.mp hu
      refine ⟨e, he, U, hub, huc, ?_⟩
      intro T htu htc
      apply lt_of_not_ge
      intro hsmall
      have hbad : T ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htc⟩, hsmall⟩
      exact hmiss ⟨T, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hbad, htu.trans hub⟩, htu⟩⟩
    calc
      b.choose m = ∑ _U ∈ S, (1 : ℕ) := by simp [S, hb e he]
      _ ≤ ∑ U ∈ S, ((inside e).filter (fun T => T ⊆ U)).card := Finset.sum_le_sum hhit
      _ = ∑ T ∈ inside e, (S.filter (fun U => T ⊆ U)).card :=
        jointBook_swap S (inside e) (fun U T => T ⊆ U)
      _ ≤ ∑ _T ∈ inside e, b.choose (m - t) := by
        apply Finset.sum_le_sum
        intro T hT
        have hbad : T ∈ bad := (Finset.mem_filter.mp hT).1
        have hw : T ∈ W := (Finset.mem_filter.mp hbad).1
        have ht := (Finset.mem_powersetCard.mp hw).2
        simpa only [S, ht, hb e he] using jointBook_extensions (B e) T m
      _ = _ := by simp [nsmul_eq_mul]
  have hswap : (∑ e ∈ F, (inside e).card) = ∑ T ∈ bad, spines T :=
    jointBook_swap F bad (fun e T => T ⊆ B e)
  apply (not_lt_of_ge ?_) hbudget
  calc
    F.card * b.choose m = ∑ _e ∈ F, b.choose m := by simp [nsmul_eq_mul]
    _ ≤ ∑ e ∈ F, (inside e).card * b.choose (m - t) := Finset.sum_le_sum hcost
    _ = (∑ e ∈ F, (inside e).card) * b.choose (m - t) := by rw [Finset.sum_mul]
    _ ≤ _ := by rw [hswap]; exact Nat.mul_le_mul_right _ hmass
```
