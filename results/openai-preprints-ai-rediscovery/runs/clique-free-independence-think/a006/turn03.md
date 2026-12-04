```lean
private theorem overlay_move_tile {V : Type} [Fintype V] [DecidableEq V]
    (S T : Finset V) (h : S.card = T.card) :
    ∃ e : Equiv.Perm V, S.map e.toEmbedding = T := by
  classical
  let a : {x // x ∈ S} ≃ {x // x ∈ T} :=
    Fintype.equivOfCardEq (by simpa using h)
  let b : {x // x ∉ S} ≃ {x // x ∉ T} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype_compl, Fintype.card_coe, h])
  let u := Equiv.sumCompl (fun x : V => x ∈ S)
  let v := Equiv.sumCompl (fun x : V => x ∈ T)
  let e : Equiv.Perm V := u.symm.trans ((a.sumCongr b).trans v)
  have left (x : {x // x ∈ S}) : e x.val = (a x).val := by
    calc
      _ = e (u (Sum.inl x)) := rfl
      _ = v ((a.sumCongr b) (Sum.inl x)) := by simp [e]
      _ = _ := rfl
  refine ⟨e, Finset.eq_of_subset_of_card_le ?_ (by simpa using h.ge)⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  change e x ∈ T
  rw [left ⟨x, hx⟩]
  exact (a ⟨x, hx⟩).property

theorem overlay_shuffle_moment {V : Type} [Fintype V] [DecidableEq V]
    (A B : Finset (Finset V)) (k : ℕ)
    (hA : ∀ I ∈ A, I.card = k) (hB : ∀ T ∈ B, T.card = k) :
    (Fintype.card V).choose k *
        (∑ π : Equiv.Perm V, (A.filter (fun I => I.map π.toEmbedding ∈ B)).card) =
      Fintype.card (Equiv.Perm V) * A.card * B.card := by
  classical
  let fiber (I T : Finset V) :=
    Finset.univ.filter (fun π : Equiv.Perm V => I.map π.toEmbedding = T)
  have transport (I S T : Finset V) (hst : S.card = T.card) :
      (fiber I S).card ≤ (fiber I T).card := by
    obtain ⟨e, he⟩ := overlay_move_tile S T hst
    let b : Equiv.Perm V ↪ Equiv.Perm V :=
      ⟨fun π => π.trans e, by
        intro π ρ h
        ext x
        apply e.injective
        exact congrArg (fun τ : Equiv.Perm V => τ x) h⟩
    calc
      _ = ((fiber I S).map b).card := by simp
      _ ≤ _ := by
        apply Finset.card_le_card
        intro ρ hρ
        obtain ⟨π, hπ, rfl⟩ := Finset.mem_map.mp hρ
        have hh : I.map π.toEmbedding = S := (Finset.mem_filter.mp hπ).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change I.map (π.trans e).toEmbedding = T
        calc
          _ = (I.map π.toEmbedding).map e.toEmbedding := by
            rw [Finset.map_map] <;> rfl
          _ = T := by rw [hh, he]
  have card_sum {W : Type} (D : Finset W) : D.card = ∑ _x ∈ D, (1 : ℕ) := by simp
  have hits (D : Finset (Finset V)) (I : Finset V) :
      (∑ T ∈ D, (fiber I T).card) =
        ∑ π : Equiv.Perm V, if I.map π.toEmbedding ∈ D then (1 : ℕ) else 0 := by
    simp only [fiber, card_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro π _
    simp
  let K := (Finset.univ : Finset V).powersetCard k
  have hK : K.card = (Fintype.card V).choose k := by simp [K]
  have single (I T : Finset V) (hi : I.card = k) (ht : T.card = k) :
      (Fintype.card V).choose k * (fiber I T).card = Fintype.card (Equiv.Perm V) := by
    calc
      _ = ∑ _S ∈ K, (fiber I T).card := by simp [hK]
      _ = ∑ S ∈ K, (fiber I S).card := by
        apply Finset.sum_congr rfl
        intro S hS
        have hs : S.card = k := (Finset.mem_powersetCard.mp hS).2
        exact Nat.le_antisymm (transport I T S (ht.trans hs.symm))
          (transport I S T (hs.trans ht.symm))
      _ = _ := by
        rw [hits]
        have hall (π : Equiv.Perm V) : I.map π.toEmbedding ∈ K :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simpa using hi⟩
        simp [hall]
  calc
    _ = (Fintype.card V).choose k *
        (∑ I ∈ A, ∑ π : Equiv.Perm V, if I.map π.toEmbedding ∈ B then (1 : ℕ) else 0) := by
      congr 1
      simp only [card_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = ∑ I ∈ A, ∑ T ∈ B, (Fintype.card V).choose k * (fiber I T).card := by
      simp only [← hits, Finset.mul_sum]
    _ = ∑ _I ∈ A, ∑ _T ∈ B, Fintype.card (Equiv.Perm V) := by
      apply Finset.sum_congr rfl
      intro I hi
      apply Finset.sum_congr rfl
      intro T ht
      exact single I T (hA I hi) (hB T ht)
    _ = _ := by simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]

/-- For two gadget layers, take `A,B` to be their independent `k`-sets and
`X,Y` their within-gadget pairs (`j = 2`). The same permutation eliminates
all common independent `k`-sets and leaves at most `L` shared pairs.
No independence assumption between these two events is needed. -/
theorem overlay_shuffle_with_repair_budget {V : Type} [Fintype V] [DecidableEq V]
    (A B X Y : Finset (Finset V)) (k j L : ℕ)
    (hA : ∀ I ∈ A, I.card = k) (hB : ∀ I ∈ B, I.card = k)
    (hX : ∀ I ∈ X, I.card = j) (hY : ∀ I ∈ Y, I.card = j)
    (hbudget :
      (L+1) * (Fintype.card V).choose j * (A.card * B.card) +
          (Fintype.card V).choose k * (X.card * Y.card) <
        (L+1) * (Fintype.card V).choose j * (Fintype.card V).choose k) :
    ∃ π : Equiv.Perm V,
      (A.filter (fun I => I.map π.toEmbedding ∈ B)).card = 0 ∧
      (X.filter (fun I => I.map π.toEmbedding ∈ Y)).card ≤ L := by
  classical
  let bad (π : Equiv.Perm V) := (A.filter (fun I => I.map π.toEmbedding ∈ B)).card
  let coll (π : Equiv.Perm V) := (X.filter (fun I => I.map π.toEmbedding ∈ Y)).card
  let s := (Fintype.card V).choose k
  let t := (Fintype.card V).choose j
  let N := Fintype.card (Equiv.Perm V)
  have hb : s * (∑ π, bad π) = N * A.card * B.card :=
    overlay_shuffle_moment A B k hA hB
  have hc : t * (∑ π, coll π) = N * X.card * Y.card :=
    overlay_shuffle_moment X Y j hX hY
  by_contra hno
  have each (π : Equiv.Perm V) : L+1 ≤ (L+1) * bad π + coll π := by
    by_cases hz : bad π = 0
    · have hn : ¬ coll π ≤ L := fun hh => hno ⟨π, hz, hh⟩
      simp only [hz, Nat.mul_zero, Nat.zero_add]
      omega
    · calc
        L+1 = (L+1)*1 := by simp
        _ ≤ (L+1)*bad π := Nat.mul_le_mul_left _ (by omega)
        _ ≤ _ := by omega
  have lower : N * (L+1) ≤ (L+1) * (∑ π, bad π) + (∑ π, coll π) := by
    calc
      _ = ∑ _π : Equiv.Perm V, (L+1) := by simp [N]
      _ ≤ ∑ π : Equiv.Perm V, ((L+1) * bad π + coll π) :=
        Finset.sum_le_sum fun π _ => each π
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have eq : (s*t) * ((L+1) * (∑ π, bad π) + (∑ π, coll π)) =
      N * ((L+1)*t*(A.card*B.card) + s*(X.card*Y.card)) := by
    calc
      _ = (L+1)*t*(s * ∑ π, bad π) + s*(t * ∑ π, coll π) := by ring
      _ = _ := by rw [hb, hc]; ring
  have hlo := Nat.mul_le_mul_left (s*t) lower
  rw [eq] at hlo
  have hpos : 0 < N := Fintype.card_pos
  apply (not_lt_of_ge hlo)
  calc
    _ < N * ((L+1)*t*s) := Nat.mul_lt_mul_of_pos_left hbudget hpos
    _ = _ := by ring
```
