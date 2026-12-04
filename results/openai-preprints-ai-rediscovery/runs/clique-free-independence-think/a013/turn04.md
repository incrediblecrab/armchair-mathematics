```lean
open scoped BigOperators

/-- When `A` and `B` are the independent `k`-set families of two graph layers,
the filtered family counts the independent `k`-sets surviving their overlay.
In particular, a strict product bound below `choose n k` eliminates all of them. -/
set_option maxHeartbeats 800000 in
theorem permuted_layer_intersection_bound {V : Type} [Fintype V] [DecidableEq V]
    (k : ℕ) (A B : Finset (Finset V))
    (hA : ∀ s ∈ A, s.card = k) (hB : ∀ s ∈ B, s.card = k) :
    ∃ p : Equiv.Perm V, (Fintype.card V).choose k *
      (A.filter (fun s => s.map p.toEmbedding ∈ B)).card ≤ A.card * B.card := by
  classical
  let Ω : Finset (Equiv.Perm V) := Finset.univ
  let K := (Finset.univ : Finset V).powersetCard k
  let send (p : Equiv.Perm V) (s : Finset V) := s.map p.toEmbedding
  let fib (s t : Finset V) := Ω.filter (fun p => send p s = t)
  have move {t u : Finset V} (he : t.card = u.card) :
      ∃ g : Equiv.Perm V, send g t = u := by
    let splitF (z : Finset V) : V ≃ (↥z ⊕ ↥((Finset.univ : Finset V) \ z)) :=
      { toFun := fun x => if hx : x ∈ z then Sum.inl ⟨x, hx⟩
            else Sum.inr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
        invFun := Sum.elim (fun a => a.val) (fun b => b.val)
        left_inv := by
          intro x
          by_cases hx : x ∈ z <;> simp [hx]
        right_inv := by
          intro w
          rcases w with a | b
          · simp [a.property]
          · have hb : b.val ∉ z := (Finset.mem_sdiff.mp b.property).2
            simp [hb] }
    let e : ↥t ≃ ↥u := Fintype.equivOfCardEq (by simpa using he)
    let f : ↥((Finset.univ : Finset V) \ t) ≃ ↥((Finset.univ : Finset V) \ u) :=
      Fintype.equivOfCardEq (by
        simp only [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ t),
          Finset.card_sdiff_of_subset (Finset.subset_univ u), he])
    let g : Equiv.Perm V := (splitF t).trans ((Equiv.sumCongr e f).trans (splitF u).symm)
    refine ⟨g, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      have hspl : splitF t x = Sum.inl (⟨x, hx⟩ : ↥t) := by simp [splitF, hx]
      change (splitF u).symm ((Equiv.sumCongr e f) (splitF t x)) ∈ u
      rw [hspl]
      exact (e ⟨x, hx⟩).property
    · simp [send, he]
  have fiber_le (s t u : Finset V) (he : t.card = u.card) :
      (fib s t).card ≤ (fib s u).card := by
    obtain ⟨g, hg⟩ := move he
    let shift : Equiv.Perm V ↪ Equiv.Perm V :=
      ⟨fun p => p.trans g, by
        intro p q hpq
        apply Equiv.ext
        intro x
        exact g.injective (congrArg (fun z : Equiv.Perm V => z x) hpq)⟩
    have hsub : (fib s t).map shift ⊆ fib s u := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      have hqt : send q s = t := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change send (q.trans g) s = u
      calc
        _ = send g (send q s) := by simp only [send, Finset.map_map] <;> rfl
        _ = u := by rw [hqt, hg]
    simpa only [Finset.card_map] using Finset.card_le_card hsub
  have indicator {X : Type} (F : Finset X) (p : X → Prop) [DecidablePred p] :
      (F.filter p).card = ∑ x ∈ F, if p x then 1 else 0 := by
    calc
      (F.filter p).card = ∑ _x ∈ F.filter p, (1 : ℕ) := by simp
      _ = _ := by rw [Finset.sum_filter]
  have count (s : Finset V) (C : Finset (Finset V)) :
      (∑ p ∈ Ω, if send p s ∈ C then (1 : ℕ) else 0) =
        ∑ t ∈ C, (fib s t).card := by
    symm
    calc
      _ = ∑ t ∈ C, ∑ p ∈ Ω, if send p s = t then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl (fun t _ => indicator Ω (fun p => send p s = t))
      _ = ∑ p ∈ Ω, ∑ t ∈ C, if send p s = t then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : send p s ∈ C <;> simp [hp]
  have row (s : Finset V) (hs : s ∈ A) :
      K.card * (∑ p ∈ Ω, if send p s ∈ B then (1 : ℕ) else 0) = Ω.card * B.card := by
    have con (C : Finset (Finset V)) (hC : ∀ t ∈ C, t.card = k) :
        (∑ p ∈ Ω, if send p s ∈ C then (1 : ℕ) else 0) = C.card * (fib s s).card := by
      rw [count s C]
      calc
        _ = ∑ _t ∈ C, (fib s s).card := by
          apply Finset.sum_congr rfl
          intro t ht
          have he := (hC t ht).trans (hA s hs).symm
          exact le_antisymm (fiber_le s t s he) (fiber_le s s t he.symm)
        _ = _ := by simp
    have hmem (p : Equiv.Perm V) : send p s ∈ K := by
      apply Finset.mem_powersetCard.mpr
      exact ⟨Finset.subset_univ _, by simpa [send] using hA s hs⟩
    have hΩ : Ω.card = K.card * (fib s s).card := by
      simpa [hmem] using con K (fun t ht => (Finset.mem_powersetCard.mp ht).2)
    rw [con B hB, hΩ]
    ac_rfl
  let nbad (p : Equiv.Perm V) := (A.filter (fun s => send p s ∈ B)).card
  have total : (∑ p ∈ Ω, K.card * nbad p) = Ω.card * (A.card * B.card) := by
    calc
      _ = K.card * (∑ p ∈ Ω, ∑ s ∈ A, if send p s ∈ B then (1 : ℕ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        exact congrArg (fun z : ℕ => K.card * z) (indicator A (fun s => send p s ∈ B))
      _ = K.card * (∑ s ∈ A, ∑ p ∈ Ω, if send p s ∈ B then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
      _ = ∑ _s ∈ A, Ω.card * B.card := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun s hs => row s hs)
      _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hk : K.card = (Fintype.card V).choose k := by simp [K]
  by_contra! h
  have hm (p : Equiv.Perm V) : A.card * B.card + 1 ≤ K.card * nbad p := by
    rw [hk]
    exact Nat.succ_le_of_lt (h p)
  have hle : (∑ _p ∈ Ω, A.card * B.card + 1) ≤ ∑ p ∈ Ω, K.card * nbad p :=
    Finset.sum_le_sum (fun p _ => hm p)
  have hc : (∑ _p ∈ Ω, A.card * B.card + 1) = Ω.card * (A.card * B.card + 1) := by simp
  rw [hc, total, Nat.mul_succ] at hle
  have hp : 0 < Ω.card := Finset.card_pos.mpr ⟨Equiv.refl V, Finset.mem_univ _⟩
  omega
```
