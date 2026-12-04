```lean
private theorem overlay_budget_transport {V : Type*} [Fintype V] [DecidableEq V]
    {s t : Finset V} (h : s.card = t.card) :
    ∃ e : Equiv.Perm V, s.map e.toEmbedding = t := by
  classical
  have hc : Fintype.card {x : V // x ∈ s} = Fintype.card {x : V // x ∈ t} := by
    simpa using h
  have hd : Fintype.card {x : V // x ∉ s} = Fintype.card {x : V // x ∉ t} := by
    simp only [Fintype.card_subtype_compl, hc]
  obtain ⟨a⟩ := Fintype.card_eq.mp hc
  obtain ⟨b⟩ := Fintype.card_eq.mp hd
  let e : Equiv.Perm V :=
    { toFun := fun x => if hx : x ∈ s then (a ⟨x, hx⟩).val else (b ⟨x, hx⟩).val
      invFun := fun y => if hy : y ∈ t then (a.symm ⟨y, hy⟩).val else (b.symm ⟨y, hy⟩).val
      left_inv := by
        intro x
        by_cases hx : x ∈ s
        · simp [hx, (a ⟨x, hx⟩).property]
        · simp [hx, (b ⟨x, hx⟩).property]
      right_inv := by
        intro y
        by_cases hy : y ∈ t
        · simp [hy, (a.symm ⟨y, hy⟩).property]
        · simp [hy, (b.symm ⟨y, hy⟩).property] }
  refine ⟨e, Finset.ext fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    change e x ∈ t
    simp [e, hx]
  · intro hy
    let x := a.symm ⟨y, hy⟩
    refine Finset.mem_map.mpr ⟨x.val, x.property, ?_⟩
    change e x.val = y
    simp [e, x, (a.symm ⟨y, hy⟩).property]

private theorem overlay_budget_mass {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (B : Finset (Finset V)) (hB : ∀ t ∈ B, t.card = s.card) :
    (∑ g : Equiv.Perm V, if s.map g.toEmbedding ∈ B then (1 : ℝ) else 0) =
      (Fintype.card (Equiv.Perm V) : ℝ) * (B.card : ℝ) /
        ((Fintype.card V).choose s.card : ℝ) := by
  classical
  let m (t : Finset V) : ℝ :=
    ∑ g : Equiv.Perm V, if s.map g.toEmbedding = t then (1 : ℝ) else 0
  have uniform (t : Finset V) (ht : t.card = s.card) : m t = m s := by
    obtain ⟨f, hf⟩ := overlay_budget_transport ht
    let E : Equiv.Perm (Equiv.Perm V) :=
      { toFun := fun g => g.trans f
        invFun := fun g => g.trans f.symm
        left_inv := by intro g; ext x; simp
        right_inv := by intro g; ext x; simp }
    have he (g : Equiv.Perm V) :
        s.map g.toEmbedding = t ↔ s.map (g.trans f).toEmbedding = s := by
      calc
        s.map g.toEmbedding = t ↔
            (s.map g.toEmbedding).map f.toEmbedding = t.map f.toEmbedding := by
              first | simp | exact (Finset.map_injective f.toEmbedding).eq_iff.symm
        _ ↔ s.map (g.trans f).toEmbedding = s := by rw [hf, Finset.map_map] <;> rfl
    calc
      m t = ∑ g : Equiv.Perm V, if s.map (E g).toEmbedding = s then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro g _
        change (if s.map g.toEmbedding = t then (1 : ℝ) else 0) =
          (if s.map (g.trans f).toEmbedding = s then 1 else 0)
        by_cases h : s.map g.toEmbedding = t
        · rw [if_pos h, if_pos ((he g).mp h)]
        · rw [if_neg h, if_neg (fun h' => h ((he g).mpr h'))]
      _ = m s := by
        first
        | exact Equiv.sum_comp E
            (fun g : Equiv.Perm V => if s.map g.toEmbedding = s then (1 : ℝ) else 0)
        | exact Fintype.sum_equiv E _ _ (fun _ => rfl)
  have total (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = s.card) :
      (∑ g : Equiv.Perm V, if s.map g.toEmbedding ∈ T then (1 : ℝ) else 0) =
        (T.card : ℝ) * m s := by
    calc
      _ = ∑ t ∈ T, m t := by
        dsimp only [m]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro g _
        simp
      _ = ∑ _t ∈ T, m s := Finset.sum_congr rfl (fun t ht => uniform t (hT t ht))
      _ = _ := by simp [nsmul_eq_mul]
  let X := (Finset.univ : Finset V).powersetCard s.card
  have hx (g : Equiv.Perm V) : s.map g.toEmbedding ∈ X :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩
  have hall := total X (fun t ht => (Finset.mem_powersetCard.mp ht).2)
  simp only [hx, ite_true] at hall
  have hmass : (Fintype.card (Equiv.Perm V) : ℝ) =
      ((Fintype.card V).choose s.card : ℝ) * m s := by
    simpa [X, Finset.card_powersetCard, nsmul_eq_mul] using hall
  have hn : 0 < (Fintype.card V).choose s.card := Nat.choose_pos (Finset.card_le_univ s)
  have hd : ((Fintype.card V).choose s.card : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [total B hB, eq_div_iff hd, hmass]
  ring

theorem overlay_avoiding_restriction {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
    (k : J → ℕ) (A B : J → Finset (Finset V)) (hk : ∀ i, 0 < k i)
    (hA : ∀ i s, s ∈ A i → s.card = k i) (hB : ∀ i t, t ∈ B i → t.card = k i) :
    ∃ (g : Equiv.Perm V) (U : Finset V),
      (Fintype.card V : ℝ) - (U.card : ℝ) ≤
        ∑ i, (↑(A i).card : ℝ) * (↑(B i).card : ℝ) / ((Fintype.card V).choose (k i) : ℝ) ∧
      ∀ i s, s ∈ A i → s ⊆ U → s.map g.toEmbedding ∉ B i := by
  classical
  let hits (g : Equiv.Perm V) (i : J) : ℝ :=
    ((A i).filter (fun s => s.map g.toEmbedding ∈ B i)).card
  let cost (i : J) : ℝ :=
    (↑(A i).card : ℝ) * (↑(B i).card : ℝ) / ((Fintype.card V).choose (k i) : ℝ)
  have avg (i : J) :
      (∑ g : Equiv.Perm V, hits g i) = (Fintype.card (Equiv.Perm V) : ℝ) * cost i := by
    calc
      _ = ∑ g : Equiv.Perm V, ∑ s ∈ A i,
            if s.map g.toEmbedding ∈ B i then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro g _
          rw [← Finset.sum_filter] <;> simp [hits]
      _ = ∑ s ∈ A i, ∑ g : Equiv.Perm V,
            if s.map g.toEmbedding ∈ B i then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ _s ∈ A i, (Fintype.card (Equiv.Perm V) : ℝ) * (↑(B i).card : ℝ) /
            ((Fintype.card V).choose (k i) : ℝ) := by
          apply Finset.sum_congr rfl
          intro s hs
          have ha := hA i s hs
          rw [overlay_budget_mass s (B i) (fun t ht => (hB i t ht).trans ha.symm), ha]
      _ = _ := by simp [cost, nsmul_eq_mul] <;> ring
  obtain ⟨g, hg⟩ : ∃ g : Equiv.Perm V, (∑ i, hits g i) ≤ ∑ i, cost i := by
    by_contra! h
    have hlt : (∑ _g : Equiv.Perm V, ∑ i, cost i) <
        ∑ g : Equiv.Perm V, ∑ i, hits g i :=
      Finset.sum_lt_sum_of_nonempty ⟨Equiv.refl V, Finset.mem_univ _⟩ (fun g _ => h g)
    have he : (∑ g : Equiv.Perm V, ∑ i, hits g i) =
        (Fintype.card (Equiv.Perm V) : ℝ) * ∑ i, cost i := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => avg i
    rw [he] at hlt
    simpa [nsmul_eq_mul] using hlt
  let bad (i : J) := (A i).filter (fun s => s.map g.toEmbedding ∈ B i)
  let F := (Finset.univ : Finset J).biUnion bad
  have hn (s : Finset V) (hs : s ∈ F) : s.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    exact Finset.card_pos.mp ((hA i s (Finset.mem_filter.mp hi).1) ▸ hk i)
  let rep (s : {s // s ∈ F}) : V := (hn s.val s.property).choose
  let D := F.attach.image rep
  have hd : D.card ≤ ∑ i, (bad i).card := calc
    D.card ≤ F.attach.card := Finset.card_image_le
    _ = F.card := by simp
    _ ≤ _ := Finset.card_biUnion_le
  refine ⟨g, Finset.univ \ D, ?_, ?_⟩
  · have hsz : (Finset.univ \ D).card + D.card = Fintype.card V := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
      exact Nat.sub_add_cancel (Finset.card_le_univ _)
    have hsz' : ((Finset.univ \ D).card : ℝ) + (D.card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hsz
    calc
      _ = (D.card : ℝ) := by linarith only [hsz']
      _ ≤ ∑ i, hits g i := by
        change (D.card : ℝ) ≤ ∑ i, ((bad i).card : ℝ)
        exact_mod_cast hd
      _ ≤ _ := hg
  · intro i s ha hs hb
    have hsF : s ∈ F :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha, hb⟩⟩
    let t : {z // z ∈ F} := ⟨s, hsF⟩
    have hr : rep t ∈ s := (hn s hsF).choose_spec
    exact (Finset.mem_sdiff.mp (hs hr)).2
      (Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, rfl⟩)
```
