```lean
private noncomputable def scStep {I : Type} (y : I → Bool) (i : I) : I → Bool :=
  flip y {i}

private theorem sc_inv {I : Type} (y : I → Bool) (i : I) :
    scStep (scStep y i) i = y := by
  classical
  funext j
  by_cases h : j = i <;> simp [scStep, flip, h]

private theorem sc_comm {I : Type} (y : I → Bool) (i j : I) :
    scStep (scStep y i) j = scStep (scStep y j) i := by
  classical
  funext a
  simp only [scStep, flip, Finset.mem_singleton]
  split_ifs <;> rfl

private theorem sc_bool {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private theorem sc_neighbor {I : Type} [Fintype I] {g : (I → Bool) → Prop}
    (hex : ∃ z, g z)
    (hone : ∀ z, g z → ∀ i j, ¬ g (scStep z i) → ¬ g (scStep z j) → i = j)
    (y : I → Bool) (hy : ¬ g y) : ∃ i, g (scStep y i) := by
  classical
  let D (z : I → Bool) := Finset.univ.filter fun i => z i ≠ y i
  obtain ⟨w, hw⟩ := hex
  have ex : ∃ n : ℕ, ∃ z, g z ∧ (D z).card = n := ⟨_, w, hw, rfl⟩
  obtain ⟨z, hz, hmin⟩ := Nat.find_spec ex
  have cut {i : I} (hi : i ∈ D z) : ¬ g (scStep z i) := by
    intro hg
    have hzi : z i ≠ y i := (Finset.mem_filter.mp hi).2
    have hd : D (scStep z i) = (D z).erase i := by
      ext j
      by_cases e : j = i
      · subst j
        simp [D, scStep, flip, sc_bool hzi]
      · simp [D, scStep, flip, e]
    have hle : Nat.find ex ≤ (D (scStep z i)).card :=
      Nat.find_min' ex ⟨_, hg, rfl⟩
    rw [hd, Finset.card_erase_of_mem hi] at hle
    have hp : 0 < (D z).card := Finset.card_pos.mpr ⟨_, hi⟩
    omega
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ y i := by
    by_contra! h
    exact hy ((funext h : z = y) ▸ hz)
  have him : i ∈ D z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have he : scStep z i = y := by
    funext j
    by_cases e : j = i
    · subst j
      simp [scStep, flip, sc_bool hi]
    · have eq : z j = y j := by
        by_contra hj
        have hjm : j ∈ D z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        exact e (hone z hz j i (cut hjm) (cut him))
      simpa [scStep, flip, e] using eq
  refine ⟨i, ?_⟩
  rwa [← he, sc_inv]

private theorem sc_charge {I : Type} [Fintype I] {g : (I → Bool) → Prop}
    (hex : ∃ z, g z)
    (hone : ∀ z, g z → ∀ i j, ¬ g (scStep z i) → ¬ g (scStep z j) → i = j) :
    (Finset.univ.filter fun y => ¬ g y).card ≤
      (Finset.univ.filter fun y => g y ∧ ∃ i, ¬ g (scStep y i)).card := by
  classical
  let N := Finset.univ.filter fun y => ¬ g y
  let S := Finset.univ.filter fun y => g y ∧ ∃ i, ¬ g (scStep y i)
  have miss (y : ↥N) : ¬ g y.val := (Finset.mem_filter.mp y.property).2
  have edge (y : ↥N) := sc_neighbor hex hone y.val (miss y)
  let idx (y : ↥N) : I := (edge y).choose
  have hit (y : ↥N) : g (scStep y.val (idx y)) := (edge y).choose_spec
  let F (y : ↥N) : ↥S :=
    ⟨scStep y.val (idx y), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hit y, idx y, by simpa only [sc_inv] using miss y⟩⟩
  have inj : Function.Injective F := by
    intro y z e
    have he : scStep y.val (idx y) = scStep z.val (idx z) := congrArg Subtype.val e
    have hy : ¬ g (scStep (scStep y.val (idx y)) (idx y)) := by
      simpa only [sc_inv] using miss y
    have hz : ¬ g (scStep (scStep y.val (idx y)) (idx z)) := by
      rw [he, sc_inv]
      exact miss z
    have hij := hone _ (hit y) _ _ hy hz
    apply Subtype.ext
    calc
      y.val = scStep (scStep y.val (idx y)) (idx y) := (sc_inv _ _).symm
      _ = scStep (scStep z.val (idx z)) (idx z) := by rw [he, hij]
      _ = z.val := sc_inv _ _
  change N.card ≤ S.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F inj

private theorem sc_no_three {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (z : I → Bool) (hz : sensitivityAt f z ≤ 2)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : f (scStep z i) ≠ f z) (hj : f (scStep z j) ≠ f z)
    (hk : f (scStep z k) ≠ f z) : False := by
  classical
  have sub : ({i, j, k} : Finset I) ⊆
      Finset.univ.filter (fun a => f (scStep z a) ≠ f z) := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with e | e | e <;> subst a <;> assumption
  have h : ({i, j, k} : Finset I).card ≤ 2 := (Finset.card_le_card sub).trans hz
  simp [hij, hik, hjk] at h

set_option maxHeartbeats 3000000 in
theorem certificate_of_opposite_sensitivity_le_two {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (k : ℕ)
    (hsame : ∀ y, f y = f x → sensitivityAt f y ≤ k)
    (hopp : ∀ y, f y ≠ f x → sensitivityAt f y ≤ 2) :
    ∃ C : Finset I, C.card ≤ 2 * k - 1 ∧
      ∀ y : I → Bool, (∀ i ∈ C, y i = x i) → f y = f x := by
  classical
  let cert (C : Finset I) := ∀ y : I → Bool, (∀ i ∈ C, y i = x i) → f y = f x
  have ex : ∃ n : ℕ, ∃ C : Finset I, C.card = n ∧ cert C :=
    ⟨_, Finset.univ, rfl, fun y hy => congrArg f (funext fun i => hy i (Finset.mem_univ i))⟩
  obtain ⟨C, hmin, hc⟩ := Nat.find_spec ex
  refine ⟨C, ?_, hc⟩
  by_contra! bad
  let J := {i : I // i ∉ C}
  let base (y : J → Bool) (i : I) := if h : i ∈ C then x i else y ⟨i, h⟩
  let row (i : I) (y : J → Bool) := scStep (base y) i
  let A (i : I) (y : J → Bool) := f (row i y) ≠ f x
  let S (i : I) (y : J → Bool) := A i y ∧ ∃ t : J, ¬ A i (scStep y t)
  have hbase (y : J → Bool) : f (base y) = f x :=
    hc _ (fun i hi => by simp [base, hi])
  have fixed_ne {i : I} (hi : i ∈ C) (t : J) : i ≠ t.val :=
    fun e => t.property (e ▸ hi)
  have bflip (y : J → Bool) (t : J) : base (scStep y t) = scStep (base y) t.val := by
    funext j
    by_cases hj : j ∈ C
    · simp [base, scStep, flip, hj, fixed_ne hj t]
    · by_cases e : j = t.val
      · subst j
        simp [base, scStep, flip, t.property]
      · have ne : (⟨j, hj⟩ : J) ≠ t := fun h => e (congrArg (fun a : J => a.val) h)
        simp [base, scStep, flip, hj, e, ne]
  have rflip (i : I) (y : J → Bool) (t : J) :
      row i (scStep y t) = scStep (row i y) t.val := by
    change scStep (base (scStep y t)) i = scStep (scStep (base y) i) t.val
    rw [bflip]
    exact sc_comm _ _ _
  have existsA (i : I) (hi : i ∈ C) : ∃ y, A i y := by
    have hn : ¬ cert (C.erase i) := by
      intro he
      have hm : Nat.find ex ≤ (C.erase i).card := Nat.find_min' ex ⟨_, rfl, he⟩
      rw [Finset.card_erase_of_mem hi] at hm
      have hp : 0 < C.card := Finset.card_pos.mpr ⟨_, hi⟩
      omega
    change ¬ (∀ z : I → Bool, (∀ j ∈ C.erase i, z j = x j) → f z = f x) at hn
    push_neg at hn
    obtain ⟨z, hz, hf⟩ := hn
    have zi : z i ≠ x i := by
      intro eq
      apply hf
      apply hc
      intro j hj
      by_cases e : j = i
      · simpa only [e] using eq
      · exact hz j (Finset.mem_erase.mpr ⟨e, hj⟩)
    let y : J → Bool := fun a => z a.val
    have he : row i y = z := by
      funext j
      by_cases e : j = i
      · subst j
        simp [row, base, scStep, flip, hi, sc_bool (Ne.symm zi)]
      · by_cases hj : j ∈ C
        · have eq := hz j (Finset.mem_erase.mpr ⟨e, hj⟩)
          simpa [row, base, scStep, flip, e, hj] using eq.symm
        · simp [row, base, scStep, flip, e, hj, y]
    refine ⟨y, ?_⟩
    change f (row i y) ≠ f x
    rwa [he]
  have back (i : I) (y : J → Bool) (hy : A i y) :
      f (scStep (row i y) i) ≠ f (row i y) := by
    change f (scStep (scStep (base y) i) i) ≠ _
    rw [sc_inv, hbase]
    exact Ne.symm hy
  have side (i : I) (y : J → Bool) (hy : A i y) (t : J)
      (hn : ¬ A i (scStep y t)) : f (scStep (row i y) t.val) ≠ f (row i y) := by
    have he : f (row i (scStep y t)) = f x := not_not.mp hn
    rw [← rflip, he]
    exact Ne.symm hy
  have single (i : I) (hi : i ∈ C) : ∀ y, A i y → ∀ t u : J,
      ¬ A i (scStep y t) → ¬ A i (scStep y u) → t = u := by
    intro y hy t u ht hu
    by_contra htu
    exact sc_no_three f _ (hopp _ hy) (fixed_ne hi t) (fixed_ne hi u)
      (fun e => htu (Subtype.ext e)) (back i y hy) (side i y hy t ht) (side i y hu t ht)
```

