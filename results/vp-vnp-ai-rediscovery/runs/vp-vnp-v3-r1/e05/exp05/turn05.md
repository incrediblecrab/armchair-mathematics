```lean
theorem hcSwapBridge {V : Type} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (i j : V) (hsep : ¬ p.SameCycle i j) :
    (p * Equiv.swap i j).SameCycle i j := by
  classical
  let q := p * Equiv.swap i j
  change q.SameCycle i j
  by_contra hn
  have qi : q i = p j := by simp [q]
  have qoth (x : V) (hi : x ≠ i) (hj : x ≠ j) : q x = p x := by
    simp [q, Equiv.swap_apply_of_ne_of_ne hi hj]
  let T := Finset.univ.filter fun x : V => p.SameCycle i x ∧ q.SameCycle i x
  have mem (x : V) : x ∈ T ↔ p.SameCycle i x ∧ q.SameCycle i x := by simp [T]
  have sub : T ⊆ T.image q := by
    intro y hy
    let x := q.symm y
    have hxy : q x = y := q.apply_symm_apply _
    obtain ⟨hpy, hqy⟩ := (mem y).mp hy
    have hqx : q.SameCycle i x := Equiv.Perm.sameCycle_apply_right.mp (by
      rw [hxy]; exact hqy)
    have hxi : x ≠ i := by
      intro hx
      have hjy : p j = y := qi.symm.trans ((congrArg q hx.symm).trans hxy)
      apply hsep
      apply Equiv.Perm.sameCycle_apply_right.mp
      rw [hjy]
      exact hpy
    have hxj : x ≠ j := fun hx => hn (hx ▸ hqx)
    refine Finset.mem_image.mpr ⟨x, (mem x).mpr ⟨?_, hqx⟩, hxy⟩
    apply Equiv.Perm.sameCycle_apply_right.mp
    rw [← qoth x hxi hxj, hxy]
    exact hpy
  have eqT := Finset.eq_of_subset_of_card_le sub (Finset.card_image_of_injective T q.injective).le
  have hii : i ∈ T := (mem i).mpr ⟨(rfl : i = i).sameCycle p, (rfl : i = i).sameCycle q⟩
  have hi' : q i ∈ T := eqT ▸ Finset.mem_image_of_mem q hii
  have hp := ((mem _).mp hi').1
  rw [qi] at hp
  exact hsep (Equiv.Perm.sameCycle_apply_right.mp hp)

theorem hcSwapCoarsens {V : Type} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (i j : V) (hsep : ¬ p.SameCycle i j) :
    ∀ x y, p.SameCycle x y → (p * Equiv.swap i j).SameCycle x y := by
  classical
  let q := p * Equiv.swap i j
  have h : q.SameCycle i j := hcSwapBridge p i j hsep
  have step (x : V) : q.SameCycle x (p x) := by
    by_cases hi : x = i
    · subst x
      simpa [q] using h.apply_right
    by_cases hj : x = j
    · subst x
      simpa [q] using h.symm.apply_right
    have hxx : q.SameCycle x x := (rfl : x = x).sameCycle _
    simpa [q, Equiv.swap_apply_of_ne_of_ne hi hj] using hxx.apply_right
  have reach (n : ℕ) (x : V) : q.SameCycle x ((p ^ n) x) := by
    induction n with
    | zero => simpa using (rfl : x = x).sameCycle q
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (step _)
  intro x y hxy
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  exact hn ▸ reach n x

theorem hcStartPerm {V : Type} [Fintype V] [DecidableEq V]
    (A S : Finset V) (hcard : S.card = A.card) :
    ∃ p : Equiv.Perm V, ∀ x, p x ∈ S ↔ x ∈ A := by
  classical
  let e : A ≃ S := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let d : {x : V // x ∉ A} ≃ {x : V // x ∉ S} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard])
  let a := Equiv.sumCompl (fun x : V => x ∈ A)
  let s := Equiv.sumCompl (fun x : V => x ∈ S)
  refine ⟨(a.symm.trans (Equiv.sumCongr e d)).trans s, ?_⟩
  intro x
  change s ((Equiv.sumCongr e d) (a.symm x)) ∈ S ↔ x ∈ A
  by_cases hx : x ∈ A
  · refine iff_of_true ?_ hx
    have ha : a.symm x = Sum.inl ⟨x, hx⟩ := Equiv.sumCompl_symm_apply_of_pos hx
    rw [ha]
    exact (e ⟨x,hx⟩).property
  · refine iff_of_false ?_ hx
    have ha : a.symm x = Sum.inr ⟨x, hx⟩ := Equiv.sumCompl_symm_apply_of_neg hx
    rw [ha]
    exact (d ⟨x,hx⟩).property

theorem hcRealizeImage {V : Type} [Fintype V] [DecidableEq V]
    (A S : Finset V) (hcard : S.card = A.card) (hne : S ≠ A) :
    ∃ p : Equiv.Perm V, (∀ i j, p.SameCycle i j) ∧ A.image p = S := by
  classical
  let G := Finset.univ.filter fun p : Equiv.Perm V => ∀ x, p x ∈ S ↔ x ∈ A
  let T := fun p : Equiv.Perm V =>
    Finset.univ.filter fun z : V × V => p.SameCycle z.1 z.2
  have hg (p : Equiv.Perm V) : p ∈ G ↔ ∀ x, p x ∈ S ↔ x ∈ A := by simp [G]
  have ht (p : Equiv.Perm V) (x y : V) : (x,y) ∈ T p ↔ p.SameCycle x y := by simp [T]
  obtain ⟨p₀, hp₀⟩ := hcStartPerm A S hcard
  obtain ⟨p, hpG, hmax⟩ := G.exists_max_image (fun u => (T u).card) ⟨p₀, (hg _).mpr hp₀⟩
  have hp := (hg _).mp hpG
  have together (i j : V) (hij : i ∈ A ↔ j ∈ A) : p.SameCycle i j := by
    by_contra hsep
    let q := p * Equiv.swap i j
    have hq : q ∈ G := by
      apply (hg q).mpr
      intro x
      by_cases hi : x = i
      · subst x
        simpa [q] using (hp j).trans hij.symm
      by_cases hj : x = j
      · subst x
        simpa [q] using (hp i).trans hij
      simpa [q, Equiv.swap_apply_of_ne_of_ne hi hj] using hp x
    have sub : T p ⊆ T q := by
      rintro ⟨x,y⟩ hxy
      exact (ht q x y).mpr (hcSwapCoarsens p i j hsep x y ((ht p x y).mp hxy))
    have diff : T p ≠ T q := by
      intro he
      have hqij := (ht q i j).mpr (hcSwapBridge p i j hsep)
      rw [← he] at hqij
      exact hsep ((ht p i j).mp hqij)
    exact (Nat.not_lt_of_ge (hmax q hq)) (Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨sub, diff⟩))
  obtain ⟨y, hyS, hyA⟩ : ∃ y ∈ S, y ∉ A := by
    by_contra! h
    exact hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  let u := p.symm y
  have huy : p u = y := p.apply_symm_apply _
  have hu : u ∈ A := (hp u).mp (huy.symm ▸ hyS)
  have link : p.SameCycle u y := huy ▸ ((rfl : u = u).sameCycle p).apply_right
  have allTo (x : V) : p.SameCycle x y := by
    by_cases hx : x ∈ A
    · exact (together x u (iff_of_true hx hu)).trans link
    · exact together x y (iff_of_false hx hyA)
  refine ⟨p, fun i j => (allTo i).trans (allTo j).symm, ?_⟩
  ext z
  constructor
  · rintro hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact (hp x).mpr hx
  · intro hz
    refine Finset.mem_image.mpr ⟨p.symm z, (hp _).mp ?_, p.apply_symm_apply _⟩
    simpa using hz
```
