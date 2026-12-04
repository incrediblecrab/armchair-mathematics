```lean
theorem hc_image_of_agree_off {V : Type} [DecidableEq V] (A : Finset V)
    (p q : Equiv.Perm V) (h : ∀ i ∉ A, p i = q i) :
    A.image p = A.image q := by
  have sub : ∀ u v : Equiv.Perm V, (∀ i ∉ A, u i = v i) → A.image u ⊆ A.image v := by
    intro u v huv y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨v.symm (u i), ?_, v.apply_symm_apply _⟩
    by_contra hn
    have he := u.injective ((huv _ hn).trans (v.apply_symm_apply (u i)))
    exact hn (by rw [he]; exact hi)
  exact le_antisymm (sub p q h) (sub q p fun i hi => (h i hi).symm)

noncomputable def hcCutMatrix {V : Type} [Fintype V] [DecidableEq V]
    (K : Type) [Field K] (A : Finset V) :
    Matrix (A → V) ({i : V // i ∉ A} → V) K := by
  classical
  exact fun r c => if ∃ p : Equiv.Perm V, (∀ i j, p.SameCycle i j) ∧
    (∀ i : A, p i = r i) ∧ (∀ i : {i : V // i ∉ A}, p i = c i) then 1 else 0

theorem hcCutMinor {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    (K : Type) [Field K] (A : Finset V) (p : I → Equiv.Perm V)
    (hcycle : ∀ t i j, (p t).SameCycle i j)
    (hinj : Function.Injective (fun t => A.image (p t))) :
    (hcCutMatrix K A).submatrix (fun t (i : A) => p t i)
      (fun t (i : {i : V // i ∉ A}) => p t i) = (1 : Matrix I I K) := by
  classical
  ext s t
  simp only [Matrix.submatrix_apply, Matrix.one_apply, hcCutMatrix]
  by_cases h : s = t
  · subst t
    have yes : ∃ q : Equiv.Perm V, (∀ i j, q.SameCycle i j) ∧
        (∀ i : A, q i = p s i) ∧ (∀ i : {i : V // i ∉ A}, q i = p s i) :=
      ⟨p s, hcycle s, fun _ => rfl, fun _ => rfl⟩
    simp only [if_pos yes, if_pos rfl]
  · have no : ¬ ∃ q : Equiv.Perm V, (∀ i j, q.SameCycle i j) ∧
        (∀ i : A, q i = p s i) ∧ (∀ i : {i : V // i ∉ A}, q i = p t i) := by
      rintro ⟨q, _, hr, hc⟩
      apply h
      apply hinj
      calc
        A.image (p s) = A.image q := Finset.image_congr fun i hi => (hr ⟨i, hi⟩).symm
        _ = A.image (p t) := hc_image_of_agree_off A q (p t) fun i hi => hc ⟨i, hi⟩
    simp only [if_neg no, if_neg h]

theorem hcCutRankOfImages {V : Type} [Fintype V] [DecidableEq V]
    (K : Type) [Field K] (A : Finset V)
    (realize : ∀ S : Finset V, S.card = A.card → S ≠ A →
      ∃ p : Equiv.Perm V, (∀ i j, p.SameCycle i j) ∧ A.image p = S) :
    (Fintype.card V).choose A.card - 1 ≤ (hcCutMatrix K A).rank := by
  classical
  let T := ((Finset.univ : Finset V).powersetCard A.card).erase A
  have hw (s : T) : ∃ p : Equiv.Perm V, (∀ i j, p.SameCycle i j) ∧ A.image p = s.val := by
    have h := Finset.mem_erase.mp s.property
    exact realize s.val (Finset.mem_powersetCard.mp h.2).2 h.1
  choose p hp he using hw
  have hi : Function.Injective (fun s => A.image (p s)) := by
    intro s t h
    exact Subtype.ext ((he s).symm.trans (h.trans (he t)))
  have hminor := hcCutMinor K A p hp hi
  have hr := Matrix.rank_submatrix_le (hcCutMatrix K A)
    (fun s (i : A) => p s i) (fun s (i : {i : V // i ∉ A}) => p s i)
  rw [hminor, Matrix.rank_one, Fintype.card_coe] at hr
  have hA : A ∈ (Finset.univ : Finset V).powersetCard A.card := by
    simp [Finset.mem_powersetCard]
  simpa only [T, Finset.card_erase_of_mem hA, Finset.card_powersetCard, Finset.card_univ] using hr

theorem hcCutWidth {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (K : Type) [Field K] (A : Finset V)
    (L : Matrix (A → V) W K) (R : Matrix W ({i : V // i ∉ A} → V) K)
    (h : hcCutMatrix K A = L * R) : (hcCutMatrix K A).rank ≤ Fintype.card W := by
  classical
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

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
      apply hsep
      apply Equiv.Perm.sameCycle_apply_right.mp
      rw [← qi, ← hx, hxy]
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
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (p ^ n) x = y := by exact?
  exact hn ▸ reach n x

#find Equiv.Perm.SameCycle _ _ _ ↔ ∃ n : ℕ, _
#find Equiv.Perm.SameCycle _ _ _ → ∃ n : ℕ, _
#check Equiv.sumCompl
#check Equiv.sumCompl_symm_apply_of_pos
#check Equiv.sumCompl_symm_apply_of_neg
#check Fintype.card_subtype_compl
#check Finset.exists_max_image
#check Finset.card_lt_card
#check Finset.ssubset_iff_subset_ne
#find ∃ p : Equiv.Perm _, Finset.image p _ = _
```
