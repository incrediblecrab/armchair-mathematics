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
    simp [yes]
  · have no : ¬ ∃ q : Equiv.Perm V, (∀ i j, q.SameCycle i j) ∧
        (∀ i : A, q i = p s i) ∧ (∀ i : {i : V // i ∉ A}, q i = p t i) := by
      rintro ⟨q, _, hr, hc⟩
      apply h
      apply hinj
      calc
        A.image (p s) = A.image q := Finset.image_congr fun i hi => (hr ⟨i, hi⟩).symm
        _ = A.image (p t) := hc_image_of_agree_off A q (p t) fun i hi => hc ⟨i, hi⟩
    simp [no, h]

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
  exact (Matrix.rank_mul_le_left L R).trans (by exact?)

#find Equiv.Perm.SameCycle _ _ _ ↔ _
#find _ → Equiv.Perm.SameCycle _ _ _
#find Equiv.Perm.IsCycleOn (List.formPerm _) _
#find (List.formPerm _) _ = _
#find Equiv.Perm.IsCycleOn (finRotate _) _
#find Equiv.Perm.IsCycleOn _ _ → Equiv.Perm.IsCycleOn _ _
#check Equiv.Perm.sameCycle_swap_mul
#check Equiv.Perm.sameCycle_mul_swap
#check Equiv.Perm.IsCycleOn.mul_swap
#check Equiv.Perm.IsCycleOn.swap_mul
#check List.formPerm_apply_getElem
#check List.formPerm_apply_getElem_mod
#check List.isCycleOn_formPerm
#check Finset.card_image_of_injective
```
