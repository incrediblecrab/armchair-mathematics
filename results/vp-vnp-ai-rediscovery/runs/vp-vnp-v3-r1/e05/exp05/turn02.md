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
  funext s t
  simp only [Matrix.submatrix, hcCutMatrix, Matrix.one_apply]
  by_cases h : s = t
  · subst t
    rw [if_pos ⟨p s, hcycle s, fun _ => rfl, fun _ => rfl⟩, if_pos rfl]
  · have hn : ¬ ∃ q : Equiv.Perm V, (∀ i j, q.SameCycle i j) ∧
        (∀ i : A, q i = p s i) ∧ (∀ i : {i : V // i ∉ A}, q i = p t i) := by
      rintro ⟨q, _, hr, hc⟩
      apply h
      apply hinj
      calc
        A.image (p s) = A.image q := Finset.image_congr fun i hi => (hr ⟨i, hi⟩).symm
        _ = A.image (p t) := hc_image_of_agree_off A q (p t) fun i hi => hc ⟨i, hi⟩
    rw [if_neg hn, if_neg h]

#check Matrix.rank_submatrix_le
#check Matrix.rank_one
#check Matrix.rank_mul_le_left
#check Matrix.rank_mul_le_right
#check Matrix.rank_le_card_cols
#check Finset.card_powersetCard
#check Equiv.Perm.IsCycleOn
#find Equiv.Perm.IsCycleOn (_ * Equiv.swap _ _) _
#find Equiv.Perm.IsCycleOn (Equiv.swap _ _ * _) _
#find Equiv.Perm.SameCycle (_ * Equiv.swap _ _) _ _
#find Equiv.Perm.SameCycle (Equiv.swap _ _ * _) _ _
#find Equiv.Perm.IsCycleOn _ (_ ∪ _)
```
