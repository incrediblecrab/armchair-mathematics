```lean
private theorem tw_group_factors {ι κ R : Type*} [Fintype κ] [DecidableEq κ]
    [CommMonoid R] (s : Finset ι) (cl : ι → κ) (v : κ → R) :
    (∏ i ∈ s, v (cl i)) =
      ∏ j : κ, (v j) ^ (s.filter (fun i => cl i = j)).card := by
  classical
  calc
    _ = ∏ i ∈ s, ∏ j : κ, (if cl i = j then v j else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      simp
    _ = ∏ j : κ, ∏ i ∈ s, (if cl i = j then v j else 1) := Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      rw [← Finset.prod_filter]
      simp

private theorem tw_sum_coeff {α : Type*} (s : Finset α) (p : α → Polynomial ℝ) (d : ℕ) :
    (∑ i ∈ s, p i).coeff d = ∑ i ∈ s, (p i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => simp only [Finset.sum_insert hi, Polynomial.coeff_add, ih]

theorem signature_walsh_row {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (cl : ι → κ) (w : κ → ℕ)
    (x : Cube ι) (d : ℕ) :
    (∏ q : κ × Bool,
      (1 + Polynomial.monomial (w q.1) (sign q.2)) ^
        (Finset.univ.filter (fun i => (cl i, x i) = q)).card).coeff d =
      ∑ t ∈ Finset.univ.filter (fun t : Finset ι => (∑ i ∈ t, w (cl i)) = d),
        character t x := by
  classical
  let v (q : κ × Bool) : Polynomial ℝ := 1 + Polynomial.monomial (w q.1) (sign q.2)
  have hgroup := tw_group_factors (Finset.univ : Finset ι) (fun i => (cl i,x i)) v
  have hprod (t : Finset ι) :
      (∏ i ∈ t, Polynomial.monomial (w (cl i)) (sign (x i))) =
        Polynomial.monomial (∑ i ∈ t, w (cl i)) (character t x) := by
    induction t using Finset.induction_on with
    | empty => simp [character]
    | @insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ch_ins hj, ih,
        Polynomial.monomial_mul_monomial]
  have he : (∏ i : ι, v (cl i, x i)) =
      ∑ t : Finset ι, Polynomial.monomial (∑ i ∈ t, w (cl i)) (character t x) := by
    dsimp only [v]
    rw [Finset.prod_one_add]
    simp only [Finset.powerset_univ, hprod]
  change (∏ q : κ × Bool, (v q) ^ _).coeff d = _
  rw [← hgroup, he, tw_sum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : (∑ i ∈ t, w (cl i)) = d
  · subst d
    simp [Polynomial.coeff_monomial, Finsupp.single_apply]
  · simp [Polynomial.coeff_monomial, Finsupp.single_apply, h, Ne.symm h]

def signatureTrues {ι κ : Type*} [Fintype ι] [DecidableEq κ] (cl : ι → κ)
    (x : Cube ι) (j : κ) : Finset {i : ι // cl i = j} :=
  Finset.univ.filter (fun a => x a.val = true)

private def twSetsEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (cl : ι → κ) : Cube ι ≃ ((j : κ) → Finset {i : ι // cl i = j}) where
  toFun := signatureTrues cl
  invFun v i := decide ((⟨i,rfl⟩ : {a : ι // cl a = cl i}) ∈ v (cl i))
  left_inv x := by
    funext i
    cases e : x i <;> simp [signatureTrues,e]
  right_inv v := by
    funext j
    ext a
    obtain ⟨i,hi⟩ := a
    subst j
    simp [signatureTrues]

theorem signature_layer_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (cl : ι → κ) (h : κ → ℕ) :
    (Finset.univ.filter (fun x : Cube ι => ∀ j, (signatureTrues cl x j).card = h j)).card =
      ∏ j, (Fintype.card {i : ι // cl i = j}).choose (h j) := by
  classical
  let e := twSetsEquiv cl
  let T (j : κ) := (Finset.univ : Finset {i : ι // cl i = j}).powersetCard (h j)
  let U := Finset.univ.filter (fun x : Cube ι => ∀ j, (e x j).card = h j)
  let E : (↥U) ≃ ((j : κ) → ↥(T j)) :=
    { toFun := fun x j => ⟨e x.val j, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp x.property).2 j⟩⟩
      invFun := fun s => ⟨e.symm (fun j => (s j).val), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun j => by
          rw [e.apply_symm_apply]
          exact (Finset.mem_powersetCard.mp (s j).property).2⟩⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun s => by
        funext j
        apply Subtype.ext
        exact congrFun (e.apply_symm_apply (fun j => (s j).val)) j }
  change U.card = _
  simpa only [Fintype.card_coe, Fintype.card_pi, T, Finset.card_powersetCard,
    Finset.card_univ] using Fintype.card_congr E
```
