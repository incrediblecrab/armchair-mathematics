```lean
namespace CornerFill

private noncomputable def step {I : Type} (x : I → Bool) (i : I) : I → Bool :=
  flip x {i}

private theorem step_comm {I : Type} (x : I → Bool) (i j : I) :
    step (step x i) j = step (step x j) i := by
  classical
  by_cases e : i = j
  · subst j
    rfl
  funext a
  by_cases hi : a = i
  · subst a
    simp [step, flip, e, Ne.symm e]
  by_cases hj : a = j
  · subst a
    simp [step, flip, e, Ne.symm e]
  simp [step, flip, hi, hj]

private noncomputable def dirs {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (step x i) ≠ f x

@[simp] private theorem mem_dirs {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (i : I) :
    i ∈ dirs f x ↔ f (step x i) ≠ f x := by
  classical
  simp [dirs]

private theorem union_cap {α β : Type} [DecidableEq β]
    (A : Finset α) (D : α → Finset β) (k : ℕ)
    (h : ∀ i ∈ A, (D i).card ≤ k) :
    (A.biUnion D).card ≤ A.card * k := by
  calc
    _ ≤ ∑ i ∈ A, (D i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, k := Finset.sum_le_sum h
    _ = _ := by simp

private theorem sparse_side {I : Type} (A B : Finset I) (D : I → Finset I)
    (k : ℕ) (hd : ∀ i, (D i).card ≤ k)
    (hit : ∀ i ∈ A, ∀ j ∈ B, j ∈ D i ∨ i ∈ D j)
    (hn : (k + 1)^2 < A.card + B.card) :
    A.card ≤ k ∨ B.card ≤ k := by
  classical
  let R (i : I) : Finset (I × I) := (D i).image fun j => (i, j)
  let S (j : I) : Finset (I × I) := (D j).image fun i => (i, j)
  have sub : A.product B ⊆ A.biUnion R ∪ B.biUnion S := by
    rintro ⟨i, j⟩ hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    rcases hit i hi j hj with h | h
    · exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_image.mpr ⟨j, h, rfl⟩⟩
    · exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_biUnion.mpr
        ⟨j, hj, Finset.mem_image.mpr ⟨i, h, rfl⟩⟩
  have edges : A.card * B.card ≤ A.card * k + B.card * k := by
    calc
      _ = (A.product B).card := by simp
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ (A.biUnion R).card + (B.biUnion S).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add
        (union_cap A R k fun i _ => Finset.card_image_le.trans (hd i))
        (union_cap B S k fun j _ => Finset.card_image_le.trans (hd j))
  by_cases ha : A.card ≤ k
  · exact Or.inl ha
  right
  by_contra hb
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ A.card by omega)
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ B.card by omega)
  rw [hu, hv] at edges hn
  nlinarith [Nat.zero_le (u * v)]

/-- Above dimension `(k+1)^2`, a punctured table can be completed at the origin
if its restriction to each facet avoiding the origin has sensitivity at most `k`.
The facets need not bound the full stars of vertices near the missing corner. -/
theorem fill_origin_of_positive_facets {I : Type} [Fintype I] (k : ℕ)
    (hn : (k + 1)^2 < Fintype.card I) (f : (I → Bool) → Bool)
    (hface : ∀ (x : I → Bool) (i : I), x i = true →
      ((Finset.univ.filter fun j : I => f (flip x {j}) ≠ f x).erase i).card ≤ k) :
    ∃ g : (I → Bool) → Bool,
      (∀ x, x ≠ (fun _ => false) → g x = f x) ∧ sensitivity g ≤ k := by
  classical
  let o : I → Bool := fun _ => false
  let p (i : I) := step o i
  let A := Finset.univ.filter fun i : I => f (p i) ≠ false
  let B := Finset.univ.filter fun i : I => f (p i) ≠ true
  let E (i : I) := (dirs f (p i)).erase i
  have he (i : I) : (E i).card ≤ k :=
    hface (p i) i (by simp [p, o, step, flip])
  have cover : A ∪ B = Finset.univ := by
    ext i
    cases e : f (p i) <;> simp [A, B, e]
  have hsize : Fintype.card I ≤ A.card + B.card := by
    simpa only [cover, Finset.card_univ] using Finset.card_union_le A B
  have different {a b : Bool} (ha : a ≠ false) (hb : b ≠ true) : a ≠ b := by
    cases a <;> cases b <;> simp_all
  have hit : ∀ i ∈ A, ∀ j ∈ B, j ∈ E i ∨ i ∈ E j := by
    intro i hi j hj
    have hcol : f (p i) ≠ f (p j) :=
      different (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := fun eq => hcol (congrArg (fun t => f (p t)) eq)
    by_cases h : f (step (p i) j) = f (p i)
    · have eq : f (step (p j) i) = f (p i) :=
        (congrArg f (step_comm o j i)).trans h
      exact Or.inr <| Finset.mem_erase.mpr
        ⟨hij, (mem_dirs ..).mpr (fun e => hcol (eq.symm.trans e))⟩
    · exact Or.inl <| Finset.mem_erase.mpr ⟨Ne.symm hij, (mem_dirs ..).mpr h⟩
  obtain ⟨c, hc⟩ : ∃ c : Bool,
      (Finset.univ.filter fun i : I => f (p i) ≠ c).card ≤ k :=
    (sparse_side A B E k he hit (hn.trans_le hsize)).elim
      (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  let g : (I → Bool) → Bool := fun x => if x = o then c else f x
  have agree (x : I → Bool) (hx : x ≠ o) : g x = f x := by simp [g, hx]
  have gp (i : I) : p i ≠ o := by
    intro e
    simpa [p, o, step, flip] using congrFun e i
  have gc : g o = c := by simp [g]
  have origin : (dirs g o).card ≤ k := by
    have eq : dirs g o = Finset.univ.filter fun i : I => f (p i) ≠ c := by
      ext i
      simp only [mem_dirs, Finset.mem_filter, Finset.mem_univ, true_and]
      change (g (p i) ≠ g o) ↔ _
      rw [agree _ (gp i), gc]
    rwa [eq]
  have facet (x : I → Bool) (i : I) (hi : x i = true) :
      ((dirs g x).erase i).card ≤ k := by
    have hx : x ≠ o := by
      intro e
      simpa [e, o] using hi
    have eq : (dirs g x).erase i = (dirs f x).erase i := by
      ext j
      by_cases hji : j = i
      · subst j
        simp
      · have ht : step x j ≠ o := by
          intro e
          simpa [step, flip, Ne.symm hji, o, hi] using congrFun e i
        simp [hji, agree _ hx, agree _ ht]
    rw [eq]
    exact hface x i hi
  have nonzero (x : I → Bool) (hx : x ≠ o) : ∃ i, x i = true := by
    by_contra h
    apply hx
    funext i
    change x i = false
    cases e : x i with
    | false => rfl
    | true => exact (h ⟨i, e⟩).elim
  let up (x : I → Bool) := (dirs g x).filter fun j => x j = false
  have up_cap (x : I → Bool) : (up x).card ≤ k := by
    by_cases hx : x = o
    · subst x
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans origin
    obtain ⟨i, hi⟩ := nonzero x hx
    apply le_trans (Finset.card_le_card ?_) (facet x i hi)
    intro j hj
    obtain ⟨hd, hz⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨fun e => by subst j; simp [hi] at hz, hd⟩
  refine ⟨g, agree, ?_⟩
  unfold sensitivity
  apply Finset.sup_le
  intro x _
  change (dirs g x).card ≤ k
  by_contra! bad
  let D := dirs g x
  have hx : x ≠ o := by
    intro e
    rw [e] at bad
    exact (not_le_of_gt bad) origin
  -- In an overfull star, every coordinate set to true must cross:
  -- otherwise its positive facet already contains the entire star.
  have active (i : I) (hi : x i = true) : i ∈ D := by
    by_contra h
    have sub : D ⊆ D.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun e => h (e ▸ hj), hj⟩
    exact (not_le_of_gt bad) ((Finset.card_le_card sub).trans (facet x i hi))
  obtain ⟨i₀, hi₀⟩ := nonzero x hx
  have dc : D.card ≤ k + 1 := by
    have hh := facet x i₀ hi₀
    change (D.erase i₀).card ≤ k at hh
    rw [Finset.card_erase_of_mem (active i₀ hi₀)] at hh
    omega
  let W := D ∪ D.biUnion (fun i => up (step x i))
  have small : W.card ≤ (k + 1)^2 := by
    calc
      _ ≤ D.card + (D.biUnion (fun i => up (step x i))).card :=
        Finset.card_union_le _ _
      _ ≤ (k + 1) + (k + 1) * k := Nat.add_le_add dc
        ((union_cap D _ k (fun i _ => up_cap (step x i))).trans
          (Nat.mul_le_mul_right k dc))
      _ = _ := by ring
  obtain ⟨j, hj⟩ : ∃ j, j ∉ W := by
    by_contra! h
    have sub : (Finset.univ : Finset I) ⊆ W := fun i _ => h i
    have hh := Finset.card_le_card sub
    rw [Finset.card_univ] at hh
    omega
  have hjD : j ∉ D := fun h => hj (Finset.mem_union.mpr (Or.inl h))
  have hxj : x j = false := by
    cases e : x j with
    | false => rfl
    | true => exact (hjD (active j e)).elim
  have center : g (step x j) = g x := by
    by_contra h
    exact hjD ((mem_dirs ..).mpr h)
  -- Shifting in direction j preserves the star and puts it in a legal facet.
  have sub : D ⊆ (dirs g (step x j)).erase j := by
    intro i hi
    have hij : i ≠ j := fun e => hjD (e ▸ hi)
    have hz : step x i j = false := by simp [step, flip, Ne.symm hij, hxj]
    have leaf : g (step (step x i) j) = g (step x i) := by
      by_contra h
      apply hj
      exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_filter.mpr ⟨(mem_dirs ..).mpr h, hz⟩⟩
    apply Finset.mem_erase.mpr
    refine ⟨hij, (mem_dirs ..).mpr ?_⟩
    rw [step_comm x j i, leaf, center]
    exact (mem_dirs ..).mp hi
  exact (not_le_of_gt bad) ((Finset.card_le_card sub).trans
    (facet (step x j) j (by simp [step, flip, hxj])))

end CornerFill
```
