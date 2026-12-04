```lean
namespace MixedWitness

private def Legal {K : Type} (g : (K → Bool) → Bool) (x : K → Bool)
    (C : Finset (Finset K)) : Prop :=
  (∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B) ∧
  (∀ B ∈ C, B.Nonempty ∧ g (flip x B) ≠ g x)

private theorem allocate {J K : Type} [Fintype K]
    (g : (K → Bool) → Bool) (x : K → Bool) (A : Finset J) :
    A.card ≤ blockSensitivityAt g x ↔
      ∃ R : J → Finset K,
        (∀ j ∈ A, (R j).Nonempty ∧ g (flip x (R j)) ≠ g x) ∧
        (∀ j ∈ A, ∀ l ∈ A, j ≠ l → Disjoint (R j) (R l)) := by
  classical
  constructor
  · intro bound
    have ex : ∃ C : Finset (Finset K), A.card ≤ C.card ∧ Legal g x C := by
      by_contra hn
      have nz : A.card ≠ 0 := by
        intro hz
        exact hn ⟨∅, by simp [hz], by simp [Legal]⟩
      have ub : blockSensitivityAt g x ≤ A.card - 1 := by
        unfold blockSensitivityAt
        apply Finset.sup_le
        intro C _
        split_ifs with hc
        · have small : ¬ A.card ≤ C.card := fun h => hn ⟨C, h, hc⟩
          omega
        · exact Nat.zero_le _
      omega
    obtain ⟨C, hC, legal⟩ := ex
    obtain ⟨D, sub, size⟩ := Finset.exists_subset_card_eq hC
    let e : ↥A ≃ ↥D := Fintype.equivOfCardEq (by simpa using size.symm)
    let R (j : J) : Finset K := if hj : j ∈ A then (e ⟨j, hj⟩).val else ∅
    have get (j : J) (hj : j ∈ A) : R j = (e ⟨j, hj⟩).val := dif_pos hj
    refine ⟨R, ?_, ?_⟩
    · intro j hj
      rw [get j hj]
      exact legal.2 _ (sub (e ⟨j, hj⟩).property)
    · intro j hj l hl hne
      rw [get j hj, get l hl]
      apply legal.1 _ (sub (e ⟨j, hj⟩).property) _ (sub (e ⟨l, hl⟩).property)
      intro he
      exact hne (congrArg Subtype.val (e.injective (Subtype.ext he)))
  · rintro ⟨R, hit, sep⟩
    let r : ↥A → Finset K := fun j => R j.val
    have inj : Function.Injective r := by
      intro j l he
      apply Subtype.ext
      by_contra hn
      obtain ⟨k, hk⟩ := (hit j.val j.property).1
      have hk' : k ∈ r l := he ▸ (show k ∈ r j from hk)
      exact Finset.disjoint_left.mp (sep _ j.property _ l.property hn) hk hk'
    let C : Finset (Finset K) := Finset.univ.image r
    have good : Legal g x C := by
      constructor
      · intro B hB E hE hne
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hE
        exact sep _ j.property _ l.property (fun h => hne (congrArg R h))
      · intro B hB
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
        exact hit _ j.property
    have size : C.card = A.card := by
      simp [C, Finset.card_image_of_injective _ inj]
    rw [← size]
    unfold blockSensitivityAt
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ C))
    split_ifs with hc
    · exact le_rfl
    · exact False.elim (hc good)

def readRows {I K : Type} (g : I → (K → Bool) → Bool)
    (x : I × K → Bool) (i : I) : Bool :=
  g i (fun k => x (i, k))

noncomputable def users {I J : Type} [Fintype J]
    (W : J → Finset I) (i : I) : Finset J :=
  Finset.univ.filter fun j => i ∈ W j

private theorem mem_users {I J : Type} [Fintype J]
    (W : J → Finset I) (i : I) (j : J) :
    j ∈ users W i ↔ i ∈ W j := by
  classical
  simp [users]

private noncomputable def slice {I K : Type} [Fintype K]
    (C : Finset (I × K)) (i : I) : Finset K :=
  Finset.univ.filter fun k => (i, k) ∈ C

private theorem project_flip {I K : Type} [Fintype K]
    (x : I × K → Bool) (C : Finset (I × K)) (i : I) :
    (fun k => flip x C (i, k)) = flip (fun k => x (i, k)) (slice C i) := by
  classical
  funext k
  by_cases hk : (i, k) ∈ C <;> simp [flip, slice, hk]

private theorem eq_flip {I : Type} {u v : I → Bool} {B : Finset I}
    (h : ∀ i, i ∈ B ↔ u i ≠ v i) : u = flip v B := by
  classical
  have opp {a b : Bool} (hn : a ≠ b) : a = !b := by
    cases a <;> cases b <;> simp_all
  funext i
  by_cases hi : i ∈ B
  · simpa only [flip, if_pos hi] using opp ((h i).mp hi)
  · have he : u i = v i := by
      by_contra hn
      exact hi ((h i).mpr hn)
    simpa only [flip, if_neg hi] using he

private theorem nonempty_of_hit {K : Type} (g : (K → Bool) → Bool)
    (x : K → Bool) (B : Finset K) (h : g (flip x B) ≠ g x) : B.Nonempty := by
  classical
  by_contra hn
  apply h
  apply congrArg g
  funext k
  exact if_neg (fun hk => hn ⟨k, hk⟩)

/-- An indexed packing in a composite is equivalent to an outer packing
with repetitions, with each row's load bounded by its inner block sensitivity. -/
theorem composite_pack_iff {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : (I → Bool) → Bool) (g : I → (K → Bool) → Bool) (x : I × K → Bool) :
    Fintype.card J ≤ blockSensitivityAt (fun z => f (readRows g z)) x ↔
      ∃ W : J → Finset I,
        (∀ j, f (flip (readRows g x) (W j)) ≠ f (readRows g x)) ∧
        ∀ i, (users W i).card ≤ blockSensitivityAt (g i) (fun k => x (i, k)) := by
  classical
  let G : (I × K → Bool) → Bool := fun z => f (readRows g z)
  have alloc := allocate G x (Finset.univ : Finset J)
  rw [Finset.card_univ] at alloc
  constructor
  · intro bound
    obtain ⟨R, hit, sep⟩ := alloc.mp bound
    let W (j : J) := Finset.univ.filter fun i =>
      readRows g (flip x (R j)) i ≠ readRows g x i
    have memW (j : J) (i : I) :
        i ∈ W j ↔ readRows g (flip x (R j)) i ≠ readRows g x i := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨W, ?_, ?_⟩
    · intro j
      rw [← eq_flip (memW j)]
      exact (hit j (Finset.mem_univ _)).2
    · intro i
      apply (allocate (g i) (fun k => x (i, k)) (users W i)).mpr
      refine ⟨fun j => slice (R j) i, ?_, ?_⟩
      · intro j hj
        have h := (memW j i).mp ((mem_users W i j).mp hj)
        change g i (fun k => flip x (R j) (i, k)) ≠ g i (fun k => x (i, k)) at h
        rw [project_flip] at h
        exact ⟨nonempty_of_hit _ _ _ h, h⟩
      · intro j _ l _ hne
        apply Finset.disjoint_left.mpr
        intro k hk hk'
        exact Finset.disjoint_left.mp
          (sep j (Finset.mem_univ _) l (Finset.mem_univ _) hne)
          (show (i, k) ∈ R j by simpa [slice] using hk)
          (show (i, k) ∈ R l by simpa [slice] using hk')
  · rintro ⟨W, hit, cap⟩
    have choices (i : I) := (allocate (g i) (fun k => x (i, k)) (users W i)).mp (cap i)
    choose R hr hd using choices
    let L (j : J) : Finset (I × K) :=
      Finset.univ.filter fun p => p.1 ∈ W j ∧ p.2 ∈ R p.1 j
    have effect (j : J) : readRows g (flip x (L j)) = flip (readRows g x) (W j) := by
      apply eq_flip
      intro i
      change i ∈ W j ↔ g i (fun k => flip x (L j) (i, k)) ≠ g i (fun k => x (i, k))
      rw [project_flip]
      by_cases hi : i ∈ W j
      · have e : slice (L j) i = R i j := by
          ext k
          simp [slice, L, hi]
        rw [e]
        exact iff_of_true hi ((hr i j ((mem_users W i j).mpr hi)).2)
      · have e : slice (L j) i = ∅ := by
          ext k
          simp [slice, L, hi]
        have empty_flip : flip (fun k => x (i, k)) (∅ : Finset K) =
            (fun k => x (i, k)) := by
          funext k
          simp [flip]
        simp [e, empty_flip, hi]
    apply alloc.mpr
    refine ⟨L, ?_, ?_⟩
    · intro j _
      have h : G (flip x (L j)) ≠ G x := by
        change f (readRows g (flip x (L j))) ≠ f (readRows g x)
        rw [effect]
        exact hit j
      exact ⟨nonempty_of_hit _ _ _ h, h⟩
    · intro j _ l _ hne
      apply Finset.disjoint_left.mpr
      rintro ⟨i, k⟩ hj hl
      have a : i ∈ W j ∧ k ∈ R i j := by simpa [L] using hj
      have b : i ∈ W l ∧ k ∈ R i l := by simpa [L] using hl
      exact Finset.disjoint_left.mp
        (hd i j ((mem_users W i j).mpr a.1) l ((mem_users W i l).mpr b.1) hne) a.2 b.2

end MixedWitness
```
