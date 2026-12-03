```lean
def tsRow {I : Type} {J : I → Type} (x : Sigma J → Bool) (i : I) : J i → Bool :=
  fun j => x ⟨i, j⟩

def tsComp {I : Type} {J : I → Type} (g : (I → Bool) → Bool)
    (f : ∀ i, (J i → Bool) → Bool) (x : Sigma J → Bool) : Bool :=
  g (fun i => f i (tsRow x i))

-- A hitting set for outer output changes bounds actual parent block sensitivity
-- by the sum of child packing capacities, even at an unnormalized base.
theorem ts_comp_cover {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (g : (I → Bool) → Bool) (f : ∀ i, (J i → Bool) → Bool)
    (x : Sigma J → Bool) (C : Finset I)
    (hC : ∀ z : I → Bool, g z ≠ tsComp g f x →
      ∃ i ∈ C, z i ≠ f i (tsRow x i)) :
    blockSensitivityAt (tsComp g f) x ≤
      ∑ i ∈ C, blockSensitivityAt (f i) (tsRow x i) := by
  classical
  let part (i : I) (B : Finset (Sigma J)) : Finset (J i) :=
    Finset.univ.filter fun j => (⟨i, j⟩ : Sigma J) ∈ B
  have hrow (B : Finset (Sigma J)) (i : I) :
      tsRow (flip x B) i = flip (tsRow x i) (part i B) := by
    funext j
    simp [tsRow, flip, part]
  apply Finset.sup_le
  intro S _
  split_ifs with hS
  · let K (i : I) := S.filter fun B =>
      f i (flip (tsRow x i) (part i B)) ≠ f i (tsRow x i)
    have hsub : S ⊆ C.biUnion K := by
      intro B hB
      obtain ⟨i, hi, hn⟩ := hC (fun i => f i (tsRow (flip x B) i)) (hS.2 B hB).2
      exact Finset.mem_biUnion.mpr ⟨i, hi,
        Finset.mem_filter.mpr ⟨hB, by simpa only [hrow] using hn⟩⟩
    have hbound (i : I) : (K i).card ≤ blockSensitivityAt (f i) (tsRow x i) := by
      have hsens {B : Finset (Sigma J)} (hb : B ∈ K i) :
          f i (flip (tsRow x i) (part i B)) ≠ f i (tsRow x i) :=
        (Finset.mem_filter.mp hb).2
      have hne {B : Finset (Sigma J)} (hb : B ∈ K i) : (part i B).Nonempty := by
        by_contra h
        have he := Finset.not_nonempty_iff_eq_empty.mp h
        apply hsens hb
        apply congrArg (f i)
        funext j
        simp [he, flip]
      have hd {A B : Finset (Sigma J)} (ha : A ∈ K i) (hb : B ∈ K i) (hn : A ≠ B) :
          Disjoint (part i A) (part i B) := by
        apply Finset.disjoint_left.mpr
        intro j hja hjb
        exact Finset.disjoint_left.mp
          (hS.1 A (Finset.mem_filter.mp ha).1 B (Finset.mem_filter.mp hb).1 hn)
          (Finset.mem_filter.mp hja).2 (Finset.mem_filter.mp hjb).2
      have hinj : Set.InjOn (part i) ↑(K i) := by
        intro A ha B hb he
        by_contra hn
        obtain ⟨j, hj⟩ := hne ha
        exact Finset.disjoint_left.mp (hd ha hb hn) hj (he ▸ hj)
      let T := (K i).image (part i)
      have hTd : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B := by
        intro A ha B hb hn
        obtain ⟨a, hka, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b, hkb, rfl⟩ := Finset.mem_image.mp hb
        exact hd hka hkb (fun e => hn (congrArg (part i) e))
      have hTs : ∀ B ∈ T, B.Nonempty ∧ f i (flip (tsRow x i) B) ≠ f i (tsRow x i) := by
        intro B hb
        obtain ⟨b, hkb, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨hne hkb, hsens hkb⟩
      calc
        (K i).card = T.card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ blockSensitivityAt (f i) (tsRow x i) := by
          unfold blockSensitivityAt
          apply Finset.le_sup_of_le (Finset.mem_univ T)
          simp only [if_pos (And.intro hTd hTs), le_refl]
    calc
      S.card ≤ (C.biUnion K).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ C, (K i).card := by apply Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun i _ => hbound i
  · exact Nat.zero_le _
```
