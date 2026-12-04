import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

namespace TrianglePacking

noncomputable def upCross {I : Type} [Fintype I]
    (g : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ S ∧ g (insert i S) ≠ g S

noncomputable def downCross {I : Type} [Fintype I]
    (g : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∈ S ∧ g (S.erase i) ≠ g S

def capThree {I : Type} [Fintype I] (g : Finset I → Bool) (p q : ℕ) : Prop :=
  ∀ S, q * (upCross g S).card + p * (downCross g S).card ≤
    if g S = true then 3 * p else 3 * q

private theorem card_count {I : Type} (S : Finset I) (P : I → Prop) [DecidablePred P] :
    (S.filter P).card = ∑ i ∈ S, (if P i then 1 else 0 : ℕ) := by
  rw [← Finset.sum_filter]
  simp

/-- Count the mixed pairs between accepting and rejecting singletons.
Each such pair uses one upward crossing at exactly one of its endpoints.
Forced accepting pairs within the rejecting set use additional crossings. -/
theorem singleton_pair_incidence {I : Type} [Fintype I] (g : Finset I → Bool)
    (H T : Finset I) (hd : Disjoint H T) (W : I → Finset I)
    (hh : ∀ j ∈ H, g {j} = true) (ht : ∀ i ∈ T, g {i} = false)
    (hw : ∀ i ∈ T, ∀ j ∈ W i, j ∈ T ∧ j ≠ i ∧ g {i,j} = true)
    (k u : ℕ) (hk : ∀ i ∈ T, (upCross g {i}).card ≤ k)
    (hu : ∀ j ∈ H, (upCross g {j}).card ≤ u) :
    (∑ i ∈ T, (W i).card) + T.card * H.card ≤ T.card * k + H.card * u := by
  classical
  let Y (i : I) := H.filter fun j => g {i,j} = true
  let N (j : I) := T.filter fun i => g {i,j} = false
  have neHT {i j : I} (hi : i ∈ T) (hj : j ∈ H) : j ≠ i := by
    rintro rfl
    exact Finset.disjoint_left.mp hd hj hi
  have leftBound (i : I) (hi : i ∈ T) : (W i).card + (Y i).card ≤ k := by
    have dis : Disjoint (W i) (Y i) := Finset.disjoint_left.mpr fun j hj hy =>
      Finset.disjoint_left.mp hd (Finset.mem_filter.mp hy).1 (hw i hi j hj).1
    have sub : W i ∪ Y i ⊆ upCross g {i} := by
      intro j hj
      have h : j ≠ i ∧ g {i,j} = true := by
        rcases Finset.mem_union.mp hj with h | h
        · exact (hw i hi j h).2
        · exact ⟨neHT hi (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, by simpa only [Finset.mem_singleton] using h.1, ?_⟩
      change g {j,i} ≠ g {i}
      rw [Finset.pair_comm j i, h.2, ht i hi] <;> decide
    rw [← Finset.card_union_of_disjoint dis]
    exact (Finset.card_le_card sub).trans (hk i hi)
  have rightBound (j : I) (hj : j ∈ H) : (N j).card ≤ u := by
    apply le_trans _ (hu j hj)
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hiT, hz⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, by simpa only [Finset.mem_singleton] using (neHT hiT hj).symm, ?_⟩
    change g {i,j} ≠ g {j}
    rw [hz, hh j hj] <;> decide
  let a (i j : I) : ℕ := if g {i,j} = true then 1 else 0
  let b (i j : I) : ℕ := if g {i,j} = false then 1 else 0
  have ab (i j : I) : a i j + b i j = 1 := by cases he : g {i,j} <;> simp [a,b,he]
  have cy (i : I) : (Y i).card = ∑ j ∈ H, a i j := card_count _ _
  have cn (j : I) : (N j).card = ∑ i ∈ T, b i j := card_count _ _
  have partition : (∑ i ∈ T, (Y i).card) + (∑ j ∈ H, (N j).card) = T.card * H.card := by
    calc
      _ = (∑ i ∈ T, ∑ j ∈ H, a i j) + ∑ j ∈ H, ∑ i ∈ T, b i j := by simp only [cy, cn]
      _ = (∑ i ∈ T, ∑ j ∈ H, a i j) + ∑ i ∈ T, ∑ j ∈ H, b i j :=
        congrArg (fun z : ℕ => (∑ i ∈ T, ∑ j ∈ H, a i j) + z) Finset.sum_comm
      _ = ∑ i ∈ T, ∑ j ∈ H, (a i j + b i j) := by simp only [Finset.sum_add_distrib]
      _ = _ := by simp [ab]
  calc
    _ = (∑ i ∈ T, ((W i).card + (Y i).card)) + ∑ j ∈ H, (N j).card := by
      rw [← partition, Finset.sum_add_distrib, Nat.add_assoc]
    _ ≤ (∑ _i ∈ T, k) + ∑ _j ∈ H, u :=
      Nat.add_le_add (Finset.sum_le_sum leftBound) (Finset.sum_le_sum rightBound)
    _ = _ := by simp

abbrev FiveTriangleBit := Fin 2 ⊕ (Fin 5 × Fin 3)

def fiveTriangleEdge : FiveTriangleBit → FiveTriangleBit → Bool
  | .inr a, .inr b => decide (a.1 = b.1 ∧ a.2 ≠ b.2)
  | _, _ => false

private def flag (o : Option (Fin 5 × Fin 3)) : FiveTriangleBit → Bool
  | .inl _ => true
  | .inr b => decide (o = some b)

private def highs (o : Option (Fin 5 × Fin 3)) :=
  Finset.univ.filter fun j : FiveTriangleBit => flag o j = true

private def lows (o : Option (Fin 5 × Fin 3)) :=
  Finset.univ.filter fun i : FiveTriangleBit => flag o i = false

private def partners (o : Option (Fin 5 × Fin 3)) (i : FiveTriangleBit) :=
  (lows o).filter fun j => fiveTriangleEdge i j = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem incidence_excess : ∀ o : Option (Fin 5 × Fin 3),
    (lows o).card * 3 + (highs o).card * 6 <
      (∑ i ∈ lows o, (partners o i).card) + (lows o).card * (highs o).card := by
  decide

/-- Unrestricted exclusion of the (2,0,5) profile for all seven menus.
Only the values at weights zero, one and two enter the proof. -/
theorem no_two_singletons_five_triangles (g : Finset FiveTriangleBit → Bool)
    (g0 : g ∅ = false) (gs : ∀ j : Fin 2, g {Sum.inl j} = true)
    (ge : ∀ i j, fiveTriangleEdge i j = true → g {i,j} = true)
    (p q : ℕ) (hq : 0 < q) (hp : p ≤ 3*q) : ¬ capThree g p q := by
  classical
  intro hc
  have reject (S : Finset FiveTriangleBit) (hs : g S = false) :
      (upCross g S).card ≤ 3 := by
    have bd : q * (upCross g S).card + p * (downCross g S).card ≤ 3*q := by
      simpa [hs] using hc S
    by_contra! bad
    have hm := Nat.mul_le_mul_left q (show 4 ≤ (upCross g S).card by omega)
    omega
  have accept (j : FiveTriangleBit) (hs : g {j} = true) :
      (upCross g {j}).card ≤ 6 := by
    have bd : q * (upCross g {j}).card + p * (downCross g {j}).card ≤ 3*p := by
      simpa [hs] using hc {j}
    have hd : 1 ≤ (downCross g {j}).card :=
      Finset.card_pos.mpr ⟨j, by simp [downCross, g0, hs]⟩
    have hd' := Nat.mul_le_mul_left p hd
    by_contra! bad
    have hm := Nat.mul_le_mul_left q (show 7 ≤ (upCross g {j}).card by omega)
    omega
  have mem0 (i : FiveTriangleBit) (hi : g {i} = true) : i ∈ upCross g ∅ := by
    simp [upCross, g0, hi]
  have unique (a b : Fin 5 × Fin 3) (ha : g {Sum.inr a} = true)
      (hb : g {Sum.inr b} = true) : a = b := by
    by_contra hn
    have sub : ({Sum.inl 0, Sum.inl 1, Sum.inr a, Sum.inr b} : Finset FiveTriangleBit) ⊆
        upCross g ∅ := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact mem0 _ (gs 0)
      · exact mem0 _ (gs 1)
      · exact mem0 _ ha
      · exact mem0 _ hb
    have bd := Finset.card_le_card sub
    have four : ({Sum.inl 0, Sum.inl 1, Sum.inr a, Sum.inr b} : Finset FiveTriangleBit).card = 4 := by
      simp [hn]
    rw [four] at bd
    exact (by have := reject ∅ g0; omega)
  obtain ⟨o, ho⟩ : ∃ o : Option (Fin 5 × Fin 3), ∀ i, g {i} = flag o i := by
    by_cases ex : ∃ a : Fin 5 × Fin 3, g {Sum.inr a} = true
    · obtain ⟨a, ha⟩ := ex
      refine ⟨some a, ?_⟩
      intro i
      rcases i with j | b
      · exact gs j
      · by_cases h : a = b
        · subst b
          simpa [flag] using ha
        · have hz : g {Sum.inr b} = false := by
            cases he : g {Sum.inr b} with
            | false => rfl
            | true => exact False.elim (h (unique a b ha he))
          simpa [flag,h] using hz
    · refine ⟨none, ?_⟩
      intro i
      rcases i with j | b
      · exact gs j
      · cases he : g {Sum.inr b} with
        | false => simp [flag]
        | true => exact False.elim (ex ⟨b,he⟩)
  have H (j) (hj : j ∈ highs o) : g {j} = true := (ho j).trans (Finset.mem_filter.mp hj).2
  have T (i) (hi : i ∈ lows o) : g {i} = false := (ho i).trans (Finset.mem_filter.mp hi).2
  have hd : Disjoint (highs o) (lows o) := by
    apply Finset.disjoint_left.mpr
    intro i hh ht
    have bad := (H i hh).symm.trans (T i ht)
    cases bad
  have noLoop : ∀ i, fiveTriangleEdge i i = false := by decide
  have hw (i) (_hi : i ∈ lows o) (j) (hj : j ∈ partners o i) :
      j ∈ lows o ∧ j ≠ i ∧ g {i,j} = true := by
    obtain ⟨hj', he⟩ := Finset.mem_filter.mp hj
    refine ⟨hj', ?_, ge i j he⟩
    rintro rfl
    rw [noLoop] at he
    cases he
  exact (not_lt_of_ge (singleton_pair_incidence g (highs o) (lows o) hd
    (partners o) H T hw 3 6 (fun i hi => reject _ (T i hi))
    (fun j hj => accept _ (H j hj)))) (incidence_excess o)

end TrianglePacking



end Problem
