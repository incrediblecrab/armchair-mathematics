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

theorem wRound_packing {I J : Type} [Fintype J]
    (f : (I → Bool) → Bool) (B : J → I → Bool) (w : J → ℝ) {T : ℝ}
    (hB : ∀ j, f (B j) = true) (hw : ∀ j, 0 ≤ w j)
    (hcap : ∀ i, (∑ j ∈ Finset.univ.filter (fun j => B j i = true), w j) ≤ 1)
    (hgap : T < ∑ j, w j) :
    ∃ (m d : ℕ) (A : Fin m → I → Bool), 0 < d ∧
      (∀ p, f (A p) = true) ∧
      (∀ i, (Finset.univ.filter fun p => A p i = true).card ≤ d) ∧
      (d : ℝ) * T < m := by
  classical
  have hδ : 0 < (∑ j, w j) - T := sub_pos.mpr hgap
  obtain ⟨d, hd⟩ := exists_nat_gt (max 0 ((Fintype.card J : ℝ) / ((∑ j, w j) - T)))
  have hd' : (0 : ℝ) < d := lt_of_le_of_lt (le_max_left _ _) hd
  have herr : (Fintype.card J : ℝ) < (d : ℝ) * ((∑ j, w j) - T) :=
    (div_lt_iff₀ hδ).1 (lt_of_le_of_lt (le_max_right _ _) hd)
  let c (j : J) : ℕ := ⌊(d : ℝ) * w j⌋₊
  have hlo (j : J) : (c j : ℝ) ≤ (d : ℝ) * w j :=
    Nat.floor_le (mul_nonneg hd'.le (hw j))
  have hhi (j : J) : (d : ℝ) * w j ≤ (c j : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have htotal : (d : ℝ) * (∑ j, w j) ≤ (∑ j, (c j : ℝ)) + Fintype.card J := by
    simpa [Finset.mul_sum, Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hhi j)
  let S (i : I) := Finset.univ.filter fun j => B j i = true
  have hcnt (i : I) : ∑ j ∈ S i, c j ≤ d := by
    have H : (∑ j ∈ S i, (c j : ℝ)) ≤ d := calc
      _ ≤ ∑ j ∈ S i, (d : ℝ) * w j := Finset.sum_le_sum (fun j _ => hlo j)
      _ = (d : ℝ) * (∑ j ∈ S i, w j) := (Finset.mul_sum ..).symm
      _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left (hcap i) hd'.le
      _ = _ := mul_one _
    exact_mod_cast H
  let m := Fintype.card (Σ j : J, Fin (c j))
  let e : Fin m ≃ (Σ j : J, Fin (c j)) := (Fintype.equivFin _).symm
  let A (p : Fin m) := B (e p).1
  refine ⟨m, d, A, by exact_mod_cast hd', fun p => hB _, ?_, ?_⟩
  · intro i
    let D := Finset.univ.filter (fun p : Fin m => A p i = true)
    let lift (p : ↥D) : Σ j : ↥(S i), Fin (c j.val) :=
      ⟨⟨(e p.val).1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.property).2⟩⟩, (e p.val).2⟩
    let forget (z : Σ j : ↥(S i), Fin (c j.val)) : Σ j : J, Fin (c j) :=
      ⟨z.1.val, z.2⟩
    have hinj : Function.Injective lift := by
      intro p q he
      exact Subtype.ext (e.injective (congrArg forget he))
    have hcard := Fintype.card_le_of_injective lift hinj
    apply le_trans _ (hcnt i)
    simpa only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin,
      Finset.sum_coe_sort] using hcard
  · have hm : m = ∑ j, c j := by simp [m, Fintype.card_sigma]
    rw [hm, Nat.cast_sum]
    nlinarith only [htotal, herr]



end Problem
