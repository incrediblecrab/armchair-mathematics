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

namespace MenuThree

variable {I : Type} [DecidableEq I] [Fintype I]

def ups (f : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ S ∧ f (insert i S) ≠ f S

def dns (f : Finset I → Bool) (S : Finset I) : Finset I :=
  S.filter fun i => f (S.erase i) ≠ f S

def Cap (f : Finset I → Bool) : Prop :=
  ∀ S, (ups f S).card + 3 * (dns f S).card ≤ if f S then 9 else 3

theorem sealed_step {f : Finset I → Bool} (H : Cap f) (S : Finset I) (i j : I)
    (ht : f S = true) (hf : f (insert i S) = false) :
    f (insert j (insert i S)) = false := by
  by_cases hj : j ∈ insert i S
  · simpa [Finset.insert_eq_of_mem hj] using hf
  have hi : i ∉ S := by
    intro hi
    simp [Finset.insert_eq_of_mem hi, ht] at hf
  have hd : i ∈ dns f (insert i S) := by
    simp [dns, Finset.erase_insert hi, ht, hf]
  have hp := Finset.card_pos.mpr ⟨i, hd⟩
  have hcap : (ups f (insert i S)).card + 3 * (dns f (insert i S)).card ≤ 3 := by
    simpa [hf] using H (insert i S)
  cases hv : f (insert j (insert i S)) with
  | false => rfl
  | true =>
    have hu : j ∈ ups f (insert i S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, by simp [hv, hf]⟩
    have hpos := Finset.card_pos.mpr ⟨j, hu⟩
    omega

theorem join {f : Finset I → Bool} (H : Cap f) (S : Finset I) (i j : I)
    (hne : i ≠ j) (hi : f (insert i S) = true) (hj : f (insert j S) = true) :
    f (insert i (insert j S)) = true := by
  by_cases his : i ∈ S
  · simpa [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem his : i ∈ insert j S)] using hj
  by_cases hjs : j ∈ S
  · simpa [Finset.insert_eq_of_mem hjs] using hi
  let X := insert i (insert j S)
  change f X = true
  cases hx : f X with
  | true => rfl
  | false =>
    have hei : X.erase i = insert j S :=
      Finset.erase_insert (by simp [hne, his])
    have hej : X.erase j = insert i S := by
      dsimp [X]
      rw [Finset.insert_comm i j]
      exact Finset.erase_insert (by simp [Ne.symm hne, hjs])
    have hdi : i ∈ dns f X := Finset.mem_filter.mpr
      ⟨by simp [X], by simp [hei, hj, hx]⟩
    have hdj : j ∈ dns f X := Finset.mem_filter.mpr
      ⟨by simp [X], by simp [hej, hi, hx]⟩
    have hsub : ({i,j} : Finset I) ⊆ dns f X := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hdi
      · exact hdj
    have htwo : 2 ≤ (dns f X).card := by
      simpa [hne] using Finset.card_le_card hsub
    have hcap : (ups f X).card + 3 * (dns f X).card ≤ 3 := by simpa [hx] using H X
    omega

theorem good_face {f : Finset I → Bool} (H : Cap f) (B D : Finset I)
    (hB : f B = true) (hg : ∀ k ∈ D, f (insert k B) = true) :
    f (B ∪ D) = true := by
  induction D using Finset.induction_on generalizing B with
  | empty => simpa using hB
  | @insert k D hk ih =>
    have hBk := hg k (Finset.mem_insert_self _ _)
    have he : B ∪ insert k D = insert k B ∪ D := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [he]
    apply ih (insert k B) hBk
    intro j hj
    exact join H B j k (fun eq => hk (eq ▸ hj)) (hg j (Finset.mem_insert_of_mem hj)) hBk

theorem triple_certificate {f : Finset I → Bool} (H : Cap f) {T : Finset I}
    (ht : T.card = 3) (ha : f T = true) (hm : ∀ k ∈ T, f (T.erase k) = false)
    (S : Finset I) (hs : T ⊆ S) : f S = true := by
  have hd : T ⊆ dns f T := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨hk, by simp [hm k hk, ha]⟩
  have hd3 := Finset.card_le_card hd
  have hcap : (ups f T).card + 3 * (dns f T).card ≤ 9 := by simpa [ha] using H T
  have hg (k : I) : f (insert k T) = true := by
    by_cases hk : k ∈ T
    · simpa [Finset.insert_eq_of_mem hk] using ha
    cases hv : f (insert k T) with
    | true => rfl
    | false =>
      have hu : k ∈ ups f T := by simp [ups, hk, hv, ha]
      have hp := Finset.card_pos.mpr ⟨k, hu⟩
      omega
  simpa [Finset.union_eq_right.mpr hs] using good_face H T S ha (fun k _ => hg k)

theorem bad_contains_triple_bit {f : Finset I → Bool} (H : Cap f)
    (B : Finset I) (i k a b : I) (hB : f B = true) (hi : f (insert i B) = false)
    (hc : ∀ S : Finset I, k ∈ S → a ∈ S → b ∈ S → f S = true) :
    f (insert k B) = false := by
  cases hk : f (insert k B) with
  | false => rfl
  | true =>
    let X := insert k B
    have hx : f X = true := hk
    have hix : f (insert i X) = false := by
      simpa only [X, Finset.insert_comm] using sealed_step H B i k hB hi
    have hab : f (insert a (insert b X)) = true :=
      hc _ (by simp [X]) (by simp) (by simp)
    have hb : f (insert b X) = true := by
      cases hv : f (insert b X) with
      | true => rfl
      | false =>
        have hn := sealed_step H X b a hx hv
        simp [hab] at hn
    have hib : f (insert i (insert b X)) = false := by
      simpa only [Finset.insert_comm] using sealed_step H X i b hx hix
    have hn := sealed_step H (insert b X) i a hb hib
    have hy : f (insert a (insert i (insert b X))) = true :=
      hc _ (by simp [X]) (by simp) (by simp)
    simp [hy] at hn

theorem off_triple_face {f : Finset I → Bool} (H : Cap f)
    {k a b : I} (ht : ({k,a,b} : Finset I).card = 3)
    (hc : ∀ S : Finset I, k ∈ S → a ∈ S → b ∈ S → f S = true)
    (B S : Finset I) (hB : f B = true) (hd : 2 ≤ (dns f B).card)
    (hs : B ⊆ S) (hoff : Disjoint S {k,a,b}) : f S = true := by
  have hg (i : I) (hi : i ∈ S) : f (insert i B) = true := by
    cases hv : f (insert i B) with
    | true => rfl
    | false =>
      have memup (j : I) (hj : f (insert j B) = false) : j ∈ ups f B := by
        have hn : j ∉ B := fun h => by simp [Finset.insert_eq_of_mem h, hB] at hj
        simp [ups, hn, hj, hB]
      have hk := memup k (bad_contains_triple_bit H B i k a b hB hv hc)
      have ha := memup a (bad_contains_triple_bit H B i a k b hB hv
        (fun X h₁ h₂ h₃ => hc X h₂ h₁ h₃))
      have hb := memup b (bad_contains_triple_bit H B i b a k hB hv
        (fun X h₁ h₂ h₃ => hc X h₃ h₂ h₁))
      have hsub : insert i ({k,a,b} : Finset I) ⊆ ups f B := by
        simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
          And.intro (memup i hv) (And.intro hk (And.intro ha hb))
      have hnot := Finset.disjoint_left.mp hoff hi
      have hfour := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, ht] at hfour
      have hcap : (ups f B).card + 3 * (dns f B).card ≤ 9 := by simpa [hB] using H B
      omega
  simpa [Finset.union_eq_right.mpr hs] using good_face H B S hB hg

theorem triple_transversal {f : Finset I → Bool} (H : Cap f) (hz : f ∅ = false)
    {k a b : I} (ht : ({k,a,b} : Finset I).card = 3) (ha : f {k,a,b} = true)
    (hm : ∀ j ∈ ({k,a,b} : Finset I), f (({k,a,b} : Finset I).erase j) = false) :
    ∃ C : Finset I, C.card ≤ 9 ∧ ∀ B : Finset I, f B = true →
      (∀ j ∈ B, f (B.erase j) = false) → ¬ Disjoint B C := by
  let T : Finset I := {k,a,b}
  let Z := Finset.univ.filter fun S : Finset I => Disjoint S T ∧ f S = false
  have h0 : (∅ : Finset I) ∈ Z := by simp [Z, hz]
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, h0⟩
  obtain ⟨hST, hS⟩ := (Finset.mem_filter.mp hSZ).2
  have hcap0 := H ∅
  have hcapS := H S
  rw [hz] at hcap0
  rw [hS] at hcapS
  let C := (T ∪ ups f S) ∪ ups f ∅
  refine ⟨C, ?_, ?_⟩
  · have h₁ := Finset.card_union_le T (ups f S)
    have h₂ := Finset.card_union_le (T ∪ ups f S) (ups f ∅)
    change T.card = 3 at ht
    dsimp only [C]
    simp only [Bool.false_eq_true, ↓reduceIte] at hcap0 hcapS
    omega
  · intro B hB hdel hdis
    have havoid (j : I) (hj : j ∈ B) : j ∉ C := Finset.disjoint_left.mp hdis hj
    have hBS : B ⊆ S := by
      intro j hj
      by_contra hn
      have hjT : j ∉ T := fun h => havoid j hj (Finset.mem_union_left _
        (Finset.mem_union_left _ h))
      have hbig : insert j S ∉ Z := by
        intro hh
        have hle := hmax (insert j S) hh
        simp [hn] at hle
      have hf : f (insert j S) = true := by
        cases hv : f (insert j S) with
        | true => rfl
        | false =>
          apply False.elim
          apply hbig
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr
            (fun z hzS hzT => (Finset.mem_insert.mp hzS).elim
              (fun he => hjT (he ▸ hzT)) (fun h => Finset.disjoint_left.mp hST h hzT)), hv⟩
      exact havoid j hj (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, by simp [hf, hS]⟩)))
    have hpos : 0 < B.card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr (fun he => by simp [he, hz] at hB))
    have htwo : 2 ≤ B.card := by
      by_contra! h
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (show B.card = 1 by omega)
      apply havoid j (Finset.mem_singleton_self j)
      apply Finset.mem_union_right
      simp [ups, hB, hz]
    have hsub : B ⊆ dns f B := fun j hj => Finset.mem_filter.mpr
      ⟨hj, by simp [hdel j hj, hB]⟩
    have hcert (X : Finset I) (hk : k ∈ X) (hx : a ∈ X) (hb : b ∈ X) : f X = true :=
      triple_certificate H ht ha hm X (by
        simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
          And.intro hk (And.intro hx hb))
    have hv := off_triple_face H ht hcert B S hB (htwo.trans (Finset.card_le_card hsub)) hBS hST
    simp [hS] at hv

theorem triple_packing_bound {K : Type} [Fintype K] {f : Finset I → Bool}
    (H : Cap f) (hz : f ∅ = false)
    {k a b : I} (ht : ({k,a,b} : Finset I).card = 3) (ha : f {k,a,b} = true)
    (hm : ∀ j ∈ ({k,a,b} : Finset I), f (({k,a,b} : Finset I).erase j) = false)
    (B : K → Finset I) (w : K → ℝ) (hw : ∀ u, 0 ≤ w u)
    (hB : ∀ u, f (B u) = true)
    (hload : ∀ i, (∑ u : K, if i ∈ B u then w u else 0) ≤ 1) :
    ∑ u : K, w u ≤ 9 := by
  obtain ⟨C, hsize, hhit⟩ := triple_transversal H hz ht ha hm
  have hit (u : K) : ∃ i ∈ C, i ∈ B u := by
    let V := (B u).powerset.filter fun A => f A = true
    have hu : B u ∈ V := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.rfl), hB u⟩
    obtain ⟨A, hAV, hmin⟩ := V.exists_min_image Finset.card ⟨B u, hu⟩
    obtain ⟨hpow, hA⟩ := Finset.mem_filter.mp hAV
    have hsub := Finset.mem_powerset.mp hpow
    have hdel (i : I) (hi : i ∈ A) : f (A.erase i) = false := by
      cases hv : f (A.erase i) with
      | false => rfl
      | true =>
        have hle := hmin (A.erase i) (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub), hv⟩)
        have hcard := Finset.card_erase_of_mem hi
        have hpos := Finset.card_pos.mpr ⟨i, hi⟩
        omega
    by_contra! hn
    exact hhit A hA hdel (Finset.disjoint_left.mpr (fun i hi hC => hn i hC (hsub hi)))
  calc
    ∑ u : K, w u ≤ ∑ u : K, ∑ i ∈ C, if i ∈ B u then w u else 0 := by
      apply Finset.sum_le_sum
      intro u _
      obtain ⟨i, hi, hiB⟩ := hit u
      calc
        w u = (if i ∈ B u then w u else 0) := by simp [hiB]
        _ ≤ _ := Finset.single_le_sum
          (f := fun j => if j ∈ B u then w u else 0)
          (fun j _ => by split_ifs <;> first | exact hw u | exact le_rfl) hi
    _ = ∑ i ∈ C, ∑ u : K, if i ∈ B u then w u else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ C, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hload i)
    _ ≤ 9 := by simpa using (show (C.card : ℝ) ≤ 9 by exact_mod_cast hsize)

end MenuThree



end Problem
