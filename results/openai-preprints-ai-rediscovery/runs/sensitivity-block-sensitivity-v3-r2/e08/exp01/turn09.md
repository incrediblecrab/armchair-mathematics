```lean
namespace MenuTwo

variable {I : Type} [DecidableEq I] [Fintype I]

def ups (f : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ S ∧ f (insert i S) ≠ f S

def dns (f : Finset I → Bool) (S : Finset I) : Finset I :=
  S.filter fun i => f (S.erase i) ≠ f S

def Cap (f : Finset I → Bool) : Prop :=
  ∀ S, (ups f S).card + 2 * (dns f S).card ≤ if f S then 6 else 3

def PosCert (f : Finset I → Bool) (T : Finset I) : Prop :=
  ∀ S : Finset I, T ⊆ S → f S = true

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
    have hei : X.erase i = insert j S := Finset.erase_insert (by simp [hne, his])
    have hej : X.erase j = insert i S := by
      dsimp [X]
      rw [Finset.insert_comm i j]
      exact Finset.erase_insert (by simp [Ne.symm hne, hjs])
    have hdi : i ∈ dns f X := Finset.mem_filter.mpr
      ⟨by simp [X], by simp [hei, hj, hx]⟩
    have hdj : j ∈ dns f X := Finset.mem_filter.mpr
      ⟨by simp [X], by simp [hej, hi, hx]⟩
    have hsub : ({i,j} : Finset I) ⊆ dns f X :=
      Finset.insert_subset hdi (Finset.singleton_subset_iff.mpr hdj)
    have htwo : 2 ≤ (dns f X).card := by
      simpa [hne] using Finset.card_le_card hsub
    have hcap : (ups f X).card + 2 * (dns f X).card ≤ 3 := by simpa [hx] using H X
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
    (ht : T.card = 3) (ha : f T = true) (hm : ∀ k ∈ T, f (T.erase k) = false) :
    PosCert f T := by
  have hd : T ⊆ dns f T :=
    fun k hk => Finset.mem_filter.mpr ⟨hk, by simp [hm k hk, ha]⟩
  have hd3 := Finset.card_le_card hd
  have hcap : (ups f T).card + 2 * (dns f T).card ≤ 6 := by simpa [ha] using H T
  intro S hs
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

-- Each bad extension i produces a transversal of the positive certificates.
-- It contains ALL the other bad directions, and costs at most |ups f B|.
theorem blocker_cover {f : Finset I → Bool} (H : Cap f) (B : Finset I)
    (hB : f B = true) {i : I} (hi : i ∈ ups f B) :
    ∃ C : Finset I, (ups f B).erase i ⊆ C ∧ C.card ≤ (ups f B).card ∧
      ∀ T : Finset I, PosCert f T → ¬ Disjoint T C := by
  let D := (ups f B).erase i
  obtain ⟨hiB, hcross⟩ := (Finset.mem_filter.mp hi).2
  have hfall : f (insert i B) = false := by cases hv : f (insert i B) <;> simp_all
  let Z := Finset.univ.filter fun S : Finset I =>
    insert i B ⊆ S ∧ Disjoint S D ∧ f S = false
  have hbase : insert i B ∈ Z := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, ?_, hfall⟩
    apply Finset.disjoint_left.mpr
    intro j hj hjD
    obtain ⟨hji, hjup⟩ := Finset.mem_erase.mp hjD
    exact (Finset.mem_insert.mp hj).elim hji (Finset.mem_filter.mp hjup).2.1
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨_, hbase⟩
  obtain ⟨hBS, hSD, hS⟩ := (Finset.mem_filter.mp hSZ).2
  have hiS := hBS (Finset.mem_insert_self i B)
  have hBer : B ⊆ S.erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_, hBS (Finset.mem_insert_of_mem hj)⟩
    exact fun he => hiB (he ▸ hj)
  have hg (j : I) (hj : j ∈ S.erase i) : f (insert j B) = true := by
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    by_cases hjB : j ∈ B
    · simpa [Finset.insert_eq_of_mem hjB] using hB
    cases hv : f (insert j B) with
    | true => rfl
    | false =>
      exact False.elim (Finset.disjoint_left.mp hSD hjS (Finset.mem_erase.mpr
        ⟨hji, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjB, by simp [hv, hB]⟩⟩))
  have hgood : f (S.erase i) = true := by
    simpa [Finset.union_eq_right.mpr hBer] using good_face H B (S.erase i) hB hg
  have hdn : i ∈ dns f S := Finset.mem_filter.mpr ⟨hiS, by simp [hgood, hS]⟩
  have hpos := Finset.card_pos.mpr ⟨i, hdn⟩
  have hcap : (ups f S).card + 2 * (dns f S).card ≤ 3 := by simpa [hS] using H S
  refine ⟨D ∪ ups f S, Finset.subset_union_left, ?_, ?_⟩
  · have hc := Finset.card_union_le D (ups f S)
    have hd : D.card = (ups f B).card - 1 := Finset.card_erase_of_mem hi
    have hp := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  · intro T ht hdis
    have hTS : T ⊆ S := by
      intro j hj
      by_contra hn
      have hav := Finset.disjoint_left.mp hdis hj
      have hjD : j ∉ D := fun h => hav (Finset.mem_union_left _ h)
      have hout : insert j S ∉ Z := by
        intro hh
        have hle := hmax (insert j S) hh
        simp [hn] at hle
      have hf : f (insert j S) = true := by
        cases hv : f (insert j S) with
        | true => rfl
        | false =>
          apply False.elim
          apply hout
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun k hk => Finset.mem_insert_of_mem (hBS hk), ?_, hv⟩
          apply Finset.disjoint_left.mpr
          intro k hk hkD
          exact (Finset.mem_insert.mp hk).elim (fun he => hjD (he ▸ hkD))
            (fun he => Finset.disjoint_left.mp hSD he hkD)
      exact hav (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hn, by simp [hf, hS]⟩))
    simp [hS] at *

end MenuTwo
```
