```lean
namespace TripleGuard

variable {I : Type} [DecidableEq I] [Fintype I]

def adds (f : Finset I → Bool) (X : Finset I) (c : Bool) : Finset I :=
  Finset.univ.filter fun i => i ∉ X ∧ f (insert i X) = c

def dels (f : Finset I → Bool) (X : Finset I) (c : Bool) : Finset I :=
  X.filter fun i => f (X.erase i) = c

private theorem incidence {α β : Type} (S : Finset α) (T : Finset β)
    (p : α → β → Prop) [DecidableRel p] :
    (∑ a ∈ S, (T.filter (p a)).card) =
      ∑ b ∈ T, (S.filter fun a => p a b).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private theorem inexpensive_cover (E : Finset (Finset I))
    (hne : ∀ e ∈ E, e.Nonempty) :
    ∃ T : Finset I, T.card ≤ E.card ∧ ∀ e ∈ E, ∃ i ∈ e, i ∈ T := by
  induction E using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert e E he ih =>
    obtain ⟨T,ht,hit⟩ := ih fun x hx => hne x (Finset.mem_insert_of_mem hx)
    obtain ⟨i,hi⟩ := hne e (Finset.mem_insert_self _ _)
    refine ⟨insert i T, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem he]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ht 1)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨i,hi,Finset.mem_insert_self _ _⟩
      · obtain ⟨j,hj,hT⟩ := hit x hx
        exact ⟨j,hj,Finset.mem_insert_of_mem hT⟩

/-- At the endpoint `(L,q) = (3,3/2)`, a minimal accepting triple has
a one-certificate fixing the triple present and at most three coordinates
absent. The other coordinates are unrestricted. -/
theorem triple_certificate (f : Finset I → Bool)
    (h0 : ∀ X, f X = false →
      2 * (adds f X true).card + 3 * (dels f X true).card ≤ 6)
    (h1 : ∀ X, f X = true →
      2 * (adds f X false).card + 3 * (dels f X false).card ≤ 9)
    (B : Finset I) (sz : B.card = 3) (hot : f B = true)
    (minimal : ∀ b ∈ B, f (B.erase b) = false) :
    ∃ T : Finset I, Disjoint B T ∧ T.card ≤ 3 ∧
      ∀ Y : Finset I, B ⊆ Y → Disjoint Y T → f Y = true := by
  classical
  have dB : dels f B false = B := by
    ext b
    exact ⟨fun h => (Finset.mem_filter.mp h).1,
      fun hb => Finset.mem_filter.mpr ⟨hb,minimal b hb⟩⟩
  have noG : adds f B false = ∅ := by
    have h := h1 B hot
    rw [dB,sz] at h
    exact Finset.card_eq_zero.mp (by omega)
  have first (i : I) : f (insert i B) = true := by
    by_cases hi : i ∈ B
    · simpa only [Finset.insert_eq_of_mem hi] using hot
    · cases h : f (insert i B) with
      | true => rfl
      | false =>
        have m : i ∈ adds f B false := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,h⟩
        simp [noG] at m
  let E := Finset.univ.filter fun e : Finset I =>
    e.card = 2 ∧ Disjoint e B ∧ f (e ∪ B) = false
  let deg (i : I) := (E.filter fun e => i ∈ e).card
  let R (i : I) := B.filter fun b => i ∉ B ∧ f (insert i (B.erase b)) = true
  have edge {e : Finset I} (he : e ∈ E) :
      e.card = 2 ∧ Disjoint e B ∧ f (e ∪ B) = false := (Finset.mem_filter.mp he).2
  have sumR : (∑ i, (R i).card) ≤ 6 := by
    change (∑ i, (B.filter fun b => i ∉ B ∧ f (insert i (B.erase b)) = true).card) ≤ 6
    rw [incidence]
    calc
      _ ≤ ∑ _b ∈ B, 2 := by
        apply Finset.sum_le_sum
        intro b hb
        let O := Finset.univ.filter fun i => i ∉ B ∧ f (insert i (B.erase b)) = true
        change O.card ≤ 2
        have out : b ∉ O := by simp [O,hb]
        have sub : insert b O ⊆ adds f (B.erase b) true := by
          apply Finset.insert_subset_iff.mpr
          constructor
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.notMem_erase _ _,
              by simpa only [Finset.insert_erase hb] using hot⟩
          · intro i hi
            obtain ⟨_,hnot,hr⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun hin => hnot (Finset.erase_subset _ _ hin),hr⟩
        have c := Finset.card_le_card sub
        rw [Finset.card_insert_of_notMem out] at c
        have lim := h0 _ (minimal b hb)
        omega
      _ = 6 := by simp [sz]
  have budget (i : I) : 2 * deg i ≤ 3 * (R i).card := by
    by_cases hi : i ∈ B
    · have h : E.filter (fun e => i ∈ e) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨ee,ie⟩ := Finset.mem_filter.mp he
        exact Finset.disjoint_left.mp (edge ee).2.1 ie hi
      simp [deg,h]
    · have sub : E.filter (fun e => i ∈ e) ⊆
          (adds f (insert i B) false).image (fun j => ({j,i} : Finset I)) := by
        intro e he
        obtain ⟨ee,ie⟩ := Finset.mem_filter.mp he
        obtain ⟨two,dis,bad⟩ := edge ee
        obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp two
        simp only [Finset.mem_insert,Finset.mem_singleton] at ie
        rcases ie with rfl | rfl
        · refine Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,?_⟩
          · have bB := Finset.disjoint_left.mp dis (show b ∈ ({i,b} : Finset I) by simp)
            simp [Ne.symm hab,bB]
          · simpa [Finset.insert_comm, Finset.insert_union] using bad
          · exact Finset.pair_comm _ _
        · refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,rfl⟩
          · have aB := Finset.disjoint_left.mp dis (show a ∈ ({a,i} : Finset I) by simp)
            simp [hab,aB]
          · simpa [Finset.insert_union] using bad
      have up : deg i ≤ (adds f (insert i B) false).card :=
        (Finset.card_le_card sub).trans Finset.card_image_le
      have subD : B \ R i ⊆ dels f (insert i B) false := by
        intro b hb
        obtain ⟨bB,br⟩ := Finset.mem_sdiff.mp hb
        have bi : b ≠ i := fun e => hi (e ▸ bB)
        have eq : (insert i B).erase b = insert i (B.erase b) := by
          ext k
          simp only [Finset.mem_erase,Finset.mem_insert]
          grind
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_insert_of_mem bB,?_⟩
        rw [eq]
        cases h : f (insert i (B.erase b)) with
        | false => rfl
        | true => exact False.elim (br (Finset.mem_filter.mpr ⟨bB,hi,h⟩))
      have c := Finset.card_le_card subD
      have part : (B \ R i).card + (R i).card = 3 :=
        (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).trans sz
      have lim := h1 _ (first i)
      omega
  have twice : (∑ i, deg i) = 2 * E.card := by
    change (∑ i, (E.filter fun e => i ∈ e).card) = _
    rw [incidence]
    calc
      _ = ∑ e ∈ E, 2 := by
        apply Finset.sum_congr rfl
        intro e he
        simpa using (edge he).1
      _ = _ := by simp [Nat.mul_comm]
  have E4 : E.card ≤ 4 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) fun i _ => budget i
    simp only [← Finset.mul_sum,twice] at h
    omega
  have ne (e : Finset I) (he : e ∈ E) : e.Nonempty := Finset.card_pos.mp (by rw [(edge he).1]; decide)
  have cover : ∃ T : Finset I, T.card ≤ 3 ∧ ∀ e ∈ E, ∃ i ∈ e, i ∈ T := by
    by_cases h3 : E.card ≤ 3
    · obtain ⟨T,hT,hit⟩ := inexpensive_cover E ne
      exact ⟨T,hT.trans h3,hit⟩
    have large : ∃ i, 2 ≤ deg i := by
      by_contra! low
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset I))
        fun i _ => (show deg i ≤ (R i).card by have := budget i; have := low i; omega)
      omega
    obtain ⟨i,hi⟩ := large
    let F := E.filter fun e => i ∉ e
    have fc : F.card ≤ 2 := by
      have h := Finset.card_filter_add_card_filter_not (s := E) (fun e => i ∈ e)
      change deg i + F.card = E.card at h
      omega
    obtain ⟨T,hT,hit⟩ := inexpensive_cover F fun e he => ne e (Finset.mem_filter.mp he).1
    refine ⟨insert i T, (Finset.card_insert_le _ _).trans (by omega),?_⟩
    intro e he
    by_cases h : i ∈ e
    · exact ⟨i,h,Finset.mem_insert_self _ _⟩
    · obtain ⟨j,hj,ht⟩ := hit e (Finset.mem_filter.mpr ⟨he,h⟩)
      exact ⟨j,hj,Finset.mem_insert_of_mem ht⟩
  obtain ⟨T,hT,hit⟩ := cover
  refine ⟨T \ B,Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_sdiff.mp h).2 hi),
    (Finset.card_le_card (Finset.sdiff_subset : T \ B ⊆ T)).trans hT,?_⟩
  intro Y bY disY
  cases hY : f Y with
  | true => rfl
  | false =>
    exfalso
    let F := (Y \ B).powerset.filter fun Z => f (Z ∪ B) = false
    have whole : (Y \ B) ∪ B = Y := by ext i; simp only [Finset.mem_union,Finset.mem_sdiff]; grind
    have hn : F.Nonempty := ⟨Y \ B,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,by rwa [whole]⟩⟩
    obtain ⟨Z,hZ,least⟩ := Finset.exists_min_image F (fun A => A.card) hn
    obtain ⟨zs,zc⟩ := Finset.mem_filter.mp hZ
    have sub := Finset.mem_powerset.mp zs
    have zdis : Disjoint Z B := Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (sub hi)).2
    have subD : Z ⊆ dels f (Z ∪ B) true := by
      intro i hi
      have ib := (Finset.mem_sdiff.mp (sub hi)).2
      have eq : (Z ∪ B).erase i = Z.erase i ∪ B := by
        ext k
        simp only [Finset.mem_union,Finset.mem_erase]
        grind
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_union_left _ hi,?_⟩
      rw [eq]
      cases h : f (Z.erase i ∪ B) with
      | true => rfl
      | false =>
        have he : Z.erase i ∈ F := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub),h⟩
        have bad := least _ he
        change Z.card ≤ (Z.erase i).card at bad
        rw [Finset.card_erase_of_mem hi] at bad
        have pos := Finset.card_pos.mpr ⟨i,hi⟩
        omega
    have c := Finset.card_le_card subD
    have lim := h0 _ zc
    have sizes : Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2 := by omega
    rcases sizes with h | h | h
    · simpa [Finset.card_eq_zero.mp h,hot] using zc
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
      simpa [first] using zc
    · have he : Z ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,zdis,zc⟩
      obtain ⟨i,iz,it⟩ := hit Z he
      obtain ⟨iy,ib⟩ := Finset.mem_sdiff.mp (sub iz)
      exact Finset.disjoint_left.mp disY iy (Finset.mem_sdiff.mpr ⟨it,ib⟩)

end TripleGuard
```
