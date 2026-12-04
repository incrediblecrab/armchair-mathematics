```lean
namespace SingletonGuard

variable {I : Type} [DecidableEq I]

def additions (f : Finset I → Bool) (U X : Finset I) (c : Bool) : Finset I :=
  U.filter fun i => i ∉ X ∧ f (insert i X) = c

def deletions (f : Finset I → Bool) (X : Finset I) (c : Bool) : Finset I :=
  X.filter fun i => f (X.erase i) = c

private theorem yes {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

private theorem no {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

private theorem safe_add {f : Finset I → Bool} {U B : Finset I} {i : I}
    (hb : f B = true) (hi : i ∈ U) (hg : i ∉ additions f U B false) :
    f (insert i B) = true := by
  by_cases h : i ∈ B
  · simpa only [Finset.insert_eq_of_mem h] using hb
  · exact yes fun e => hg (Finset.mem_filter.mpr ⟨hi, h, e⟩)

private theorem two_members {T : Finset I} {i j : I}
    (hne : i ≠ j) (hi : i ∈ T) (hj : j ∈ T) : 2 ≤ T.card := by
  have sub : ({i,j} : Finset I) ⊆ T :=
    Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
  simpa [hne] using Finset.card_le_card sub

private theorem square {f : Finset I → Bool}
    (hd : ∀ X, f X = false → (deletions f X true).card ≤ 1)
    (X : Finset I) (i j : I)
    (hi : f (insert i X) = true) (hj : f (insert j X) = true) :
    f (insert j (insert i X)) = true := by
  by_cases hj' : j ∈ insert i X
  · simpa only [Finset.insert_eq_of_mem hj'] using hi
  by_cases hi' : i ∈ X
  · simpa only [Finset.insert_eq_of_mem hi'] using hj
  have hji : j ≠ i := fun e => hj' (by simp [e])
  have hij : i ∉ insert j X := by simp [Ne.symm hji, hi']
  apply yes
  intro bad
  have dj : j ∈ deletions f (insert j (insert i X)) true := by
    simp [deletions, hj', hi]
  have di : i ∈ deletions f (insert j (insert i X)) true := by
    rw [Finset.insert_comm j i]
    simp [deletions, hij, hj]
  have lo := two_members hji dj di
  have up := hd _ bad
  omega

private theorem cone {f : Finset I → Bool}
    (hd : ∀ X, f X = false → (deletions f X true).card ≤ 1)
    {A B : Finset I} (hb : f B = true)
    (seed : ∀ i ∈ A, f (insert i B) = true) : f (A ∪ B) = true := by
  have grow (S : Finset I) : S ⊆ A →
      f (S ∪ B) = true ∧ ∀ j ∈ A, f (insert j (S ∪ B)) = true := by
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simpa only [Finset.empty_union] using And.intro hb seed
    | @insert i S _ ih =>
      intro h
      obtain ⟨hi,hs⟩ := Finset.insert_subset_iff.mp h
      obtain ⟨_,prev⟩ := ih hs
      have e : insert i S ∪ B = insert i (S ∪ B) := by
        ext k
        simp [or_assoc]
      rw [e]
      exact ⟨prev i hi, fun j hj => square hd _ i j (prev i hi) (prev j hj)⟩
  exact (grow A Finset.Subset.rfl).1

private theorem valley {f : Finset I → Bool} {U : Finset I}
    (cap : ∀ X ⊆ U, f X = false →
      (additions f U X true).card + 2 * (deletions f X true).card ≤ 2)
    {X : Finset I} (hx : X ⊆ U) {i j : I} (hi : i ∈ U) (hj : j ∈ U)
    (hc : f X = true) (hr : f (insert i X) = false) :
    f (insert j (insert i X)) = false := by
  by_cases h : j ∈ insert i X
  · simpa only [Finset.insert_eq_of_mem h] using hr
  have hi' : i ∉ X := by
    intro he
    simpa [Finset.insert_eq_of_mem he, hc] using hr
  have di : i ∈ deletions f (insert i X) true := by
    simp [deletions, hi', hc]
  apply no
  intro ht
  have aj : j ∈ additions f U (insert i X) true :=
    Finset.mem_filter.mpr ⟨hj, h, ht⟩
  have p := Finset.card_pos.mpr ⟨i,di⟩
  have q := Finset.card_pos.mpr ⟨j,aj⟩
  have lim := cap _ (Finset.insert_subset_iff.mpr ⟨hi,hx⟩) hr
  omega

private theorem boundary {f : Finset I → Bool} {U V : Finset I}
    (hv : V ⊆ U) (hz : f ∅ = false)
    (cap : ∀ X ⊆ U, f X = false → (additions f U X true).card ≤ 2) :
    ∃ M ⊆ V, f M = false ∧ (V \ M).card ≤ 2 := by
  let F := V.powerset.filter fun X => f X = false
  have hf : F.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),hz⟩⟩
  obtain ⟨M,hm,largest⟩ := Finset.exists_max_image F (fun X => X.card) hf
  obtain ⟨hmv,hr⟩ := Finset.mem_filter.mp hm
  have mv := Finset.mem_powerset.mp hmv
  refine ⟨M,mv,hr,le_trans (Finset.card_le_card ?_) (cap M (mv.trans hv) hr)⟩
  intro i hi
  obtain ⟨hiv,him⟩ := Finset.mem_sdiff.mp hi
  refine Finset.mem_filter.mpr ⟨hv hiv,him,yes fun bad => ?_⟩
  have hmem : insert i M ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hiv,mv⟩),bad⟩
  have he := largest _ hmem
  simp [him] at he

private theorem minimal_term {f : Finset I → Bool} {X : Finset I} (hx : f X = true) :
    ∃ C ⊆ X, f C = true ∧ ∀ i ∈ C, f (C.erase i) = false := by
  let F := X.powerset.filter fun Y => f Y = true
  have hf : F.Nonempty := ⟨X,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,hx⟩⟩
  obtain ⟨C,hC,smallest⟩ := Finset.exists_min_image F (fun Y => Y.card) hf
  obtain ⟨hc,h⟩ := Finset.mem_filter.mp hC
  have sub := Finset.mem_powerset.mp hc
  refine ⟨C,sub,h,fun i hi => no fun bad => ?_⟩
  have mem : C.erase i ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub),bad⟩
  have le := smallest _ mem
  change C.card ≤ (C.erase i).card at le
  rw [Finset.card_erase_of_mem hi] at le
  have pos := Finset.card_pos.mpr ⟨i,hi⟩
  omega

private theorem split_cost (U D M : Finset I) :
    (U \ M).card ≤ D.card + ((U \ D) \ M).card := by
  calc
    _ ≤ (D ∪ ((U \ D) \ M)).card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hu,hm⟩ := Finset.mem_sdiff.mp hi
      by_cases hd : i ∈ D
      · exact Finset.mem_union_left _ hd
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu,hd⟩,hm⟩)
    _ ≤ _ := Finset.card_union_le _ _

private theorem face_two {f : Finset I → Bool} (U : Finset I) (hz : f ∅ = false)
    (hd : ∀ X, f X = false → (deletions f X true).card ≤ 1)
    (h0 : ∀ X ⊆ U, f X = false →
      (additions f U X true).card + 2 * (deletions f X true).card ≤ 2)
    (h1 : ∀ X ⊆ U, f X = true →
      (additions f U X false).card + 2 * (deletions f X false).card ≤ 6) :
    ∃ M ⊆ U, (U \ M).card ≤ 4 ∧ ∀ X ⊆ M, f X = false := by
  have cap (X : Finset I) (hX : X ⊆ U) (hr : f X = false) :
      (additions f U X true).card ≤ 2 := by
    have := h0 X hX hr
    omega
  suffices cut : ∃ D : Finset I, D.card ≤ 2 ∧
      ∀ M ⊆ U \ D, f M = false → ∀ X ⊆ M, f X = false by
    obtain ⟨D,price,cold⟩ := cut
    have sub : U \ D ⊆ U := fun _ h => (Finset.mem_sdiff.mp h).1
    obtain ⟨M,hm,hr,hc⟩ := boundary sub hz cap
    exact ⟨M,hm.trans sub,by have := split_cost U D M; omega,cold M hm hr⟩
  by_cases hp : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧
      f {a} = false ∧ f {b} = false ∧ f {a,b} = true
  · obtain ⟨a,ha,b,hb,hab,sa,sb,pin⟩ := hp
    let B : Finset I := {a,b}
    let G := additions f U B false
    have bU : B ⊆ U := Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
    have da : a ∈ deletions f B false := by simp [deletions,B,hab,sb]
    have db : b ∈ deletions f B false := by
      rw [show B = {b,a} by ext k; simp [B,or_comm]]
      simp [deletions, Ne.symm hab, sa]
    have d2 := two_members hab da db
    have budget := h1 B bU pin
    have g2 : G.card ≤ 2 := by dsimp [G]; omega
    refine ⟨G,g2,?_⟩
    let V := U \ G
    have vu : V ⊆ U := fun _ h => (Finset.mem_sdiff.mp h).1
    have av : a ∈ V := by simp [V,G,additions,B,ha]
    have bv : b ∈ V := by simp [V,G,additions,B,hb]
    have anchor (Y : Finset I) (hy : Y ⊆ V) : f (insert b (insert a Y)) = true := by
      have e : Y ∪ B = insert b (insert a Y) := by
        ext k
        simp [B,or_assoc,or_left_comm,or_comm]
      rw [← e]
      exact cone hd pin fun i hi => safe_add pin (vu (hy hi)) (Finset.mem_sdiff.mp (hy hi)).2
    have step (Y : Finset I) (hy : Y ⊆ V) (ht : f Y = true) (j : I) (hj : j ∈ V) :
        f (insert j Y) = true := by
      apply yes
      intro bad
      have ax : f (insert a Y) = true := by
        apply yes
        intro badA
        have v := valley h0 (hy.trans vu) ha hb ht badA
        rw [anchor Y hy] at v
        contradiction
      have badJA : f (insert j (insert a Y)) = false := by
        rw [Finset.insert_comm j a]
        exact valley h0 (hy.trans vu) (vu hj) ha ht bad
      have v := valley h0 (Finset.insert_subset_iff.mpr ⟨ha,hy.trans vu⟩) (vu hj) hb ax badJA
      rw [Finset.insert_comm j a Y, anchor _ (Finset.insert_subset_iff.mpr ⟨hj,hy⟩)] at v
      contradiction
    intro M hm hr X hX
    apply no
    intro ht
    have hot := cone hd ht (A := M) fun j hj => step X (hX.trans hm) ht j (hm hj)
    rw [Finset.union_eq_left.mpr hX,hr] at hot
    contradiction
  · let S := additions f U ∅ true
    refine ⟨S,cap ∅ (Finset.empty_subset _) hz,?_⟩
    intro M hm hr X hX
    apply no
    intro ht
    obtain ⟨C,cX,hc,hmin⟩ := minimal_term ht
    have cm := cX.trans hX
    have cv := cm.trans hm
    have cu : C ⊆ U := fun _ hi => (Finset.mem_sdiff.mp (cv hi)).1
    have sing (i : I) (hi : i ∈ C) : f {i} = false := by
      apply no
      intro hit
      exact (Finset.mem_sdiff.mp (cv hi)).2
        (Finset.mem_filter.mpr ⟨cu hi,by simp,by simpa using hit⟩)
    have big : 3 ≤ C.card := by
      by_contra! small
      have casesC : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 := by omega
      rcases casesC with e | e | e
      · simpa [Finset.card_eq_zero.mp e,hz] using hc
      · obtain ⟨i,he⟩ := Finset.card_eq_one.mp e
        have h := sing i (by simp [he])
        rw [he,h] at hc
        contradiction
      · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp e
        have ha : a ∈ C := by simp [he]
        have hb : b ∈ C := by simp [he]
        exact hp ⟨a,cu ha,b,cu hb,hab,sing a ha,sing b hb,he ▸ hc⟩
    have dC : deletions f C false = C := by
      ext i
      exact ⟨fun h => (Finset.mem_filter.mp h).1,
        fun hi => Finset.mem_filter.mpr ⟨hi,hmin i hi⟩⟩
    have lim := h1 C cu hc
    rw [dC] at lim
    have emptyG : additions f U C false = ∅ := Finset.card_eq_zero.mp (by omega)
    have hot := cone hd hc (A := M) fun i hi =>
      safe_add hc (Finset.mem_sdiff.mp (hm hi)).1 (by simp [emptyG])
    rw [Finset.union_eq_left.mpr cm,hr] at hot
    contradiction

/-- At weighted budget `(3,2)`, one accepting singleton suffices for a
    nine-coordinate zero-certificate, regardless of the other singletons. -/
theorem nine_coordinate_certificate [Fintype I] (f : Finset I → Bool)
    (hz : f ∅ = false) (u : I) (hu : f {u} = true)
    (h0 : ∀ X, f X = false →
      (additions f Finset.univ X true).card + 2 * (deletions f X true).card ≤ 3)
    (h1 : ∀ X, f X = true →
      (additions f Finset.univ X false).card + 2 * (deletions f X false).card ≤ 6) :
    ∃ T : Finset I, T.card ≤ 9 ∧ ∀ X, Disjoint X T → f X = false := by
  have hd (X : Finset I) (hr : f X = false) : (deletions f X true).card ≤ 1 := by
    have := h0 X hr
    omega
  let G := additions f Finset.univ {u} false
  let D := insert u G
  let U := Finset.univ \ D
  have du : u ∈ deletions f {u} false := by simp [deletions,hz]
  have pos := Finset.card_pos.mpr ⟨u,du⟩
  have lim := h1 {u} hu
  have g4 : G.card ≤ 4 := by dsimp [G]; omega
  have ug : u ∉ G := by simp [G,additions]
  have d5 : D.card ≤ 5 := by simpa [D,ug] using (show G.card + 1 ≤ 5 by omega)
  have out : u ∉ U := by simp [U,D]
  have lit (X : Finset I) (hx : X ⊆ U) : f (insert u X) = true := by
    have e : X ∪ {u} = insert u X := by ext k; simp [or_comm]
    rw [← e]
    apply cone hd hu
    intro i hi
    apply safe_add hu (Finset.mem_univ i)
    intro hg
    exact (Finset.mem_sdiff.mp (hx hi)).2 (Finset.mem_insert_of_mem hg)
  have sub (X : Finset I) (c : Bool) :
      additions f U X c ⊆ additions f Finset.univ X c := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have free0 (X : Finset I) (hx : X ⊆ U) (hr : f X = false) :
      (additions f U X true).card + 2 * (deletions f X true).card ≤ 2 := by
    have extra : u ∉ additions f U X true := fun h => out (Finset.mem_filter.mp h).1
    have inc : insert u (additions f U X true) ⊆ additions f Finset.univ X true :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,fun h => out (hx h),lit X hx⟩,sub _ _⟩
    have count := Finset.card_le_card inc
    rw [Finset.card_insert_of_notMem extra] at count
    have := h0 X hr
    omega
  have free1 (X : Finset I) (_ : X ⊆ U) (ht : f X = true) :
      (additions f U X false).card + 2 * (deletions f X false).card ≤ 6 := by
    exact le_trans (Nat.add_le_add_right (Finset.card_le_card (sub X false)) _) (h1 X ht)
  obtain ⟨M,_,cost,cold⟩ := face_two U hz hd free0 free1
  refine ⟨Finset.univ \ M,?_,?_⟩
  · have split := split_cost Finset.univ D M
    change (Finset.univ \ M).card ≤ D.card + (U \ M).card at split
    omega
  · intro X h
    apply cold X
    intro i hi
    by_contra hm
    exact Finset.disjoint_left.mp h hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hm⟩)

end SingletonGuard
```
