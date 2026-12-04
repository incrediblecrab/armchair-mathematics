```lean
namespace SaturatedCorner

private noncomputable abbrev tap {I : Type} (x : I → Bool) (i : I) :=
  flip x {i}

private theorem tap_cancel {I : Type} (x : I → Bool) (i : I) :
    tap (tap x i) i = x := by
  classical
  funext j
  by_cases h : j = i <;> simp [flip, h]

private theorem tap_comm {I : Type} (x : I → Bool) (i j : I) :
    tap (tap x i) j = tap (tap x j) i := by
  classical
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [flip, hi, hj]

private theorem bool_yes {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

private theorem fixed_except {I : Type} (x y : I → Bool) (k : I)
    (h : ∀ i, i ≠ k → y i = x i) : y = x ∨ y = tap x k := by
  classical
  by_cases hk : y k = x k
  · left
    funext i
    by_cases e : i = k
    · subst i; exact hk
    · exact h i e
  · right
    funext i
    by_cases e : i = k
    · subst i
      cases ha : x k <;> cases hb : y k <;> simp_all [flip]
    · simp [flip, e, h i e]

private theorem third_rejects {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (hx : f x = false)
    (cap : sensitivityAt f x ≤ 2) {i j k : I}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : f (tap x i) = true) (hj : f (tap x j) = true) :
    f (tap x k) = false := by
  classical
  by_contra hk
  have sub : ({i,j,k} : Finset I) ⊆
      Finset.univ.filter (fun l => f (tap x l) ≠ f x) := by
    intro l hl
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · simp [hi, hx]
    · simp [hj, hx]
    · simpa only [hx] using hk
  have h : ({i,j,k} : Finset I).card ≤ sensitivityAt f x := Finset.card_le_card sub
  have hc : ({i,j,k} : Finset I).card = 3 := by simp [hij, hik, hjk]
  omega

private theorem count_directions {I E : Type} [Fintype I] [Fintype E]
    (f : (I → Bool) → Bool) (x : I → Bool) (e : E ↪ I)
    (q : E → Prop) [DecidablePred q] (T : Finset I)
    (apart : ∀ k, e k ∉ T)
    (inside : ∀ i ∈ T, f (tap x i) ≠ f x)
    (outside : ∀ k, q k → f (tap x (e k)) ≠ f x) :
    (∑ k : E, if q k then (1 : ℕ) else 0) + T.card ≤ sensitivityAt f x := by
  classical
  let U := Finset.univ.filter q
  have dis : Disjoint (U.map e) T := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
    exact apart k ht
  have sub : U.map e ∪ T ⊆ Finset.univ.filter (fun i => f (tap x i) ≠ f x) := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp h
      exact outside k (Finset.mem_filter.mp hk).2
    · exact inside i h
  calc
    _ = (∑ _k ∈ U, (1 : ℕ)) + T.card := by
      simp only [U, Finset.sum_filter]
    _ = (U.map e ∪ T).card := by simp [Finset.card_union_of_disjoint dis]
    _ ≤ _ := Finset.card_le_card sub

def SheetBound (v N : ℕ) : Prop :=
  ∀ {J E : Type} [Fintype J] [Fintype E]
    (spoil : Bool → E → (J → Bool) → Prop) (corner : (J → Bool) → Bool),
    (∀ k, ∃ t x, spoil t k x) →
    (∀ t k x, spoil t k x → ∀ i j : J,
      ¬ spoil t k (flip x {i}) → ¬ spoil t k (flip x {j}) → i = j) →
    (∀ t x, (∑ k : E, if spoil t k x then (1 : ℕ) else 0) +
      (if corner x = true then 1 else 2) ≤ v) →
    (∀ x, corner x = true →
      (∑ k : E, if (∃ t, spoil t k x ∧ ∃ i : J, ¬ spoil t k (flip x {i}))
        then (1 : ℕ) else 0) ≤ v) →
    Fintype.card E ≤ N

private theorem chart_bound {I J E : Type} [Fintype I] [Fintype J] [Fintype E]
    {v N : ℕ} (bound : SheetBound v N) (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ v)
    (y : (J → Bool) → I → Bool) (d : J ↪ I) (e : E ↪ I) (u : Bool ↪ I)
    (ed : ∀ k i, e k ≠ d i) (eu : ∀ k t, e k ≠ u t) (du : ∀ i t, d i ≠ u t)
    (motion : ∀ x i, y (flip x {i}) = tap (y x) (d i))
    (base : ∀ x, f (y x) = false)
    (sides : ∀ t x, f (tap (y x) (u t)) = true)
    (maximal : ∀ k, ∃ t x, f (tap (tap (y x) (u t)) (e k)) = false) :
    Fintype.card E ≤ N := by
  classical
  let X (t : Bool) (x : J → Bool) := tap (y x) (u t)
  let Z (t : Bool) (k : E) (x : J → Bool) := tap (X t x) (e k)
  let C (x : J → Bool) := tap (X false x) (u true)
  let p (t : Bool) (k : E) (x : J → Bool) : Prop := f (Z t k x) = false
  have sx (t : Bool) (x : J → Bool) : f (X t x) = true := sides t x
  have cs (t : Bool) (x : J → Bool) : tap (X t x) (u (!t)) = C x := by
    cases t
    · rfl
    · exact tap_comm _ _ _
  have opp (t : Bool) : u t ≠ u (!t) := by
    intro h
    have hh := u.injective h
    cases t <;> cases hh
  have zd (t : Bool) (k : E) (x : J → Bool) (i : J) :
      tap (Z t k x) (d i) = Z t k (flip x {i}) := by
    dsimp only [Z, X]
    rw [motion, tap_comm (tap (y x) (u t)) (e k) (d i), tap_comm (y x) (u t) (d i)]
  have ret (t : Bool) (k : E) (x : J → Bool) :
      f (tap (Z t k x) (e k)) = true := by
    change f (tap (tap (X t x) (e k)) (e k)) = true
    rw [tap_cancel, sx]
  have repair (t : Bool) (k : E) (x : J → Bool) (i : J)
      (h : ¬ p t k (flip x {i})) : f (tap (Z t k x) (d i)) = true := by
    rw [zd]
    exact bool_yes h
  apply bound p (fun x => f (C x)) maximal
  · intro t k x hx i j h₁ h₂
    by_contra ne
    have off := third_rejects f (Z t k x) hx (lo _ hx) (ed k i) (ed k j)
      (fun he => ne (d.injective he)) (ret t k x) (repair t k x i h₁)
    simp [repair t k x j h₂] at off
  · intro t x
    have back : f (tap (X t x) (u t)) = false := by
      change f (tap (tap (y x) (u t)) (u t)) = false
      rw [tap_cancel, base]
    have outside (k : E) (hk : p t k x) : f (tap (X t x) (e k)) ≠ f (X t x) := by
      change f (tap (X t x) (e k)) = false at hk
      simp [hk, sx]
    cases hc : f (C x) with
    | false =>
      have A := count_directions f (X t x) e (fun k => p t k x) {u t, u (!t)}
        (fun k => by simp [eu k t, eu k (!t)])
        (by
          intro i h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · simp [back, sx]
          · simp [cs, hc, sx]) outside
      simpa [opp t, hc] using A.trans (hi _ (sx t x))
    | true =>
      have A := count_directions f (X t x) e (fun k => p t k x) {u t}
        (fun k => by simp [eu k t])
        (by intro i h; obtain rfl := Finset.mem_singleton.mp h; simp [back, sx]) outside
      simpa [hc] using A.trans (hi _ (sx t x))
  · intro x hc
    let q (k : E) : Prop := ∃ t, p t k x ∧ ∃ i : J, ¬ p t k (flip x {i})
    have outside (k : E) : q k → f (tap (C x) (e k)) ≠ f (C x) := by
      rintro ⟨t, hs, i, hr⟩
      have off := third_rejects f (Z t k x) hs (lo _ hs)
        (ed k i) (eu k (!t)) (du i (!t)) (ret t k x) (repair t k x i hr)
      have eqn : tap (Z t k x) (u (!t)) = tap (C x) (e k) := by
        change tap (tap (X t x) (e k)) (u (!t)) = _
        rw [tap_comm (X t x) (e k) (u (!t)), cs]
      rw [eqn] at off
      simp [off, hc]
    have A := count_directions f (C x) e q ∅ (by simp) (by simp) outside
    have AA : (∑ k : E, if q k then (1 : ℕ) else 0) ≤ v := by
      simpa using A.trans (hi _ hc)
    refine le_trans ?_ AA
    apply Finset.sum_le_sum
    intro k _
    by_cases h : ∃ t, p t k x ∧ ∃ i : J, ¬ p t k (flip x {i}) <;> simp [q, h]

/-- Every accepting block missing the two specified directions uses at least
two coordinates from the same bounded exterior set. No restriction is made
on the remaining directions or on the size of the block. -/
theorem saturated_cover_of_budget {I : Type} [Fintype I] {v N : ℕ}
    (bound : SheetBound v N) (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ v)
    (x : I → Bool) (hx : f x = false) (u : Bool ↪ I)
    (hs : ∀ t, f (flip x {u t}) = true) :
    ∃ E : Finset I, E.card ≤ N ∧ ∀ B : Finset I, f (flip x B) = true →
      (∃ t, u t ∈ B) ∨ 2 ≤ (B ∩ E).card := by
  classical
  let Good (D : Finset I) : Prop := (∀ t, u t ∉ D) ∧
    ∀ z : I → Bool, (∀ i, i ∉ D → z i = x i) →
      f z = false ∧ ∀ t, f (tap z (u t)) = true
  have init : Good ∅ := by
    refine ⟨by simp, ?_⟩
    intro z hz
    have eqn : z = x := funext fun i => hz i (by simp)
    rw [eqn]
    exact ⟨hx, hs⟩
  let G := Finset.univ.filter Good
  obtain ⟨D, hD, top⟩ := G.exists_max_image (fun T => T.card)
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, init⟩⟩
  have gd : Good D := (Finset.mem_filter.mp hD).2
  let E := Finset.univ.filter (fun i : I => i ∉ D ∧ ∀ t, i ≠ u t)
  let d : ↥D ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  let e : ↥E ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have eD (k : ↥E) : k.val ∉ D := (Finset.mem_filter.mp k.property).2.1
  have eU (k : ↥E) (t : Bool) : k.val ≠ u t := (Finset.mem_filter.mp k.property).2.2 t
  let Y (z : ↥D → Bool) (i : I) := if h : i ∈ D then z ⟨i,h⟩ else x i
  have cube (z : ↥D → Bool) : f (Y z) = false ∧ ∀ t, f (tap (Y z) (u t)) = true :=
    gd.2 _ (fun i hn => by simp [Y, hn])
  have spare (z : ↥D → Bool) (k : ↥E) : f (tap (Y z) k.val) = false :=
    third_rejects f (Y z) (cube z).1 (lo _ (cube z).1)
      (fun h => (by decide : false ≠ true) (u.injective h))
      (eU k false).symm (eU k true).symm ((cube z).2 false) ((cube z).2 true)
  have maximal (k : ↥E) :
      ∃ t z, f (tap (tap (Y z) (u t)) k.val) = false := by
    by_contra missing
    have good : Good (insert k.val D) := by
      refine ⟨fun t => by simp [(eU k t).symm, gd.1 t], ?_⟩
      intro w hw
      let z : ↥D → Bool := fun i => w i.val
      have same (i : I) (ne : i ≠ k.val) : w i = Y z i := by
        by_cases h : i ∈ D
        · simp [Y, z, h]
        · simpa [Y, h] using hw i (by simp [ne, h])
      rcases fixed_except (Y z) w k.val same with he | he
      · rw [he]; exact cube z
      · rw [he]
        refine ⟨spare z k, fun t => ?_⟩
        rw [tap_comm (Y z) k.val (u t)]
        exact bool_yes (fun h => missing ⟨t, z, h⟩)
    have hm := top (insert k.val D) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, good⟩)
    have hlt : D.card < (insert k.val D).card := by
      rw [Finset.card_insert_of_notMem (eD k)]; omega
    exact (not_le_of_gt hlt) hm
  have motion (z : ↥D → Bool) (i : ↥D) : Y (flip z {i}) = tap (Y z) (d i) := by
    funext j
    by_cases hj : j ∈ D
    · by_cases eqn : j = i.val
      · subst j; simp [Y, d, flip, i.property]
      · have ne : (⟨j,hj⟩ : ↥D) ≠ i := fun h => eqn (congrArg Subtype.val h)
        simp [Y, d, flip, hj, ne, eqn]
    · have ne : j ≠ i.val := by intro h; subst j; exact hj i.property
      simp [Y, d, flip, hj, ne]
  have ED (k : ↥E) (i : ↥D) : e k ≠ d i := by
    change k.val ≠ i.val
    intro h
    exact eD k (h ▸ i.property)
  have DU (i : ↥D) (t : Bool) : d i ≠ u t := by
    change i.val ≠ u t
    intro h
    exact gd.1 t (h ▸ i.property)
  have hn := chart_bound bound f lo hi Y d e u ED eU DU motion
    (fun z => (cube z).1) (fun t z => (cube z).2 t) maximal
  refine ⟨E, by simpa only [Fintype.card_coe] using hn, ?_⟩
  intro B accept
  by_cases hside : ∃ t, u t ∈ B
  · exact Or.inl hside
  right
  let w := flip x B
  let z : ↥D → Bool := fun i => w i.val
  have diff (i : I) (hne : w i ≠ Y z i) : i ∈ B ∩ E := by
    have hd' : i ∉ D := fun h => hne (by simp [Y, z, h])
    have hb : i ∈ B := by
      by_contra h
      exact hne (by simp [Y, w, flip, hd', h])
    exact Finset.mem_inter.mpr ⟨hb, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hd', fun t he => hside ⟨t, he ▸ hb⟩⟩⟩
  have neq : w ≠ Y z := by
    intro he
    have hh : f w = true := accept
    rw [he, (cube z).1] at hh
    contradiction
  obtain ⟨i, him⟩ : ∃ i, w i ≠ Y z i := by
    by_contra! h
    exact neq (funext h)
  let k : ↥E := ⟨i, (Finset.mem_inter.mp (diff i him)).2⟩
  have ex : ∃ j, j ≠ i ∧ w j ≠ Y z j := by
    by_contra h
    have onlyAt (j : I) (hj : j ≠ i) : w j = Y z j := by
      by_contra bad
      exact h ⟨j, hj, bad⟩
    rcases fixed_except (Y z) w i onlyAt with he | he
    · exact neq he
    · have hh : f w = true := accept
      have ff : f (tap (Y z) i) = false := spare z k
      rw [he, ff] at hh
      contradiction
  obtain ⟨j, hji, hj⟩ := ex
  have sub : ({j,i} : Finset I) ⊆ B ∩ E := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact diff _ hj
    · exact diff _ him
  simpa [hji] using Finset.card_le_card sub

theorem sixteen_direction_cover {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ 6)
    (x : I → Bool) (hx : f x = false) (u : Bool ↪ I)
    (hs : ∀ t, f (flip x {u t}) = true) :
    ∃ E : Finset I, E.card ≤ 16 ∧ ∀ B : Finset I, f (flip x B) = true →
      (∃ t, u t ∈ B) ∨ 2 ≤ (B ∩ E).card := by
  apply saturated_cover_of_budget (v := 6) _ f lo hi x hx u hs
  intro J E _ _
  exact exterior_corner_budget 6

end SaturatedCorner
```
