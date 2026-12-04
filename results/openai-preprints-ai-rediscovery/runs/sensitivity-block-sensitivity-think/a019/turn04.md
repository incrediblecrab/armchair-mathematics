```lean
namespace SaturatedCorner

private noncomputable def mark (p : Prop) : ℕ := if p then 1 else 0

private theorem mark_mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  classical
  by_cases hp : p
  · simp [mark, hp, h hp]
  · simp [mark, hp]

private theorem adjacent_spoil {J : Type} [Fintype J]
    (p : (J → Bool) → Prop) (hit : ∃ z, p z)
    (one : ∀ z, p z → ∀ i j : J,
      ¬ p (flip z {i}) → ¬ p (flip z {j}) → i = j)
    (x : J → Bool) (hx : ¬ p x) : ∃ i : J, p (flip x {i}) := by
  classical
  obtain ⟨y, hy⟩ := hit
  let T : Finset J := Finset.univ.filter fun i => y i ≠ x i
  have hT : flip x T = y := by
    funext i
    cases h₁ : x i <;> cases h₂ : y i <;> simp [flip, T, h₁, h₂]
  let F : Finset (Finset J) := Finset.univ.filter fun S => p (flip x S)
  have hTF : T ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa only [hT] using hy⟩
  obtain ⟨S, hSF, hmin⟩ := F.exists_min_image (fun U => U.card) ⟨T, hTF⟩
  have hs : p (flip x S) := (Finset.mem_filter.mp hSF).2
  have shorter (i : J) (hi : i ∈ S) : ¬ p (flip (flip x S) {i}) := by
    have eqn : flip (flip x S) {i} = flip x (S.erase i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip, hi]
      · simp [flip, hj]
    rw [eqn]
    intro h
    have hm : S.card ≤ (S.erase i).card :=
      hmin (S.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Finset.card_erase_of_mem hi] at hm
    omega
  by_cases he : S = ∅
  · have emp : flip x (∅ : Finset J) = x := by
      funext i
      simp [flip]
    rw [he, emp] at hs
    exact (hx hs).elim
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have eqn : S = {i} := Finset.Subset.antisymm
      (fun j hj => Finset.mem_singleton.mpr (one _ hs j i (shorter j hj) (shorter i hi)))
      (Finset.singleton_subset_iff.mpr hi)
    exact ⟨i, by simpa only [eqn] using hs⟩

private theorem slice_charge {J : Type} [Fintype J]
    (p : (J → Bool) → Prop) (hit : ∃ z, p z)
    (one : ∀ z, p z → ∀ i j : J,
      ¬ p (flip z {i}) → ¬ p (flip z {j}) → i = j) :
    Fintype.card (J → Bool) ≤ ∑ x : J → Bool,
      (mark (p x) + mark (p x ∧ ∃ i : J, ¬ p (flip x {i}))) := by
  classical
  let cells (q : (J → Bool) → Prop) : Finset (J → Bool) := Finset.univ.filter q
  have memCells (q : (J → Bool) → Prop) (z : J → Bool) : z ∈ cells q ↔ q z := by
    simp [cells]
  let clean := cells fun x => ¬ p x
  let active := cells fun x => p x ∧ ∃ i : J, ¬ p (flip x {i})
  have neg (x : ↥clean) : ¬ p x.val := (memCells (fun z => ¬ p z) _).mp x.property
  let dir (x : ↥clean) : J := Classical.choose (adjacent_spoil p hit one x.val (neg x))
  have hd (x : ↥clean) : p (flip x.val {dir x}) :=
    Classical.choose_spec (adjacent_spoil p hit one x.val (neg x))
  have undo (x : J → Bool) (i : J) : flip (flip x {i}) {i} = x := by
    funext j
    by_cases h : j = i <;> simp [flip, h]
  let g (x : ↥clean) : ↥active :=
    ⟨flip x.val {dir x}, (memCells (fun z => p z ∧ ∃ i : J, ¬ p (flip z {i})) _).mpr
      ⟨hd x, dir x, by simpa only [undo] using neg x⟩⟩
  have inj : Function.Injective g := by
    intro x y e
    have ez : flip x.val {dir x} = flip y.val {dir y} :=
      congrArg (fun z : ↥active => z.val) e
    have nx : ¬ p (flip (flip x.val {dir x}) {dir x}) := by
      simpa only [undo] using neg x
    have ny : ¬ p (flip (flip x.val {dir x}) {dir y}) := by
      simpa only [ez, undo] using neg y
    have ei := one _ (hd x) (dir x) (dir y) nx ny
    apply Subtype.ext
    calc
      x.val = flip (flip x.val {dir x}) {dir x} := (undo _ _).symm
      _ = flip (flip y.val {dir y}) {dir y} := by rw [ez, ei]
      _ = y.val := undo _ _
  have hc : clean.card ≤ active.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj
  have count (q : (J → Bool) → Prop) :
      (cells q).card = ∑ x : J → Bool, mark (q x) := by
    calc
      _ = ∑ _x ∈ cells q, (1 : ℕ) := by simp
      _ = _ := by simp only [cells, Finset.sum_filter, mark]
  have cc : (∑ x : J → Bool, mark (¬ p x)) ≤
      ∑ x : J → Bool, mark (p x ∧ ∃ i : J, ¬ p (flip x {i})) := by
    calc
      _ = clean.card := (count (fun z => ¬ p z)).symm
      _ ≤ active.card := hc
      _ = _ := count (fun z => p z ∧ ∃ i : J, ¬ p (flip z {i}))
  have unitCost (x : J → Bool) : mark (p x) + mark (¬ p x) = 1 := by
    by_cases h : p x <;> simp [mark, h]
  calc
    Fintype.card (J → Bool) =
        ∑ x : J → Bool, (mark (p x) + mark (¬ p x)) := by simp [unitCost]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      exact Nat.add_le_add_left cc _

theorem exterior_corner_budget {J E : Type} [Fintype J] [Fintype E]
    (v : ℕ) (spoil : Bool → E → (J → Bool) → Prop) (corner : (J → Bool) → Bool)
    (somewhere : ∀ k, ∃ t x, spoil t k x)
    (one : ∀ t k x, spoil t k x → ∀ i j : J,
      ¬ spoil t k (flip x {i}) → ¬ spoil t k (flip x {j}) → i = j)
    (sheetCap : ∀ t x,
      (∑ k : E, if spoil t k x then (1 : ℕ) else 0) +
        (if corner x = true then 1 else 2) ≤ v)
    (cornerCap : ∀ x, corner x = true →
      (∑ k : E, if (∃ t, spoil t k x ∧ ∃ i : J, ¬ spoil t k (flip x {i}))
        then (1 : ℕ) else 0) ≤ v) :
    Fintype.card E ≤ max (4 * v - 8) (3 * v - 2) := by
  classical
  choose side witness hit using somewhere
  let p (k : E) (x : J → Bool) := spoil (side k) k x
  let a (k : E) (x : J → Bool) := p k x ∧ ∃ i : J, ¬ p k (flip x {i})
  have col (k : E) : Fintype.card (J → Bool) ≤
      ∑ x : J → Bool, (mark (p k x) + mark (a k x)) :=
    slice_charge (p k) ⟨witness k, hit k⟩ (one (side k) k)
  have row (x : J → Bool) :
      (∑ k : E, (mark (p k x) + mark (a k x))) ≤ max (4 * v - 8) (3 * v - 2) := by
    rw [Finset.sum_add_distrib]
    have both : (∑ k : E, mark (p k x)) ≤
        (∑ k : E, mark (spoil false k x)) + ∑ k : E, mark (spoil true k x) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      cases e : side k <;> simp only [p, e] <;> omega
    have cf : (∑ k : E, mark (spoil false k x)) +
        (if corner x = true then 1 else 2) ≤ v := sheetCap false x
    have ct : (∑ k : E, mark (spoil true k x)) +
        (if corner x = true then 1 else 2) ≤ v := sheetCap true x
    cases e : corner x with
    | false =>
      have aa : (∑ k : E, mark (a k x)) ≤ ∑ k : E, mark (p k x) :=
        Finset.sum_le_sum fun k _ => mark_mono (fun h : a k x => h.1)
      simp [e] at cf ct
      refine le_trans ?_ (Nat.le_max_left _ _)
      omega
    | true =>
      have aa : (∑ k : E, mark (a k x)) ≤
          ∑ k : E, mark (∃ t, spoil t k x ∧ ∃ i : J, ¬ spoil t k (flip x {i})) :=
        Finset.sum_le_sum fun k _ => mark_mono (fun h : a k x => ⟨side k, h⟩)
      have ac : (∑ k : E, mark (a k x)) ≤ v := by
        apply aa.trans
        refine le_trans ?_ (cornerCap x e)
        apply Finset.sum_le_sum
        intro k _
        by_cases h : ∃ t, spoil t k x ∧ ∃ i : J, ¬ spoil t k (flip x {i}) <;>
          simp [mark, h]
      simp [e] at cf ct
      refine le_trans ?_ (Nat.le_max_right _ _)
      omega
  have constSum {α : Type} [Fintype α] (b : ℕ) :
      (∑ _i : α, b) = Fintype.card α * b := by simp
  have H : Fintype.card E * Fintype.card (J → Bool) ≤
      ∑ k : E, ∑ x : J → Bool, (mark (p k x) + mark (a k x)) := by
    calc
      _ = ∑ _k : E, Fintype.card (J → Bool) := (constSum (α := E) _).symm
      _ ≤ _ := Finset.sum_le_sum fun k _ => col k
  rw [Finset.sum_comm] at H
  have H' : Fintype.card E * Fintype.card (J → Bool) ≤
      Fintype.card (J → Bool) * max (4 * v - 8) (3 * v - 2) := by
    calc
      _ ≤ ∑ x : J → Bool, ∑ k : E, (mark (p k x) + mark (a k x)) := H
      _ ≤ ∑ _x : J → Bool, max (4 * v - 8) (3 * v - 2) :=
        Finset.sum_le_sum fun x _ => row x
      _ = _ := constSum (α := J → Bool) _
  rw [Nat.mul_comm (Fintype.card (J → Bool)) (max _ _)] at H'
  by_contra! h
  have pos : 0 < Fintype.card (J → Bool) := Fintype.card_pos
  exact (not_lt_of_ge H') (Nat.mul_lt_mul_of_pos_right h pos)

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
  by_cases h : i = j
  · subst j; rfl
  funext k
  by_cases hk : k = i
  · subst k; simp [tap, flip, h]
  · by_cases hj : k = j
    · subst k; simp [tap, flip, Ne.symm h]
    · simp [tap, flip, hk, hj]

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
      refine le_trans ?_ (A.trans (hi _ (sx t x)))
      apply Nat.add_le_add
      · apply Finset.sum_le_sum
        intro k _
        by_cases h : p t k x <;> simp [h]
      · simp [hc, opp t]
    | true =>
      have A := count_directions f (X t x) e (fun k => p t k x) {u t}
        (fun k => by simp [eu k t])
        (by intro i h; obtain rfl := Finset.mem_singleton.mp h; simp [back, sx]) outside
      refine le_trans ?_ (A.trans (hi _ (sx t x)))
      apply Nat.add_le_add
      · apply Finset.sum_le_sum
        intro k _
        by_cases h : p t k x <;> simp [h]
      · simp [hc]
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
    by_cases h : q k
    · have h' : ∃ t, p t k x ∧ ∃ i : J, ¬ p t k (flip x {i}) := h
      simp only [if_pos h', if_pos h, le_refl]
    · have h' : ¬ ∃ t, p t k x ∧ ∃ i : J, ¬ p t k (flip x {i}) := h
      simp only [if_neg h', if_neg h, le_refl]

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

/-- A row is counted even if only a proper subset of it is still accepting. -/
theorem saturated_surviving_mass {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ 6)
    (x : I → Bool) (hx : f x = false) (u : Bool ↪ I)
    (hs : ∀ t, f (flip x {u t}) = true)
    (W : K → Finset I) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (cap : ∀ i, (∑ k : K, if i ∈ W k then w k else 0) ≤ 1)
    (live : ∀ k, ∃ A ⊆ W k, f (flip x A) = true) :
    (∑ k : K, w k) ≤ 10 := by
  classical
  obtain ⟨E, size, cover⟩ := sixteen_direction_cover f lo hi x hx u hs
  have number (k : K) : 2 ≤ 2 * mark (u false ∈ W k) + 2 * mark (u true ∈ W k) +
      ∑ i ∈ E, mark (i ∈ W k) := by
    obtain ⟨A, sub, hit⟩ := live k
    rcases cover A hit with ⟨t, ht⟩ | he
    · have hm := sub ht
      cases t
      · have : mark (u false ∈ W k) = 1 := by simp [mark, hm]
        omega
      · have : mark (u true ∈ W k) = 1 := by simp [mark, hm]
        omega
    · have hsub : A ∩ E ⊆ W k ∩ E := by
        intro i hi'
        exact Finset.mem_inter.mpr ⟨sub (Finset.mem_inter.mp hi').1, (Finset.mem_inter.mp hi').2⟩
      have hh := he.trans (Finset.card_le_card hsub)
      have eqf : E.filter (fun i => i ∈ W k) = W k ∩ E := by
        ext i
        simp [and_comm]
      have ec : (∑ i ∈ E, mark (i ∈ W k)) = (W k ∩ E).card := by
        calc
          _ = ∑ _i ∈ E.filter (fun i => i ∈ W k), (1 : ℕ) := by
            rw [Finset.sum_filter] <;> apply Finset.sum_congr rfl <;>
              intro i _ <;> by_cases h : i ∈ W k <;> simp [mark, h]
          _ = _ := by rw [eqf]; simp
      omega
  let c (i : I) (k : K) : ℝ := (mark (i ∈ W k) : ℝ) * w k
  have load (i : I) : (∑ k : K, c i k) ≤ 1 := by
    refine le_trans ?_ (cap i)
    apply Finset.sum_le_sum
    intro k _
    by_cases h : i ∈ W k <;> simp [c, mark, h]
  have row (k : K) : 2 * w k ≤
      2 * c (u false) k + 2 * c (u true) k + ∑ i ∈ E, c i k := by
    have hn : (2 : ℝ) ≤ 2 * (mark (u false ∈ W k) : ℝ) +
        2 * (mark (u true ∈ W k) : ℝ) + ∑ i ∈ E, (mark (i ∈ W k) : ℝ) := by
      exact_mod_cast number k
    simpa only [add_mul, mul_assoc, Finset.sum_mul, c] using
      mul_le_mul_of_nonneg_right hn (hw k)
  have exterior : (∑ k : K, ∑ i ∈ E, c i k) ≤ 16 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i ∈ E, (1 : ℝ) := Finset.sum_le_sum fun i _ => load i
      _ = (E.card : ℝ) := by simp
      _ ≤ 16 := by exact_mod_cast size
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => row k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  linarith only [H, exterior, load (u false), load (u true)]

theorem disjoint_survivors_le_ten {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ 6)
    (x : I → Bool) (hx : f x = false) (u : Bool ↪ I)
    (hs : ∀ t, f (flip x {u t}) = true)
    (W : K → Finset I) (hd : Pairwise fun a b => Disjoint (W a) (W b))
    (live : ∀ k, ∃ A ⊆ W k, f (flip x A) = true) :
    Fintype.card K ≤ 10 := by
  classical
  have cap (i : I) : (∑ k : K, if i ∈ W k then (1 : ℝ) else 0) ≤ 1 := by
    let S := Finset.univ.filter fun k : K => i ∈ W k
    have small : S.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      by_contra ne
      exact Finset.disjoint_left.mp (hd ne) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    calc
      _ = ∑ _k ∈ S, (1 : ℝ) := by
        simp only [S, Finset.sum_filter]
      _ = (S.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast small
  have hh : (Fintype.card K : ℝ) ≤ 10 := by
    simpa using saturated_surviving_mass f lo hi x hx u hs W (fun _ => (1 : ℝ))
      (fun _ => zero_le_one) cap live
  exact_mod_cast hh

theorem saturated_blockSensitivityAt_le_ten {I : Type} [Fintype I]
    (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ 6)
    (x : I → Bool) (hx : f x = false) (u : Bool ↪ I)
    (hs : ∀ t, f (flip x {u t}) = true) :
    blockSensitivityAt f x ≤ 10 := by
  classical
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro B _
  split
  next h =>
    have hd : Pairwise fun a b : ↥B => Disjoint a.val b.val := by
      intro a b hab
      exact h.1 _ a.property _ b.property (fun eqn => hab (Subtype.ext eqn))
    have live (a : ↥B) : ∃ A ⊆ a.val, f (flip x A) = true := by
      refine ⟨a.val, Finset.Subset.rfl, bool_yes ?_⟩
      simpa only [hx] using (h.2 a.val a.property).2
    simpa only [Fintype.card_coe] using
      disjoint_survivors_le_ten f lo hi x hx u hs (fun a : ↥B => a.val) hd live
  next => exact Nat.zero_le _

/-- At a shift where the original singleton and the mate of a pair both accept,
at least three of the thirteen original rows have lost every accepting subset. -/
theorem three_dead_rows {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ 6)
    (x : I → Bool) (hx : f x = false) (u : Bool ↪ I)
    (hs : ∀ t, f (flip x {u t}) = true)
    (W : Fin 13 → Finset I) (hd : Pairwise fun a b => Disjoint (W a) (W b)) :
    ∃ D : Finset (Fin 13), 3 ≤ D.card ∧ ∀ k ∈ D, ∀ A ⊆ W k, f (flip x A) = false := by
  classical
  let L := Finset.univ.filter fun k : Fin 13 => ∃ A ⊆ W k, f (flip x A) = true
  have live (k : ↥L) : ∃ A ⊆ W k.val, f (flip x A) = true :=
    (Finset.mem_filter.mp k.property).2
  have small : L.card ≤ 10 := by
    simpa only [Fintype.card_coe] using
      disjoint_survivors_le_ten f lo hi x hx u hs (fun k : ↥L => W k.val)
        (fun {a b} h => hd (fun e => h (Subtype.ext e))) live
  refine ⟨Finset.univ \ L, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have sz : (Finset.univ : Finset (Fin 13)).card = 13 := by simp
    omega
  · intro k hk A ha
    by_contra hn
    have mem : k ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, ha, bool_yes hn⟩
    exact (Finset.mem_sdiff.mp hk).2 mem

end SaturatedCorner
```
