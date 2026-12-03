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


private theorem cut_flip_empty {I : Type} (x : I → Bool) : flip x ∅ = x := by
  classical
  funext i
  simp [flip]

private theorem undo_inside {I : Type} (x : I → Bool) (B : Finset I)
    {i : I} (hi : i ∈ B) : flip (flip x B) {i} = flip x (B.erase i) := by
  classical
  funext j
  by_cases hj : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, Finset.mem_erase, hj]

private theorem narrow_block {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (B : Finset I) (h : f (flip x B) ≠ f x) :
    ∃ A ⊆ B, A.Nonempty ∧ f (flip x A) ≠ f x ∧ A.card ≤ sensitivity f := by
  classical
  revert h
  refine Finset.strongInductionOn B ?_
  intro B ih h
  by_cases hs : ∃ i ∈ B, f (flip x (B.erase i)) ≠ f x
  · obtain ⟨i, hi, he⟩ := hs
    obtain ⟨A, hA, hn, hf, hc⟩ := ih (B.erase i) (Finset.erase_ssubset hi) he
    exact ⟨A, hA.trans (Finset.erase_subset _ _), hn, hf, hc⟩
  · refine ⟨B, Finset.Subset.rfl, ?_, h, ?_⟩
    · apply Finset.nonempty_iff_ne_empty.mpr
      rintro rfl
      exact h (congrArg f (cut_flip_empty x))
    · calc
        B.card ≤ sensitivityAt f (flip x B) := by
          apply Finset.card_le_card
          intro i hi
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [undo_inside x B hi]
          have he : f (flip x (B.erase i)) = f x := by
            by_contra hn
            exact hs ⟨i, hi, hn⟩
          rw [he]
          exact h.symm
        _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

private noncomputable def wireInput {I J : Type} (p : I → Option J)
    (x : I → Bool) (y : J → Bool) : I → Bool := fun a =>
  match p a with
  | none => x a
  | some b => if y b then !(x a) else x a

private theorem wire_sensitivityAt {I J : Type} [Fintype I] [Fintype J]
    (p : I → Option J) (hp : ∀ a b j, p a = some j → p b = some j → a = b)
    (x : I → Bool) (f : (I → Bool) → Bool) (label : Bool → Bool) (y : J → Bool) :
    sensitivityAt (fun z => label (f (wireInput p x z))) y ≤
      sensitivityAt f (wireInput p x y) := by
  classical
  let S := Finset.univ.filter fun j => label (f (wireInput p x (flip y {j}))) ≠
    label (f (wireInput p x y))
  let T := Finset.univ.filter fun i => f (flip (wireInput p x y) {i}) ≠ f (wireInput p x y)
  change S.card ≤ T.card
  calc
    S.card = (S.image some).card :=
      (Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)).symm
    _ ≤ (T.image p).card := by
      apply Finset.card_le_card
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hn : f (wireInput p x (flip y {j})) ≠ f (wireInput p x y) :=
        fun he => (Finset.mem_filter.mp hj).2 (congrArg label he)
      have ha (a : I) : wireInput p x (flip y {j}) a =
          if p a = some j then !(wireInput p x y a) else wireInput p x y a := by
        cases hv : p a with
        | none => simp [wireInput, hv]
        | some b =>
          by_cases hb : b = j
          · subst b
            cases hy : y j <;> simp [wireInput, hv, flip, hy]
          · simp [wireInput, hv, flip, hb]
      by_cases hx : ∃ i, p i = some j
      · obtain ⟨i, hi⟩ := hx
        have he : wireInput p x (flip y {j}) = flip (wireInput p x y) {i} := by
          funext a
          rw [ha]
          by_cases h : a = i
          · subst a; simp [hi, flip]
          · have hp' : p a ≠ some j := fun h' => h (hp a i j h' hi)
            simp [hp', flip, h]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, he ▸ hn⟩, hi⟩
      · exact False.elim (hn (congrArg f (funext fun a => by
          rw [ha, if_neg (fun h => hx ⟨a, h⟩)])))
    _ ≤ T.card := Finset.card_image_le

private theorem wire_le {I J : Type} [Fintype I] [Fintype J]
    (p : I → Option J) (hp : ∀ a b j, p a = some j → p b = some j → a = b)
    (x : I → Bool) (f : (I → Bool) → Bool) (label : Bool → Bool) :
    sensitivity (fun z => label (f (wireInput p x z))) ≤ sensitivity f := by
  apply Finset.sup_le
  intro z _
  exact (wire_sensitivityAt p hp x f label z).trans
    (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _))

private theorem extract_rows {I : Type} [Fintype I] {m k : ℕ}
    (f : (I → Bool) → Bool) (hk : sensitivity f ≤ k) (hm : m ≤ blockSensitivity f) :
    ∃ (x : I → Bool) (A : Fin m → Finset I),
      (∀ r t, r ≠ t → Disjoint (A r) (A t)) ∧
      (∀ r, f (flip x (A r)) ≠ f x) ∧ (∀ r, (A r).card ≤ k) := by
  classical
  let valid (bs : Finset (Finset I)) (x : I → Bool) :=
    (∀ A ∈ bs, ∀ B ∈ bs, A ≠ B → Disjoint A B) ∧
    (∀ B ∈ bs, B.Nonempty ∧ f (flip x B) ≠ f x)
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (blockSensitivityAt f)
  change m ≤ Finset.univ.sup (blockSensitivityAt f) at hm
  rw [hx] at hm
  obtain ⟨bs, _, hbs⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun bs => if valid bs x then bs.card else 0)
  change m ≤ Finset.univ.sup (fun bs => if valid bs x then bs.card else 0) at hm
  rw [hbs] at hm
  by_cases hv : valid bs x
  · rw [if_pos hv] at hm
    let e : Fin m ↪ ↥bs := (Fin.castLEEmb (show m ≤ Fintype.card ↥bs by simpa using hm)).trans
      (Fintype.equivFin ↥bs).symm.toEmbedding
    let B (r : Fin m) : Finset I := (e r).val
    have hd (r t : Fin m) (h : r ≠ t) : Disjoint (B r) (B t) :=
      hv.1 _ (e r).property _ (e t).property (fun he => h (e.injective (Subtype.ext he)))
    choose A hsub hn hs hw using fun r => narrow_block f x (B r) (hv.2 _ (e r).property).2
    exact ⟨x, A, fun r t h => (hd r t h).mono (hsub r) (hsub t), hs, fun r => (hw r).trans hk⟩
  · rw [if_neg hv] at hm
    have he : m = 0 := by omega
    subst m
    exact ⟨x, fun r => Fin.elim0 r, fun r => Fin.elim0 r,
      fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩

def cutRow (m k : ℕ) (r : Fin m) : Finset (Fin m × Fin k) :=
  Finset.univ.filter (fun j => j.1 = r)

private theorem to_grid {I : Type} [Fintype I] {m k : ℕ}
    (f : (I → Bool) → Bool) (hk : sensitivity f ≤ k) (hm : m ≤ blockSensitivity f) :
    ∃ g : ((Fin m × Fin k) → Bool) → Bool,
      sensitivity g ≤ k ∧ g (fun _ => false) = false ∧
      ∀ r, g (flip (fun _ => false) (cutRow m k r)) = true := by
  classical
  obtain ⟨x, A, hd, hs, hw⟩ := extract_rows f hk hm
  let slot (r : Fin m) : ↥(A r) ↪ Fin k :=
    (Fintype.equivFin ↥(A r)).toEmbedding.trans
      (Fin.castLEEmb (by simpa using hw r))
  let p (a : I) : Option (Fin m × Fin k) :=
    if h : ∃ r, a ∈ A r then some (h.choose, slot h.choose ⟨a, h.choose_spec⟩) else none
  have decode {a : I} {j : Fin m × Fin k} (h : p a = some j) :
      ∃ ha : a ∈ A j.1, slot j.1 ⟨a, ha⟩ = j.2 := by
    dsimp only [p] at h
    split at h
    next ht =>
      cases h
      exact ⟨ht.choose_spec, rfl⟩
    next => contradiction
  have hp (a b : I) (j : Fin m × Fin k) (ha : p a = some j) (hb : p b = some j) : a = b := by
    obtain ⟨ha', ea⟩ := decode ha
    obtain ⟨hb', eb⟩ := decode hb
    exact congrArg Subtype.val ((slot j.1).injective (ea.trans eb.symm))
  let label (b : Bool) := b != f x
  refine ⟨fun z => label (f (wireInput p x z)), (wire_le p hp x f label).trans hk, ?_, ?_⟩
  · have he : wireInput p x (fun _ => false) = x := by
      funext a
      cases h : p a <;> simp [wireInput, h]
    simp [he, label]
  · intro r
    have he : wireInput p x (flip (fun _ => false) (cutRow m k r)) = flip x (A r) := by
      funext a
      cases h : p a with
      | none =>
        have hn : a ∉ A r := by
          intro ha
          have ht : ∃ t, a ∈ A t := ⟨r, ha⟩
          simp [p, ht] at h
        simp [wireInput, h, flip, hn]
      | some j =>
        obtain ⟨ha, _⟩ := decode h
        by_cases hj : j.1 = r
        · have hb : a ∈ A r := hj ▸ ha
          simp [wireInput, h, flip, cutRow, hj, hb]
        · have hb : a ∉ A r := Finset.disjoint_left.mp (hd _ _ hj) ha
          simp [wireInput, h, flip, cutRow, hj, hb]
    simpa [he, label] using hs r

private theorem cut_family_le {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (bs : Finset (Finset I))
    (hv : (∀ A ∈ bs, ∀ B ∈ bs, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ bs, B.Nonempty ∧ f (flip x B) ≠ f x)) :
    bs.card ≤ blockSensitivity f := by
  classical
  calc
    bs.card ≤ blockSensitivityAt f x := by
      unfold blockSensitivityAt
      refine le_trans ?_ (Finset.le_sup (b := bs) (Finset.mem_univ bs))
      rw [if_pos hv]
    _ ≤ blockSensitivity f := by
      unfold blockSensitivity
      exact Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ x)

set_option maxHeartbeats 2000000 in
theorem dimension_cutoff (k m : ℕ) :
    (∃ (n : ℕ) (f : (Fin n → Bool) → Bool), sensitivity f ≤ k ∧ m ≤ blockSensitivity f) ↔
    ∃ g : ((Fin m × Fin k) → Bool) → Bool, sensitivity g ≤ k ∧
      g (fun _ => false) = false ∧ ∀ r, g (flip (fun _ => false) (cutRow m k r)) = true := by
  classical
  constructor
  · rintro ⟨n, f, hk, hm⟩
    exact to_grid f hk hm
  rintro ⟨g, hg, hz, hr⟩
  let N := Fintype.card (Fin m × Fin k)
  let e : (Fin m × Fin k) ≃ Fin N := Fintype.equivFin _
  let p (j : Fin m × Fin k) := some (e j)
  let zero : (Fin m × Fin k) → Bool := fun _ => false
  let base : Fin N → Bool := fun _ => false
  let f (z : Fin N → Bool) := g (wireInput p zero z)
  have hw (z : Fin N → Bool) : wireInput p zero z = z ∘ e := by
    funext j
    cases h : z (e j) <;> simp [wireInput, zero, p, Function.comp_apply, h]
  refine ⟨N, f, (wire_le p (fun a b j ha hb => e.injective (Option.some.inj (ha.trans hb.symm)))
    zero g id).trans hg, ?_⟩
  let R (r : Fin m) := (cutRow m k r).map e.toEmbedding
  have memR (j : Fin m × Fin k) (r : Fin m) : e j ∈ R r ↔ j.1 = r := by
    simp [R, cutRow]
  have hs (r : Fin m) : f (flip base (R r)) ≠ f base := by
    have he : wireInput p zero (flip base (R r)) = flip zero (cutRow m k r) := by
      rw [hw]
      funext j
      simp [Function.comp_apply, flip, base, zero, memR, cutRow]
    have he0 : wireInput p zero base = zero := by rw [hw]; rfl
    change g (wireInput p zero (flip base (R r))) ≠ g (wireInput p zero base)
    rw [he, he0, hr r, hz]
    decide
  have hn (r : Fin m) : (R r).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    exact hs r (by rw [he, cut_flip_empty])
  have hd (r t : Fin m) (h : r ≠ t) : Disjoint (R r) (R t) := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    obtain ⟨j, rfl⟩ := e.surjective i
    exact h (((memR j r).mp hi).symm.trans ((memR j t).mp ht))
  have inj : Function.Injective R := by
    intro r t he
    by_contra h
    obtain ⟨i, hi⟩ := hn r
    exact Finset.disjoint_left.mp (hd r t h) hi (he ▸ hi)
  let bs := Finset.univ.image R
  have hv : (∀ A ∈ bs, ∀ B ∈ bs, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ bs, B.Nonempty ∧ f (flip base B) ≠ f base) := by
    constructor
    · intro A hA B hB h
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hB
      exact hd r t (fun he => h (congrArg R he))
    · intro B hB
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨hn r, hs r⟩
  calc
    m = bs.card := by
      change m = (Finset.univ.image R).card
      rw [Finset.card_image_of_injective _ inj, Finset.card_fin]
    _ ≤ blockSensitivity f := cut_family_le f base bs hv



end Problem
