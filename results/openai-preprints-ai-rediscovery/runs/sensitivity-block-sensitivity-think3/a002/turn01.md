```lean
namespace ExitShadow

open scoped Classical BigOperators

variable {I : Type} [Fintype I]

noncomputable def changes (x a : I → Bool) : Finset I :=
  Finset.univ.filter fun i => x i ≠ a i

noncomputable def exits (A : Finset (I → Bool)) (a : I → Bool) : Finset I :=
  Finset.univ.filter fun i => flip a {i} ∉ A

noncomputable def shadow (p : (I → Bool) → (I → Bool))
    (T : Finset (I → Bool)) : Finset (I → Bool) :=
  T.biUnion fun y => (changes y (p y)).image fun i => flip y {i}

private theorem back (x : I → Bool) (i : I) :
    flip (flip x {i}) {i} = x := by
  classical
  funext j
  by_cases h : j = i <;> simp [flip, h]

private theorem hit (x a : I → Bool) (i : I) (hi : i ∈ changes x a) :
    flip x {i} i = a i := by
  classical
  have hn : x i ≠ a i := (Finset.mem_filter.mp hi).2
  have he : (!(x i)) = a i := by
    cases hx : x i <;> cases ha : a i <;> simp_all
  simpa [flip] using he

private theorem closer (x a : I → Bool) (i : I) (hi : i ∈ changes x a) :
    (changes (flip x {i}) a).card + 1 = (changes x a).card := by
  classical
  have he := hit x a i hi
  have hd : changes (flip x {i}) a = (changes x a).erase i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [changes, he]
    · simp [changes, flip, hj]
  rw [hd]
  exact Finset.card_erase_add_one hi

private theorem transfer (x a : I → Bool) (i : I) :
    changes x (flip a {i}) = changes (flip x {i}) a := by
  classical
  ext j
  by_cases hj : j = i
  · subst j
    cases hx : x i <;> cases ha : a i <;> simp [changes, flip, hx, ha]
  · simp [changes, flip, hj]

private theorem unused_exit {A : Finset (I → Bool)}
    {p : (I → Bool) → (I → Bool)}
    (hp : ∀ x, p x ∈ A ∧ ∀ a ∈ A, (changes x (p x)).card ≤ (changes x a).card)
    {y : I → Bool} {i : I} (hi : i ∈ changes y (p y)) :
    i ∈ exits A (p (flip y {i})) \ changes (flip y {i}) (p (flip y {i})) ∧
      p y i = p (flip y {i}) i := by
  classical
  let x := flip y {i}
  have hy : flip x {i} = y := back y i
  have hs := closer y (p y) i hi
  change (changes x (p y)).card + 1 = (changes y (p y)).card at hs
  have hm := (hp x).2 (p y) (hp y).1
  have hlt : (changes x (p x)).card < (changes y (p y)).card := by omega
  have hn : i ∉ changes x (p x) := by
    intro h
    have hd := closer x (p x) i h
    rw [hy] at hd
    have hb := (hp y).2 (p x) (hp x).1
    omega
  have hout : flip (p x) {i} ∉ A := by
    intro h
    have hb := (hp y).2 _ h
    rw [transfer] at hb
    exact (not_le_of_gt hlt) hb
  have he : x i = p x i := by
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩, hn⟩,
    (hit y (p y) i hi).symm.trans he⟩

private abbrev Flag (I : Type) := Sigma (fun _ : I → Bool => I)

/-- Choose any nearest point `p x` of `A` for each `x`. Each displacement
direction at `y ∈ T` charges an unused exit at the nearest point of its
parent `x`, preserving both the coordinate and its bit value. No `(x,i)` is
charged twice. In particular, with at most two exits, a distance-two point
has two parents and each distance-one parent can receive at most one charge. -/
theorem weighted_shadow_bound (A T : Finset (I → Bool))
    (p : (I → Bool) → (I → Bool))
    (hp : ∀ x, p x ∈ A ∧ ∀ a ∈ A, (changes x (p x)).card ≤ (changes x a).card)
    (w : I → Bool → ℝ) (hw : ∀ i b, 0 ≤ w i b) :
    (∑ y ∈ T, ∑ i ∈ changes y (p y), w i (p y i)) ≤
      ∑ x ∈ shadow p T, ∑ i ∈ exits A (p x) \ changes x (p x), w i (p x i) := by
  classical
  let F : Finset (Flag I) := T.sigma fun y => changes y (p y)
  let G : Finset (Flag I) :=
    (shadow p T).sigma fun x => exits A (p x) \ changes x (p x)
  let rev (e : Flag I) : Flag I := ⟨flip e.1 {e.2}, e.2⟩
  have inv (e : Flag I) : rev (rev e) = e := by
    obtain ⟨y, i⟩ := e
    simp [rev, back]
  let emb : Flag I ↪ Flag I :=
    ⟨rev, fun a b h => by simpa only [inv] using congrArg rev h⟩
  have lands {e : Flag I} (he : e ∈ F) : emb e ∈ G := by
    obtain ⟨y, i⟩ := e
    have hm : y ∈ T ∧ i ∈ changes y (p y) := Finset.mem_sigma.mp he
    have hs : flip y {i} ∈ shadow p T :=
      Finset.mem_biUnion.mpr ⟨y, hm.1, Finset.mem_image.mpr ⟨i, hm.2, rfl⟩⟩
    exact Finset.mem_sigma.mpr ⟨hs, (unused_exit hp hm.2).1⟩
  have hsub : F.map emb ⊆ G := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
    exact lands hd
  let wt (e : Flag I) : ℝ := w e.2 (p e.1 e.2)
  have hmass : (∑ e ∈ F, wt e) = ∑ e ∈ F.map emb, wt e := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨y, i⟩ := e
    have hi : i ∈ changes y (p y) := (Finset.mem_sigma.mp he).2
    exact congrArg (w i) (unused_exit hp hi).2
  have hbound : (∑ e ∈ F, wt e) ≤ ∑ e ∈ G, wt e :=
    hmass.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun e _ _ => hw e.2 (p e.1 e.2)))
  first
  | simpa only [F, G, Finset.sum_sigma, wt] using hbound
  | simpa only [F, G, Finset.sum_sigma', wt] using hbound

end ExitShadow
```
