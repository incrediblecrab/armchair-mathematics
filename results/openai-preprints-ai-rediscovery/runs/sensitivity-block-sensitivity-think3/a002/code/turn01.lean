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

-- library carried over from sensitivity-block-sensitivity-v3-r1

-- from e01/library/l00
abbrev S2Star := ℕ × ℕ × ℕ × ℕ

def s2Edge (v w : ℕ) : Bool :=
  [1, 2, 4, 8, 16, 32].contains (v ^^^ w)

def s2Star (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  decide (v < 64) && s2Edge v a && s2Edge v b && s2Edge v c &&
    (a != b) && (a != c) && (b != c)

def s2Agree (f : ℕ → Bool) (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  (f v == f a) || (f v == f b) || (f v == f c)

private def s2Core : List S2Star := [
  (3,2,1,7), (3,2,1,11), (3,2,1,19), (3,2,1,35),
  (6,7,14,38), (6,4,2,22), (10,11,14,42), (10,8,2,26),
  (12,13,8,4), (12,14,8,4), (12,8,4,28), (12,8,4,44),
  (14,10,6,30), (14,10,6,46), (16,18,20,48), (17,16,21,1),
  (17,19,25,49), (18,19,22,50), (18,19,26,50), (18,16,22,2),
  (20,21,28,52), (20,22,16,4), (20,22,28,52), (21,23,29,53),
  (23,19,31,7), (24,26,16,8), (25,27,29,57), (27,31,19,11),
  (28,29,24,20), (30,31,26,22), (36,37,44,52), (36,38,32,4),
  (37,39,33,45), (39,35,47,7), (45,44,47,13), (46,47,42,38),
  (48,49,32,16), (48,50,32,16), (48,52,32,16), (49,53,57,33)
]

theorem s2_noThreePairs (f : ℕ → Bool)
    (hs : ∀ p : S2Star, s2Star p = true → s2Agree f p = true)
    (hp : f 3 = true ∧ f 12 = true ∧ f 48 = true ∧
          f 1 = false ∧ f 2 = false ∧ f 4 = false ∧
          f 8 = false ∧ f 16 = false ∧ f 32 = false) : False := by
  have valid : s2Core.all s2Star = true := by decide
  have cover : s2Core.all (s2Agree f) = true := by
    exact List.all_eq_true.mpr fun p hp' => hs p (List.all_eq_true.mp valid p hp')
  clear hs valid
  simp only [s2Core, List.all_cons, List.all_nil, s2Agree] at cover
  bv_decide

-- from e02/library/l00
namespace Problem

noncomputable def orbitQueryCell {I : Type} [Fintype I]
    (x : I → Bool) (T : Finset I) (c : Bool) :
    Finset ((I → Bool) → Bool) := by
  classical
  exact Finset.univ.filter fun g =>
    g x = c ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x

theorem orbitQuery_cutoff {I : Type} [Fintype I]
    (s : ℕ) (w : ((I → Bool) → Bool) → ℝ)
    (hw : ∀ g, 0 ≤ w g)
    (budget : ∀ (x : I → Bool) (T : Finset I), T.card = s → ∀ c : Bool,
      (∑ g ∈ orbitQueryCell x T c,
        w g * ((sensitivityAt g x : ℝ) - (s : ℝ))) ≤ 0) :
    ∀ f, 0 < w f → sensitivity f ≤ s := by
  classical
  intro f hf
  unfold sensitivity
  apply Finset.sup_le
  intro x _
  by_contra! hbad
  let U : Finset I := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hsize : s ≤ U.card := by
    change s ≤ sensitivityAt f x
    exact hbad.le
  obtain ⟨T, hTU, hcard⟩ := Finset.exists_subset_card_eq hsize
  have mem_cell (g : (I → Bool) → Bool) :
      g ∈ orbitQueryCell x T (f x) ↔
        g x = f x ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x := by
    simp only [orbitQueryCell, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfc : f ∈ orbitQueryCell x T (f x) := by
    refine (mem_cell f).mpr ⟨rfl, ?_⟩
    intro i hi
    have hu : i ∈ U := hTU hi
    exact (Finset.mem_filter.mp hu).2
  have hmin (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      s ≤ sensitivityAt g x := by
    rw [← hcard]
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_cell g).mp hg).2 i hi⟩
  have hnon (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      0 ≤ w g * ((sensitivityAt g x : ℝ) - (s : ℝ)) := by
    apply mul_nonneg (hw g) (sub_nonneg.mpr ?_)
    exact_mod_cast hmin g hg
  have hpos : 0 < w f * ((sensitivityAt f x : ℝ) - (s : ℝ)) := by
    apply mul_pos hf (sub_pos.mpr ?_)
    exact_mod_cast hbad
  exact (not_lt_of_ge (budget x T hcard (f x)))
    (lt_of_lt_of_le hpos (Finset.single_le_sum hnon hfc))

end Problem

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



end Problem
