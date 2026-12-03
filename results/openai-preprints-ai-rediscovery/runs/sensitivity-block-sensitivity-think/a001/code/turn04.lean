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

open scoped Classical BigOperators

private theorem fq_noThree {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 2) (x : I → Bool) (a b c : I)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f x = f (flip x {a}) ∨ f x = f (flip x {b}) ∨ f x = f (flip x {c}) := by
  classical
  by_cases ha : f x = f (flip x {a})
  · exact Or.inl ha
  by_cases hb : f x = f (flip x {b})
  · exact Or.inr (Or.inl hb)
  by_cases hc : f x = f (flip x {c})
  · exact Or.inr (Or.inr hc)
  let S := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hsub : ({a,b,c} : Finset I) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hb⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hc⟩
  have hcard : ({a,b,c} : Finset I).card ≤ 2 :=
    (Finset.card_le_card hsub).trans
      ((show sensitivityAt f x ≤ sensitivity f from Finset.le_sup (Finset.mem_univ x)).trans hs)
  simp [hab, hac, hbc] at hcard

private def fqCap (v a b c d e : Bool) : Prop :=
  (v = a ∨ v = b ∨ v = c) ∧ (v = a ∨ v = b ∨ v = d) ∧
  (v = a ∨ v = b ∨ v = e) ∧ (v = a ∨ v = c ∨ v = d) ∧
  (v = a ∨ v = c ∨ v = e) ∧ (v = a ∨ v = d ∨ v = e) ∧
  (v = b ∨ v = c ∨ v = d) ∧ (v = b ∨ v = c ∨ v = e) ∧
  (v = b ∨ v = d ∨ v = e) ∧ (v = c ∨ v = d ∨ v = e)

private theorem fq_capAt {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 2) (p : Fin 4 ↪ I) (j : I) (hj : ∀ k, p k ≠ j)
    (x : I → Bool) :
    fqCap (f x) (f (flip x {p 0})) (f (flip x {p 1})) (f (flip x {p 2}))
      (f (flip x {p 3})) (f (flip x {j})) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply fq_noThree f hs <;> first | exact p.injective.ne (by decide) | exact hj _

private def fqPins (g : Bool → Bool → Bool → Bool → Bool) : Prop :=
  g false false true false = g false false false false ∧
  g false false false true = g false false false false ∧
  g false false true true ≠ g false false false false ∧
  ((g true false false false = g false false false false ∧
    g false true false false = g false false false false ∧
    g true true false false ≠ g false false false false) ∨
   (g true false false false ≠ g false false false false ∧
    g false true false false ≠ g false false false false))

private theorem fq_forall (P : Bool → Prop) :
    (∀ b, P b) ↔ P false ∧ P true :=
  ⟨fun h => ⟨h false, h true⟩, fun h b => by cases b <;> first | exact h.1 | exact h.2⟩

private theorem fq_parallel (F : Bool → Bool → Bool → Bool → Bool → Bool)
    (hp : fqPins (fun a b c d => F a b c d false))
    (hc : ∀ a b c d t, fqCap (F a b c d t) (F (!a) b c d t) (F a (!b) c d t)
      (F a b (!c) d t) (F a b c (!d) t) (F a b c d (!t))) :
    ∀ a b c d, F a b c d true = F a b c d false := by
  unfold fqPins at hp
  simp only [fq_forall, fqCap, Bool.not_true, Bool.not_false] at hc ⊢
  bv_decide

private noncomputable def fqSw {I : Type} (i : I) (b : Bool) (x : I → Bool) : I → Bool :=
  if b then flip x {i} else x

private theorem fq_comm {I : Type} (x : I → Bool) (i j : I) :
    flip (flip x {i}) {j} = flip (flip x {j}) {i} := by
  funext k
  simp only [flip, Finset.mem_singleton]
  split_ifs <;> rfl

private theorem fq_push {I : Type} (i : I) (b : Bool) (x : I → Bool) (j : I) :
    fqSw i b (flip x {j}) = flip (fqSw i b x) {j} := by
  cases b with
  | false => rfl
  | true => exact fq_comm x j i

private theorem fq_not {I : Type} (i : I) (b : Bool) (x : I → Bool) :
    fqSw i (!b) x = flip (fqSw i b x) {i} := by
  cases b with
  | false => rfl
  | true =>
    funext k
    by_cases h : k = i <;> simp [fqSw, flip, h]

private noncomputable def fqV {I : Type} (p : Fin 4 ↪ I) (x : I → Bool)
    (a b c d : Bool) : I → Bool :=
  fqSw (p 3) d (fqSw (p 2) c (fqSw (p 1) b (fqSw (p 0) a x)))

private noncomputable def fqTable {I : Type} (f : (I → Bool) → Bool)
    (p : Fin 4 ↪ I) (x : I → Bool) (a b c d : Bool) := f (fqV p x a b c d)

private theorem fq_step {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 2) (p : Fin 4 ↪ I) (x : I → Bool)
    (hp : fqPins (fqTable f p x)) (j : I) (hj : ∀ k, p k ≠ j) :
    fqTable f p (flip x {j}) = fqTable f p x := by
  let F (a b c d t : Bool) := f (fqSw j t (fqV p x a b c d))
  have hc (a b c d t : Bool) : fqCap (F a b c d t) (F (!a) b c d t)
      (F a (!b) c d t) (F a b (!c) d t) (F a b c (!d) t) (F a b c d (!t)) := by
    simp only [F, fqV, fq_not, fq_push]
    exact fq_capAt f hs p j hj _
  funext a b c d
  simp only [fqTable, fqV, fq_push]
  exact fq_parallel F hp hc a b c d

private theorem fq_insert {I : Type} (x : I → Bool) (B : Finset I) (i : I)
    (hi : i ∉ B) : flip x (insert i B) = flip (flip x B) {i} := by
  funext k
  by_cases h : k = i
  · subst k
    simp [flip, hi]
  · simp [flip, h]

private theorem fq_off {I : Type} (i : I) (b : Bool) (x : I → Bool) (j : I)
    (hj : j ≠ i) : fqSw i b x j = x j := by
  cases b <;> simp [fqSw, flip, hj]

private theorem fq_on {I : Type} (i : I) (b : Bool) (x : I → Bool) :
    fqSw i b x i = (if b then !(x i) else x i) := by
  cases b <;> simp [fqSw, flip]

private theorem fq_rigid {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 2)
    (x : I → Bool) (p : Fin 4 ↪ I)
    (h2 : f (flip x {p 2}) = f x) (h3 : f (flip x {p 3}) = f x)
    (h23 : f (flip x {p 2, p 3}) ≠ f x)
    (h01 : (f (flip x {p 0}) = f x ∧ f (flip x {p 1}) = f x ∧
        f (flip x {p 0, p 1}) ≠ f x) ∨
      (f (flip x {p 0}) ≠ f x ∧ f (flip x {p 1}) ≠ f x)) :
    ∀ y z : I → Bool, (∀ k, y (p k) = z (p k)) → f y = f z := by
  classical
  have pair (i j : I) (h : i ≠ j) :
      flip (flip x {i}) {j} = flip x {i,j} := by
    funext k
    by_cases he : k = j
    · subst k
      simp [flip, Ne.symm h]
    · simp [flip, he]
  have pins : fqPins (fqTable f p x) := by
    refine ⟨h2, h3, ?_, ?_⟩
    · change f (flip (flip x {p 2}) {p 3}) ≠ f x
      rwa [pair _ _ (p.injective.ne (by decide))]
    · rcases h01 with ⟨ha,hb,hab⟩ | ⟨ha,hb⟩
      · refine Or.inl ⟨ha,hb,?_⟩
        change f (flip (flip x {p 0}) {p 1}) ≠ f x
        rwa [pair _ _ (p.injective.ne (by decide))]
      · exact Or.inr ⟨ha,hb⟩
  have liftTail : ∀ B : Finset I, (∀ k, p k ∉ B) →
      fqTable f p (flip x B) = fqTable f p x := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      intro _
      have h : flip x (∅ : Finset I) = x := by funext i; simp [flip]
      rw [h]
    | @insert j B hj ih =>
      intro h
      have hB : ∀ k, p k ∉ B := fun k hk => h k (Finset.mem_insert_of_mem hk)
      have hJ : ∀ k, p k ≠ j := by
        intro k he
        exact h k (he ▸ Finset.mem_insert_self j B)
      have hT := ih hB
      have hP : fqPins (fqTable f p (flip x B)) := by rwa [hT]
      rw [fq_insert x B j hj, fq_step f hs p _ hP j hJ, hT]
  let tail (y : I → Bool) := Finset.univ.filter fun i =>
    (∀ k, p k ≠ i) ∧ x i ≠ y i
  let bit (y : I → Bool) (k : Fin 4) : Bool := x (p k) != y (p k)
  have pick (a b : Bool) : (if a != b then !a else a) = b := by
    cases a <;> cases b <;> rfl
  have htail (y : I → Bool) (k : Fin 4) : p k ∉ tail y :=
    fun h => ((Finset.mem_filter.mp h).2.1 k) rfl
  have rep (y : I → Bool) :
      fqV p (flip x (tail y)) (bit y 0) (bit y 1) (bit y 2) (bit y 3) = y := by
    funext i
    by_cases hm : ∃ k, p k = i
    · obtain ⟨k, rfl⟩ := hm
      have hg (l : Fin 4) : flip x (tail y) (p l) = x (p l) := by
        simp [flip, htail]
      have off (l m : Fin 4) (b : Bool) (u : I → Bool) (hm : m ≠ l) :
          fqSw (p l) b u (p m) = u (p m) := fq_off _ _ _ _ (p.injective.ne hm)
      fin_cases k <;>
        simp (disch := decide) only [fqV, off, fq_on, hg] <;> exact pick _ _
    · have he (k : Fin 4) : p k ≠ i := fun h => hm ⟨k,h⟩
      have he' (k : Fin 4) : i ≠ p k := Ne.symm (he k)
      simp (disch := apply he') only [fqV, fq_off]
      cases hx : x i <;> cases hy : y i <;> simp [tail, flip, he, hx, hy]
  have evalFace (y : I → Bool) :
      f y = fqTable f p x (bit y 0) (bit y 1) (bit y 2) (bit y 3) := by
    calc
      f y = fqTable f p (flip x (tail y)) (bit y 0) (bit y 1) (bit y 2) (bit y 3) :=
        congrArg f (rep y).symm
      _ = _ := by rw [liftTail _ (htail y)]
  intro y z hyz
  have he : bit y = bit z := by
    funext k
    simp only [bit, hyz k]
  rw [evalFace y, evalFace z, he]

theorem two_disjoint_minimal_pairs_force_four_junta {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 2)
    (x : I → Bool) (p : Fin 4 ↪ I)
    (h1 : ∀ k, f (flip x {p k}) = f x)
    (h01 : f (flip x {p 0, p 1}) ≠ f x)
    (h23 : f (flip x {p 2, p 3}) ≠ f x) :
    ∀ y z : I → Bool, (∀ k, y (p k) = z (p k)) → f y = f z :=
  fq_rigid f hs x p (h1 2) (h1 3) h23 (Or.inl ⟨h1 0,h1 1,h01⟩)

private theorem fq_juntaCert {I : Type} (f : (I → Bool) → Bool)
    (x : I → Bool) (p : Fin 4 ↪ I)
    (hj : ∀ y z : I → Bool, (∀ k, y (p k) = z (p k)) → f y = f z)
    (h3 : f (flip x {p 3}) = f x) :
    ∃ C : Finset I, C.card ≤ 3 ∧ ∀ B : Finset I, Disjoint B C → f (flip x B) = f x := by
  classical
  let C := ((Finset.univ : Finset (Fin 4)).erase 3).map p
  refine ⟨C, by simp [C, Finset.card_erase_of_mem], ?_⟩
  intro B hd
  have free (k : Fin 4) (hk : k ≠ 3) : p k ∉ B := by
    intro h
    exact Finset.disjoint_left.mp hd h (Finset.mem_map.mpr
      ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
  by_cases hm : p 3 ∈ B
  · refine (hj _ (flip x {p 3}) ?_).trans h3
    intro k
    by_cases hk : k = 3
    · subst k
      simp [flip, hm]
    · simp [flip, free k hk, p.injective.ne hk]
  · apply hj
    intro k
    by_cases hk : k = 3
    · subst k
      simp [flip, hm]
    · simp [flip, free k hk]

private theorem fq_findPair {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 2) (x : I → Bool) (S : Finset I)
    (hesc : ∃ B : Finset I, Disjoint B S ∧ f (flip x B) ≠ f x)
    (hmiss : ∀ i ∉ S, f (flip x {i}) = f x) :
    ∃ a b : I, a ∉ S ∧ b ∉ S ∧ a ≠ b ∧ f (flip x {a,b}) ≠ f x := by
  classical
  let Q (n : ℕ) := ∃ B : Finset I, Disjoint B S ∧ f (flip x B) ≠ f x ∧ B.card = n
  obtain ⟨B₀,hd₀,hf₀⟩ := hesc
  have hex : ∃ n, Q n := ⟨_, B₀, hd₀, hf₀, rfl⟩
  obtain ⟨B,hd,hf,hcard⟩ := Nat.find_spec hex
  have hn : B.Nonempty := by
    by_contra hu
    apply hf
    apply congrArg f
    funext i
    have hi : i ∉ B := fun h => hu ⟨i,h⟩
    simp [flip, hi]
  have hpos := Finset.card_pos.mpr hn
  have he (i : I) (hi : i ∈ B) : f (flip x (B.erase i)) = f x := by
    by_contra hc
    have hd' : Disjoint (B.erase i) S :=
      Finset.disjoint_left.mpr fun _ hj => Finset.disjoint_left.mp hd (Finset.mem_erase.mp hj).2
    have hq : Q (B.erase i).card := ⟨_, hd', hc, rfl⟩
    have hle : B.card ≤ (B.erase i).card := hcard.le.trans (Nat.find_min' hex hq)
    rw [Finset.card_erase_of_mem hi] at hle
    omega
  have hsub : B ⊆ Finset.univ.filter fun i => f (flip (flip x B) {i}) ≠ f (flip x B) := by
    intro i hi
    have hu : flip (flip x B) {i} = flip x (B.erase i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip, hi]
      · simp [flip, hj]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu, he i hi]; exact Ne.symm hf⟩
  have hle : B.card ≤ 2 := (Finset.card_le_card hsub).trans
    ((show sensitivityAt f (flip x B) ≤ sensitivity f from Finset.le_sup (Finset.mem_univ _)).trans hs)
  have hne : B.card ≠ 1 := by
    intro h
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
    have hm : i ∈ B := by simp [hi]
    rw [hi] at hf
    exact hf (hmiss i (Finset.disjoint_left.mp hd hm))
  have ht : B.card = 2 := by omega
  obtain ⟨a,b,hab,hh⟩ := Finset.card_eq_two.mp ht
  have ha : a ∈ B := by simp [hh]
  have hb : b ∈ B := by simp [hh]
  exact ⟨a,b,Finset.disjoint_left.mp hd ha,Finset.disjoint_left.mp hd hb,hab,hh ▸ hf⟩

private def fqFour {I : Type} (a b c d : I) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Fin 4 ↪ I where
  toFun := ![a,b,c,d]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hab h).elim | exact (hab h.symm).elim
      | exact (hac h).elim | exact (hac h.symm).elim
      | exact (had h).elim | exact (had h.symm).elim
      | exact (hbc h).elim | exact (hbc h.symm).elim
      | exact (hbd h).elim | exact (hbd h.symm).elim
      | exact (hcd h).elim | exact (hcd h.symm).elim

theorem sensitivity_two_certificate {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 2) (x : I → Bool) :
    ∃ C : Finset I, C.card ≤ 3 ∧ ∀ B : Finset I, Disjoint B C → f (flip x B) = f x := by
  classical
  by_contra hn
  have escape (C : Finset I) (hc : C.card ≤ 3) :
      ∃ B : Finset I, Disjoint B C ∧ f (flip x B) ≠ f x := by
    by_contra h
    apply hn
    refine ⟨C,hc,?_⟩
    intro B hB
    by_contra hbad
    exact h ⟨B,hB,hbad⟩
  let S := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hS : S.card ≤ 2 := (show sensitivityAt f x ≤ sensitivity f from
    Finset.le_sup (Finset.mem_univ _)).trans hs
  have miss (i : I) (hi : i ∉ S) : f (flip x {i}) = f x := by
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨c,d,hc,hd,hcd,hfcd⟩ := fq_findPair f hs x S (escape _ (by omega)) miss
  have close (a b : I) (hab : a ≠ b) (ha : a ≠ c ∧ a ≠ d) (hb : b ≠ c ∧ b ≠ d)
      (hh : (f (flip x {a}) = f x ∧ f (flip x {b}) = f x ∧ f (flip x {a,b}) ≠ f x) ∨
        (f (flip x {a}) ≠ f x ∧ f (flip x {b}) ≠ f x)) : False := by
    let p := fqFour a b c d hab ha.1 ha.2 hb.1 hb.2 hcd
    have hj := fq_rigid f hs x p (miss c hc) (miss d hd) hfcd hh
    exact hn (fq_juntaCert f x p hj (miss d hd))
  by_cases htwo : S.card = 2
  · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp htwo
    have ha : a ∈ S := by simp [he]
    have hb : b ∈ S := by simp [he]
    have diff (i : I) (hi : i ∈ S) : i ≠ c ∧ i ≠ d :=
      ⟨fun h => hc (h ▸ hi), fun h => hd (h ▸ hi)⟩
    exact close a b hab (diff a ha) (diff b hb)
      (Or.inr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩)
  · let U := insert c (insert d S)
    have hu : U.card ≤ 3 := by
      have he : U.card = S.card + 1 + 1 := by simp [U, hcd, hc, hd]
      omega
    have hSU : S ⊆ U := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    have missU (i : I) (hi : i ∉ U) := miss i (fun h => hi (hSU h))
    obtain ⟨a,b,ha,hb,hab,hfab⟩ := fq_findPair f hs x U (escape U hu) missU
    have diff (i : I) (hi : i ∉ U) : i ≠ c ∧ i ≠ d := by
      constructor
      · rintro rfl
        exact hi (Finset.mem_insert_self _ _)
      · rintro rfl
        exact hi (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact close a b hab (diff a ha) (diff b hb) (Or.inl ⟨missU a ha, missU b hb, hfab⟩)

theorem sensitivity_two_congestion_le_three {I L : Type} [Fintype I] [Fintype L]
    (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 2) (x : I → Bool)
    (A : L → Finset I) (hA : ∀ a, f (flip x (A a)) ≠ f x) (d : ℕ)
    (hd : ∀ i, (Finset.univ.filter fun a => i ∈ A a).card ≤ d) :
    Fintype.card L ≤ 3 * d := by
  classical
  obtain ⟨C,hsize,hC⟩ := sensitivity_two_certificate f hs x
  let T (i : I) := Finset.univ.filter fun a => i ∈ A a
  have cover : (Finset.univ : Finset L) ⊆ C.biUnion T := by
    intro a _
    have hex : ∃ i ∈ C, i ∈ A a := by
      by_contra h
      exact hA a (hC (A a) (Finset.disjoint_left.mpr fun i hi hi' => h ⟨i,hi',hi⟩))
    obtain ⟨i,hi,ha⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  calc
    Fintype.card L = (Finset.univ : Finset L).card := by simp
    _ ≤ (C.biUnion T).card := Finset.card_le_card cover
    _ ≤ ∑ i ∈ C, (T i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ C, d := Finset.sum_le_sum fun i _ => hd i
    _ = C.card * d := by simp
    _ ≤ 3 * d := Nat.mul_le_mul_right _ hsize



end Problem
