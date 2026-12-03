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

namespace PairBoundary

noncomputable section

variable {I : Type} [Fintype I]

private abbrev step (y : I → Bool) (i : I) := flip y {i}

@[simp] private theorem back (y : I → Bool) (i : I) :
    step (step y i) i = y := by
  classical
  funext l
  by_cases h : l = i <;> simp [step, flip, h]

private theorem commute (y : I → Bool) (i j : I) :
    step (step y i) j = step (step y j) i := by
  classical
  by_cases e : i = j
  · subst j
    rfl
  funext l
  by_cases h : l = i
  · subst l
    simp [step, flip, e]
  by_cases g : l = j
  · subst l
    simp [step, flip, Ne.symm e]
  · simp [step, flip, h, g]

private theorem boolOpp {a b : Bool} (h : a ≠ b) : (!b) = a := by
  cases a <;> cases b <;> simp_all

private def face (x : I → Bool) (S : Finset I) : Finset (I → Bool) :=
  Finset.univ.filter fun y => ∀ i ∈ S, y i = x i

private theorem mem_face {x y : I → Bool} {S : Finset I} :
    y ∈ face x S ↔ ∀ i ∈ S, y i = x i := by
  classical
  simp [face]

private theorem step_mem {x y : I → Bool} {S : Finset I} {j : I}
    (hy : y ∈ face x S) (hj : j ∉ S) : step y j ∈ face x S := by
  classical
  apply mem_face.mpr
  intro i hi
  have ne : i ≠ j := fun e => hj (e ▸ hi)
  simpa [step, flip, ne] using mem_face.mp hy i hi

private def cert (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset I) :=
  ∀ y ∈ face x S, f y = f x

private def act (f : (I → Bool) → Bool) (x : I → Bool) (i : I) (y : I → Bool) :=
  f (step y i) ≠ f x

private def mark (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset I)
    (i : I) (y : I → Bool) :=
  act f x i y ∧ ∃ j, j ∉ S ∧ ¬ act f x i (step y j)

private theorem third {f : (I → Bool) → Bool} {z : I → Bool} {i j l : I}
    (hc : sensitivityAt f z ≤ 2) (hne : i ≠ j)
    (hi : f (step z i) ≠ f z) (hj : f (step z j) ≠ f z)
    (hl : f (step z l) ≠ f z) : l = i ∨ l = j := by
  classical
  by_cases e : l = i
  · exact Or.inl e
  by_cases g : l = j
  · exact Or.inr g
  have low : 3 ≤ sensitivityAt f z := by
    calc
      3 = ({i, j, l} : Finset I).card := by
        have h₁ : i ∉ ({j, l} : Finset I) := by simp [hne, Ne.symm e]
        have h₂ : j ∉ ({l} : Finset I) := by simpa only [Finset.mem_singleton] using Ne.symm g
        rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
          Finset.card_singleton]
      _ ≤ sensitivityAt f z := by
        unfold sensitivityAt
        apply Finset.card_le_card
        intro a ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
  omega

private theorem dead_dirs {f : (I → Bool) → Bool} {x y : I → Bool}
    {S : Finset I} {i j l : I} (flat : cert f x S)
    (opp : ∀ z, f z ≠ f x → sensitivityAt f z ≤ 2)
    (hi : i ∈ S) (hy : y ∈ face x S) (ha : act f x i y)
    (hj : j ∉ S) (hd : ¬ act f x i (step y j))
    (hl : ¬ act f x i (step y l)) : l = i ∨ l = j := by
  classical
  have sens (t : I) (ht : ¬ act f x i (step y t)) :
      f (step (step y i) t) ≠ f (step y i) := by
    have hv : f (step (step y t) i) = f x := by simpa [act] using ht
    rw [commute y i t, hv]
    exact Ne.symm ha
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  apply third (opp _ ha) hij ?_ (sens j hd) (sens l hl)
  rw [back, flat y hy]
  exact Ne.symm ha

private def diff (z y : I → Bool) : Finset I :=
  Finset.univ.filter fun i => z i ≠ y i

private theorem diff_drop {z y : I → Bool} {j : I} (h : z j ≠ y j) :
    diff (step z j) y = (diff z y).erase j := by
  classical
  ext l
  by_cases e : l = j
  · subst l
    simp [diff, step, flip, boolOpp h.symm]
  · simp [diff, step, flip, e]

private theorem nearby {f : (I → Bool) → Bool} {x y : I → Bool} {S : Finset I}
    {i : I} (flat : cert f x S)
    (opp : ∀ z, f z ≠ f x → sensitivityAt f z ≤ 2) (hi : i ∈ S)
    (live : ∃ z ∈ face x S, act f x i z) (hy : y ∈ face x S)
    (hoff : ¬ act f x i y) : ∃ j, j ∉ S ∧ act f x i (step y j) := by
  classical
  let T := (face x S).filter (act f x i)
  have hT : T.Nonempty := by
    obtain ⟨z, hz, ha⟩ := live
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, ha⟩⟩
  obtain ⟨z, hz, hmin⟩ := T.exists_min_image (fun z => (diff z y).card) hT
  have hzQ : z ∈ face x S := (Finset.mem_filter.mp hz).1
  have hza : act f x i z := (Finset.mem_filter.mp hz).2
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ y j := by
    by_contra! he
    exact hoff (funext he ▸ hza)
  have out (l : I) (hl : z l ≠ y l) : l ∉ S := fun hm =>
    hl ((mem_face.mp hzQ l hm).trans (mem_face.mp hy l hm).symm)
  have off (l : I) (hl : z l ≠ y l) : ¬ act f x i (step z l) := by
    intro ha
    have hm : step z l ∈ T :=
      Finset.mem_filter.mpr ⟨step_mem hzQ (out l hl), ha⟩
    have lt : (diff (step z l) y).card < (diff z y).card := by
      rw [diff_drop hl]
      apply Finset.card_erase_lt_of_mem
      simpa [diff] using hl
    exact (not_lt_of_ge (hmin _ hm)) lt
  have one (l : I) (hl : z l ≠ y l) : l = j :=
    (dead_dirs flat opp hi hzQ hza (out j hj) (off j hj) (off l hl)).resolve_left
      (fun he => out l hl (he.symm ▸ hi))
  have he : step y j = z := by
    funext l
    by_cases e : l = j
    · subst l
      simpa [step, flip] using boolOpp hj
    · have hh : z l = y l := by
        by_contra hn
        exact e (one l hn)
      simpa [step, flip, e] using hh.symm
  exact ⟨j, out j hj, he ▸ hza⟩

private theorem row_charge {f : (I → Bool) → Bool} {x : I → Bool} {S : Finset I}
    {i : I} (flat : cert f x S)
    (opp : ∀ z, f z ≠ f x → sensitivityAt f z ≤ 2) (hi : i ∈ S)
    (live : ∃ z ∈ face x S, act f x i z) :
    ((face x S).filter (fun y => ¬ act f x i y)).card ≤
      ((face x S).filter (mark f x S i)).card := by
  classical
  let D := (face x S).filter fun y => ¬ act f x i y
  have ex (y : I → Bool) (hy : y ∈ D) : ∃ j, j ∉ S ∧ act f x i (step y j) :=
    nearby flat opp hi live (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
  let d (y : I → Bool) : I := if h : y ∈ D then Classical.choose (ex y h) else i
  have ds (y : I → Bool) (hy : y ∈ D) : d y ∉ S ∧ act f x i (step y (d y)) := by
    simpa only [d, dif_pos hy] using Classical.choose_spec (ex y hy)
  change D.card ≤ _
  apply Finset.card_le_card_of_injOn (fun y => step y (d y))
  · intro y hy
    obtain ⟨hyQ, hyoff⟩ := Finset.mem_filter.mp hy
    have hd := ds y hy
    refine Finset.mem_filter.mpr ⟨step_mem hyQ hd.1, hd.2, d y, hd.1, ?_⟩
    rw [back]
    exact hyoff
  · intro a ha b hb he
    change step a (d a) = step b (d b) at he
    have hQ := step_mem (Finset.mem_filter.mp ha).1 (ds a ha).1
    have da : ¬ act f x i (step (step a (d a)) (d a)) := by
      rw [back]
      exact (Finset.mem_filter.mp ha).2
    have db : ¬ act f x i (step (step a (d a)) (d b)) := by
      rw [he, back]
      exact (Finset.mem_filter.mp hb).2
    have eq : d b = d a :=
      (dead_dirs flat opp hi hQ (ds a ha).2 (ds a ha).1 da db).resolve_left
        (fun e => (ds b hb).1 (e.symm ▸ hi))
    calc
      a = step (step a (d a)) (d a) := (back _ _).symm
      _ = step (step b (d b)) (d b) := by rw [he, eq]
      _ = b := back _ _

private theorem indicator {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0 := by
  calc
    (s.filter p).card = ∑ _a ∈ s.filter p, (1 : ℕ) := by simp
    _ = _ := by rw [Finset.sum_filter]

private theorem partition_count {α : Type} (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  classical
  rw [indicator s p, indicator s (fun a => ¬ p a), ← Finset.sum_add_distrib]
  calc
    _ = ∑ _a ∈ s, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : p a <;> simp [h]
    _ = _ := by simp

private theorem transpose_count {α β : Type} (s : Finset α) (t : Finset β)
    (p : α → β → Prop) :
    (∑ i ∈ s, (t.filter (p i)).card) =
      ∑ y ∈ t, (s.filter (fun i => p i y)).card := by
  classical
  simp_rw [indicator]
  exact Finset.sum_comm

private theorem cert_bound {f : (I → Bool) → Bool} {x : I → Bool} {S : Finset I}
    {k : ℕ} (flat : cert f x S) (same : ∀ z, f z = f x → sensitivityAt f z ≤ k)
    (opp : ∀ z, f z ≠ f x → sensitivityAt f z ≤ 2)
    (live : ∀ i ∈ S, ∃ z ∈ face x S, act f x i z) :
    S.card ≤ k + (k - 1) := by
  classical
  by_cases small : S.card ≤ k
  · omega
  have ac (y : I → Bool) (hy : y ∈ face x S) :
      (S.filter (fun i => act f x i y)).card ≤ k := by
    apply le_trans _ (same y (flat y hy))
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [flat y hy]
    exact (Finset.mem_filter.mp hi).2
  have mc (y : I → Bool) (hy : y ∈ face x S) :
      (S.filter (fun i => mark f x S i y)).card ≤ k - 1 := by
    obtain ⟨l, hlS, hlOff⟩ : ∃ l ∈ S, ¬ act f x l y := by
      by_contra! hall
      apply small
      apply le_trans _ (ac y hy)
      apply Finset.card_le_card
      exact fun i hi => Finset.mem_filter.mpr ⟨hi, hall i hi⟩
    obtain ⟨j, hj, hjAct⟩ := nearby flat opp hlS (live l hlS) hy hlOff
    have hv : f (step y l) = f x := by simpa [act] using hlOff
    let K := S.filter fun i => mark f x S i y
    have jout : j ∉ K := fun h => hj (Finset.mem_filter.mp h).1
    have count : (insert j K).card ≤ sensitivityAt f (step y l) := by
      unfold sensitivityAt
      apply Finset.card_le_card
      intro a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change f (step (step y l) a) ≠ f (step y l)
      rcases Finset.mem_insert.mp ha with e | hm
      · subst a
        rw [commute y l j, hv]
        exact hjAct
      · obtain ⟨haS, ham⟩ := Finset.mem_filter.mp hm
        obtain ⟨haa, t, ht, htOff⟩ := ham
        rw [hv]
        change act f x a (step y l)
        by_contra hn
        rcases dead_dirs flat opp haS hy haa ht htOff hn with h | h
        · exact hlOff (h.symm ▸ haa)
        · exact ht (h ▸ hlS)
    have hcount : K.card + 1 ≤ sensitivityAt f (step y l) := by
      simpa [jout] using count
    have hcap := same _ hv
    change K.card ≤ k - 1
    omega
  have row (i : I) (hi : i ∈ S) :
      (face x S).card ≤ ((face x S).filter (act f x i)).card +
        ((face x S).filter (mark f x S i)).card := by
    calc
      _ = ((face x S).filter (act f x i)).card +
          ((face x S).filter (fun y => ¬ act f x i y)).card :=
        (partition_count _ _).symm
      _ ≤ _ := Nat.add_le_add_left (row_charge flat opp hi (live i hi)) _
  have tot : S.card * (face x S).card ≤ (k + (k - 1)) * (face x S).card := by
    calc
      _ = ∑ _i ∈ S, (face x S).card := by simp
      _ ≤ ∑ i ∈ S, (((face x S).filter (act f x i)).card +
          ((face x S).filter (mark f x S i)).card) := Finset.sum_le_sum row
      _ = (∑ y ∈ face x S, (S.filter (fun i => act f x i y)).card) +
          ∑ y ∈ face x S, (S.filter (fun i => mark f x S i y)).card := by
        rw [Finset.sum_add_distrib, transpose_count S (face x S) (act f x),
          transpose_count S (face x S) (mark f x S)]
      _ ≤ (∑ _y ∈ face x S, k) + ∑ _y ∈ face x S, (k - 1) :=
        Nat.add_le_add (Finset.sum_le_sum ac) (Finset.sum_le_sum mc)
      _ = _ := by simp [Nat.add_mul, Nat.mul_comm]
  have pos : 0 < (face x S).card :=
    Finset.card_pos.mpr ⟨x, mem_face.mpr (fun _ _ => rfl)⟩
  by_contra! h
  exact (not_lt_of_ge tot) (Nat.mul_lt_mul_of_pos_right h pos)

theorem certificate_of_opposite_sensitivity_le_two
    (f : (I → Bool) → Bool) (x : I → Bool) (k : ℕ)
    (same : ∀ z, f z = f x → sensitivityAt f z ≤ k)
    (opp : ∀ z, f z ≠ f x → sensitivityAt f z ≤ 2) :
    ∃ S : Finset I, S.card ≤ k + (k - 1) ∧
      ∀ y : I → Bool, (∀ i ∈ S, y i = x i) → f y = f x := by
  classical
  let T := (Finset.univ : Finset (Finset I)).filter (cert f x)
  have full : cert f x Finset.univ := by
    intro y hy
    exact congrArg f (funext fun j => mem_face.mp hy j (Finset.mem_univ _))
  have hT : T.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, full⟩⟩
  obtain ⟨S, hS, hmin⟩ := T.exists_min_image Finset.card hT
  have flat : cert f x S := (Finset.mem_filter.mp hS).2
  refine ⟨S, cert_bound flat same opp ?_, fun y hy => flat y (mem_face.mpr hy)⟩
  intro i hi
  obtain ⟨z, hz, hzoff⟩ : ∃ z ∈ face x (S.erase i), f z ≠ f x := by
    by_contra! hn
    have hm : S.erase i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    exact (not_lt_of_ge (hmin _ hm)) (Finset.card_erase_lt_of_mem hi)
  have hzbit : z i ≠ x i := by
    intro he
    apply hzoff
    apply flat
    apply mem_face.mpr
    intro l hl
    by_cases e : l = i
    · simpa [e] using he
    · exact mem_face.mp hz l (Finset.mem_erase.mpr ⟨e, hl⟩)
  have rep : step z i ∈ face x S := by
    apply mem_face.mpr
    intro l hl
    by_cases e : l = i
    · subst l
      simpa [step, flip] using boolOpp hzbit.symm
    · simpa [step, flip, e] using mem_face.mp hz l (Finset.mem_erase.mpr ⟨e, hl⟩)
  exact ⟨step z i, rep, by simpa [act] using hzoff⟩

end
end PairBoundary

theorem fractional_le_three_of_sensitivity_le_two
    {I J : Type} [Fintype I] [Fintype J] (f : (I → Bool) → Bool) (x : I → Bool)
    (hs : sensitivity f ≤ 2) (B : J → Finset I) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hB : ∀ j, f (flip x (B j)) ≠ f x)
    (hload : ∀ i, (∑ j : J, if i ∈ B j then w j else 0) ≤ 1) :
    (∑ j, w j) ≤ 3 := by
  classical
  have loc (z : I → Bool) : sensitivityAt f z ≤ 2 := by
    calc
      sensitivityAt f z ≤ sensitivity f := Finset.le_sup (Finset.mem_univ z)
      _ ≤ 2 := hs
  obtain ⟨S, hS, hc⟩ := PairBoundary.certificate_of_opposite_sensitivity_le_two
    f x 2 (fun z _ => loc z) (fun z _ => loc z)
  have hits (j : J) : ∃ i ∈ S, i ∈ B j := by
    by_contra! hn
    apply hB j
    apply hc
    intro i hi
    simp [flip, hn i hi]
  have pay (j : J) : w j ≤ ∑ i ∈ S, if i ∈ B j then w j else 0 := by
    obtain ⟨i, hi, hb⟩ := hits j
    have hn (a : I) (_ : a ∈ S) : 0 ≤ (if a ∈ B j then w j else 0) := by
      by_cases h : a ∈ B j <;> simp [h, hw j]
    simpa only [if_pos hb] using Finset.single_le_sum hn hi
  calc
    (∑ j, w j) ≤ ∑ j, ∑ i ∈ S, if i ∈ B j then w j else 0 :=
      Finset.sum_le_sum fun j _ => pay j
    _ = ∑ i ∈ S, ∑ j, if i ∈ B j then w j else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => hload i
    _ = (S.card : ℝ) := by simp
    _ ≤ 3 := by exact_mod_cast (show S.card ≤ 3 from hS)



end Problem
