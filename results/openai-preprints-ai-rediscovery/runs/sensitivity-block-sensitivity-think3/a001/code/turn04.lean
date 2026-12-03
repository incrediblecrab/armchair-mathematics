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

open scoped Classical

private noncomputable def cqFace {I : Type} [Fintype I]
    (x : I → Bool) (T : Finset I) : Finset (I → Bool) :=
  Finset.univ.filter fun y => ∀ i ∈ T, y i = x i

private theorem cqMem {I : Type} [Fintype I] {x y : I → Bool} {T : Finset I} :
    y ∈ cqFace x T ↔ ∀ i ∈ T, y i = x i := by
  simp [cqFace]

private theorem cqStay {I : Type} [Fintype I] {x y : I → Bool} {T D : Finset I}
    (hy : y ∈ cqFace x T) (hd : ∀ j ∈ D, j ∉ T) :
    flip y D ∈ cqFace x T := by
  apply cqMem.mpr
  intro j hj
  have hn : j ∉ D := fun h => hd j h hj
  simpa [flip, hn] using cqMem.mp hy j hj

private theorem cqStayOne {I : Type} [Fintype I] {x y : I → Bool} {T : Finset I}
    {j : I} (hy : y ∈ cqFace x T) (hj : j ∉ T) :
    flip y {j} ∈ cqFace x T := by
  apply cqStay hy
  intro a ha
  obtain rfl := Finset.mem_singleton.mp ha
  exact hj

private theorem cqNeg {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private theorem cqCancel {I : Type} (y : I → Bool) (i : I) :
    flip (flip y {i}) {i} = y := by
  funext a
  by_cases h : a = i <;> simp [flip, h]

private theorem cqComm {I : Type} (y : I → Bool) (i j : I) :
    flip (flip y {i}) {j} = flip (flip y {j}) {i} := by
  funext a
  simp only [flip, Finset.mem_singleton]
  split_ifs <;> rfl

private theorem cqErase {I : Type} (y : I → Bool) {B : Finset I} {i : I}
    (hi : i ∈ B) : flip (flip y B) {i} = flip y (B.erase i) := by
  funext a
  by_cases h : a = i
  · subst a
    simp [flip, hi]
  · simp [flip, h]

private theorem cqDominates {I : Type} [Fintype I] {x : I → Bool} {T : Finset I}
    {p : (I → Bool) → Prop} (hp : ∃ z ∈ cqFace x T, p z)
    (hu : ∀ z ∈ cqFace x T, p z →
      ∀ i, i ∉ T → ¬ p (flip z {i}) → ∀ j, j ∉ T → ¬ p (flip z {j}) → i = j)
    {y : I → Bool} (hy : y ∈ cqFace x T) (hn : ¬ p y) :
    ∃ j, j ∉ T ∧ p (flip y {j}) := by
  classical
  obtain ⟨z, hz, hpz⟩ := hp
  let D : Finset I := Finset.univ.filter fun i => y i ≠ z i
  have hd (j : I) (hj : j ∈ D) : j ∉ T := by
    intro ht
    exact (Finset.mem_filter.mp hj).2 ((cqMem.mp hy j ht).trans (cqMem.mp hz j ht).symm)
  have he : flip y D = z := by
    funext j
    by_cases h : y j = z j
    · simp [flip, D, h]
    · simpa [flip, D, h] using cqNeg h
  let V := D.powerset.filter fun B => p (flip y B)
  have hD : D ∈ V := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (fun _ h => h), by rwa [he]⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image V (fun B => B.card) ⟨D, hD⟩
  obtain ⟨hpow, hb⟩ := Finset.mem_filter.mp hB
  have hs : B ⊆ D := Finset.mem_powerset.mp hpow
  have hq : flip y B ∈ cqFace x T := cqStay hy fun j hj => hd j (hs hj)
  have exitDir (j : I) (hj : j ∈ B) : ¬ p (flip (flip y B) {j}) := by
    rw [cqErase y hj]
    intro h
    have hm := hmin (B.erase j) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hs), h⟩)
    exact (not_le_of_gt (Finset.card_erase_lt_of_mem hj)) hm
  have hne : B ≠ ∅ := by
    intro e
    have e0 : flip y (∅ : Finset I) = y := by funext a; simp [flip]
    have hb' : p (flip y B) := hb
    rw [e, e0] at hb'
    exact hn hb'
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have heq : B = {i} := by
    ext j
    simp only [Finset.mem_singleton]
    constructor
    · intro hj
      exact hu _ hq hb j (hd _ (hs hj)) (exitDir _ hj) i (hd _ (hs hi)) (exitDir _ hi)
    · rintro rfl
      exact hi
  exact ⟨i, hd _ (hs hi), by simpa only [heq] using hb⟩

private noncomputable def cqSel {α : Type} (S : Finset α) (p : α → Prop) : Finset α :=
  S.filter p

private theorem cqSelMem {α : Type} {S : Finset α} {p : α → Prop} {a : α} :
    a ∈ cqSel S p ↔ a ∈ S ∧ p a := by
  unfold cqSel
  exact Finset.mem_filter

private theorem cqCharge {I : Type} [Fintype I] {x : I → Bool} {T : Finset I}
    (p : (I → Bool) → Prop)
    (hu : ∀ z ∈ cqFace x T, p z →
      ∀ i, i ∉ T → ¬ p (flip z {i}) → ∀ j, j ∉ T → ¬ p (flip z {j}) → i = j)
    (hd : ∀ y ∈ cqFace x T, ¬ p y → ∃ j, j ∉ T ∧ p (flip y {j})) :
    (cqSel (cqFace x T) fun y => ¬ p y).card ≤
      (cqSel (cqFace x T) fun y => p y ∧ ∃ j, j ∉ T ∧ ¬ p (flip y {j})).card := by
  classical
  let U := cqSel (cqFace x T) fun y => ¬ p y
  let V := cqSel (cqFace x T) fun y => p y ∧ ∃ j, j ∉ T ∧ ¬ p (flip y {j})
  have hex (a : ↥U) : ∃ j, j ∉ T ∧ p (flip a.val {j}) :=
    hd _ (cqSelMem.mp a.property).1 (cqSelMem.mp a.property).2
  choose d hfree hactive using hex
  let φ (a : ↥U) := flip a.val {d a}
  have bad (a : ↥U) : ¬ p (flip (φ a) {d a}) := by
    simpa only [φ, cqCancel] using (cqSelMem.mp a.property).2
  have hv (a : ↥U) : φ a ∈ V := cqSelMem.mpr
    ⟨cqStayOne (cqSelMem.mp a.property).1 (hfree a),
      hactive a, d a, hfree a, bad a⟩
  let g : ↥U → ↥V := fun a => ⟨φ a, hv a⟩
  have hg : Function.Injective g := by
    intro a b hab
    have e : φ a = φ b := congrArg Subtype.val hab
    have ed : d a = d b := hu _ (cqSelMem.mp (hv a)).1 (hactive a)
      _ (hfree a) (bad a) _ (hfree b) (by rw [e]; exact bad b)
    apply Subtype.ext
    calc
      a.val = flip (φ a) {d a} := (cqCancel a.val (d a)).symm
      _ = flip (φ b) {d b} := by rw [e, ed]
      _ = b.val := cqCancel b.val (d b)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg

private theorem cqAt {I : Type} [Fintype I] (f : (I → Bool) → Bool) (y : I → Bool)
    (S : Finset I) (hs : ∀ i ∈ S, f (flip y {i}) ≠ f y) :
    S.card ≤ sensitivityAt f y := by
  unfold sensitivityAt
  exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs i hi⟩

private noncomputable def cqBit (p : Prop) : ℕ := if p then 1 else 0

private theorem cqCount {α : Type} (S : Finset α) (p : α → Prop) :
    (cqSel S p).card = ∑ a ∈ S, cqBit (p a) := by
  calc
    (cqSel S p).card = ∑ _a ∈ cqSel S p, (1 : ℕ) := by simp
    _ = _ := by simp only [cqSel, cqBit, Finset.sum_filter]

private theorem cqPartition {α : Type} (S : Finset α) (p : α → Prop) :
    (cqSel S p).card + (cqSel S fun a => ¬ p a).card = S.card := by
  rw [cqCount, cqCount, ← Finset.sum_add_distrib]
  trans ∑ _a ∈ S, (1 : ℕ)
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : p a <;> simp [cqBit, h]
  · simp

private theorem cqTranspose {α β : Type} (Q : Finset α) (T : Finset β)
    (p : α → β → Prop) :
    ∑ i ∈ T, (cqSel Q fun y => p y i).card = ∑ y ∈ Q, (cqSel T (p y)).card := by
  simp only [cqCount]
  rw [Finset.sum_comm]

theorem certificate_of_opposite_sensitivity_le_two {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (k : ℕ) (hk : 0 < k)
    (hbase : ∀ y, f y = f x → sensitivityAt f y ≤ k)
    (hopp : ∀ y, f y ≠ f x → sensitivityAt f y ≤ 2) :
    ∃ T : Finset I, T.card < 2 * k ∧
      ∀ y : I → Bool, (∀ i ∈ T, y i = x i) → f y = f x := by
  classical
  let good (T : Finset I) := ∀ y ∈ cqFace x T, f y = f x
  have hall : good Finset.univ := by
    intro y hy
    exact congrArg f (funext fun i => cqMem.mp hy i (Finset.mem_univ _))
  let C : Finset (Finset I) := Finset.univ.filter good
  have hall' : Finset.univ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image C (fun T => T.card) ⟨_, hall'⟩
  have mono : good T := (Finset.mem_filter.mp hT).2
  refine ⟨T, ?_, fun y hy => mono y (cqMem.mpr hy)⟩
  by_contra! hlarge
  let Q := cqFace x T
  let A (y : I → Bool) (i : I) := f (flip y {i}) ≠ f x
  let R (y : I → Bool) (i : I) := A y i ∧ ∃ j, j ∉ T ∧ ¬ A (flip y {j}) i
  have witness (i : I) (hi : i ∈ T) : ∃ y ∈ Q, A y i := by
    have hnot : ¬ good (T.erase i) := fun h =>
      (not_le_of_gt (Finset.card_erase_lt_of_mem hi))
        (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    change ¬ (∀ z ∈ cqFace x (T.erase i), f z = f x) at hnot
    push_neg at hnot
    obtain ⟨z, hz, hne⟩ := hnot
    have hzi : z i ≠ x i := by
      intro e
      apply hne
      apply mono z
      apply cqMem.mpr
      intro a ha
      by_cases h : a = i
      · simpa only [h] using e
      · exact cqMem.mp hz a (Finset.mem_erase.mpr ⟨h, ha⟩)
    refine ⟨flip z {i}, cqMem.mpr ?_, ?_⟩
    · intro a ha
      by_cases h : a = i
      · subst a
        simpa [flip] using cqNeg hzi
      · simpa [flip, h] using cqMem.mp hz a (Finset.mem_erase.mpr ⟨h, ha⟩)
    · simpa only [A, cqCancel] using hne
  have uniqueExit (y : I → Bool) (hy : y ∈ Q) (i : I) (hi : A y i)
      (j l : I) (hij : i ≠ j) (hil : i ≠ l)
      (ej : ¬ A (flip y {j}) i) (el : ¬ A (flip y {l}) i) : j = l := by
    by_contra hjl
    have out (r : I) (hr : ¬ A (flip y {r}) i) :
        f (flip (flip y {i}) {r}) ≠ f (flip y {i}) := by
      rw [cqComm y i r]
      intro e
      exact hr (fun e' => hi (e.symm.trans e'))
    have hb := cqAt f (flip y {i}) ({i, j, l} : Finset I) (by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · rw [cqCancel, mono y hy]
        exact Ne.symm hi
      · exact out _ ej
      · exact out _ el)
    have h3 : 3 ≤ sensitivityAt f (flip y {i}) := by simpa [hij, hil, hjl] using hb
    have h2 := hopp _ hi
    omega
  have uq (i : I) (hi : i ∈ T) (y : I → Bool) (hy : y ∈ Q) (ha : A y i)
      (j : I) (hj : j ∉ T) (ej : ¬ A (flip y {j}) i)
      (l : I) (hl : l ∉ T) (el : ¬ A (flip y {l}) i) : j = l :=
    uniqueExit y hy i ha j l (fun e => hj (e ▸ hi)) (fun e => hl (e ▸ hi)) ej el
  have dom (i : I) (hi : i ∈ T) (y : I → Bool) (hy : y ∈ Q) (hn : ¬ A y i) :
      ∃ j, j ∉ T ∧ A (flip y {j}) i :=
    cqDominates (p := fun z => A z i) (witness i hi) (uq i hi) hy hn
  have col (i : I) (hi : i ∈ T) :
      Q.card ≤ (cqSel Q fun y => A y i).card + (cqSel Q fun y => R y i).card := by
    calc
      Q.card = (cqSel Q fun y => A y i).card + (cqSel Q fun y => ¬ A y i).card :=
        (cqPartition Q (fun y => A y i)).symm
      _ ≤ _ := Nat.add_le_add_left (cqCharge (fun y => A y i) (uq i hi) (dom i hi)) _
  have active (y : I → Bool) (hy : y ∈ Q) : (cqSel T (A y)).card ≤ k := by
    apply le_trans (cqAt f y _ ?_) (hbase y (mono y hy))
    intro i hi
    rw [mono y hy]
    exact (cqSelMem.mp hi).2
  have rich (y : I → Bool) (hy : y ∈ Q) : (cqSel T (R y)).card ≤ k - 1 := by
    obtain ⟨i, hi, hn⟩ : ∃ i ∈ T, ¬ A y i := by
      by_contra! hh
      have hs : T ⊆ cqSel T (A y) := fun r hr => cqSelMem.mpr ⟨hr, hh r hr⟩
      have h := (Finset.card_le_card hs).trans (active y hy)
      omega
    obtain ⟨j, hj, haj⟩ := dom i hi y hy hn
    have hyi : f (flip y {i}) = f x := Classical.byContradiction hn
    let B := cqSel T (R y)
    have hb := cqAt f (flip y {i}) (insert j B) (by
      intro r hr
      rcases Finset.mem_insert.mp hr with e | hr
      · subst r
        rw [cqComm y i j, hyi]
        exact haj
      · obtain ⟨hrt, har, l, hl, hel⟩ := cqSelMem.mp hr
        have hri : r ≠ i := by rintro rfl; exact hn har
        have hrl : r ≠ l := fun e => hl (e ▸ hrt)
        rw [hyi]
        apply Classical.byContradiction
        intro e
        have he := uniqueExit y hy r har l i hrl hri hel e
        exact hl (by simpa only [he] using hi))
    have hjB : j ∉ B := fun h => hj (cqSelMem.mp h).1
    have hb' : B.card + 1 ≤ k := by simpa [hjB] using hb.trans (hbase _ hyi)
    change B.card ≤ k - 1
    omega
  have total : T.card * Q.card ≤ Q.card * (k + (k - 1)) := calc
    T.card * Q.card = ∑ _i ∈ T, Q.card := by simp
    _ ≤ ∑ i ∈ T, ((cqSel Q fun y => A y i).card + (cqSel Q fun y => R y i).card) :=
      Finset.sum_le_sum col
    _ = ∑ y ∈ Q, ((cqSel T (A y)).card + (cqSel T (R y)).card) := by
      rw [Finset.sum_add_distrib, cqTranspose Q T A, cqTranspose Q T R,
        Finset.sum_add_distrib]
    _ ≤ ∑ _y ∈ Q, (k + (k - 1)) :=
      Finset.sum_le_sum fun y hy => Nat.add_le_add (active y hy) (rich y hy)
    _ = _ := by simp
  have hq : 0 < Q.card := Finset.card_pos.mpr ⟨x, cqMem.mpr (fun _ _ => rfl)⟩
  rw [Nat.mul_comm T.card Q.card] at total
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (by omega : k + (k - 1) < T.card) hq)) total

private theorem cgMono {α : Type} {S U : Finset α} (h : U ⊆ S) (p : α → Prop) :
    (cqSel U p).card ≤ (cqSel S p).card := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hu, hp⟩ := cqSelMem.mp ha
  exact cqSelMem.mpr ⟨h hu, hp⟩

private theorem cgIncoming {α : Type} (U : Finset α) (hu : U.Nonempty)
    (e : α → α → Prop) (n : ℕ) (hout : ∀ a ∈ U, (cqSel U (e a)).card ≤ n) :
    ∃ a ∈ U, (cqSel U fun b => e b a).card ≤ n := by
  by_contra! h
  have lo : (∑ _a ∈ U, (n + 1)) ≤ ∑ a ∈ U, (cqSel U fun b => e b a).card := by
    apply Finset.sum_le_sum
    intro a ha
    have hh := h a ha
    omega
  rw [cqTranspose U U e] at lo
  have hi : (∑ b ∈ U, (cqSel U (e b)).card) ≤ ∑ _b ∈ U, n :=
    Finset.sum_le_sum hout
  have hh : U.card * (n + 1) ≤ U.card * n := by simpa using lo.trans hi
  rw [Nat.mul_add, Nat.mul_one] at hh
  have hp := Finset.card_pos.mpr hu
  omega

private def cgHit {I : Type} (A B : Finset I) : Prop := ∃ i ∈ A, i ∈ B

private theorem cgHitBound {I α : Type} (S : Finset α) (D : α → Finset I)
    (T : Finset I) (d : ℕ) (h : ∀ i ∈ T, (cqSel S fun a => i ∈ D a).card ≤ d) :
    (cqSel S fun a => cgHit T (D a)).card ≤ T.card * d := by
  classical
  let L (i : I) := cqSel S fun a => i ∈ D a
  calc
    _ ≤ (T.biUnion L).card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨hs, i, hi, hd⟩ := cqSelMem.mp ha
      exact Finset.mem_biUnion.mpr ⟨i, hi, cqSelMem.mpr ⟨hs, hd⟩⟩
    _ ≤ ∑ i ∈ T, (L i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ T, d := Finset.sum_le_sum h
    _ = _ := by simp

theorem congestion_le_of_base_certificate {I α : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset α) (B : α → Finset I)
    (d : ℕ) (load : ∀ i, (S.filter fun a => i ∈ B a).card ≤ d)
    (sens : ∀ a ∈ S, f (flip x (B a)) ≠ f x)
    (T : Finset I) (cert : ∀ y : I → Bool, (∀ i ∈ T, y i = x i) → f y = f x) :
    S.card ≤ T.card * d := by
  classical
  have hit (a : α) (ha : a ∈ S) : cgHit T (B a) := by
    by_contra hn
    apply sens a ha
    apply cert
    intro i hi
    have hni : i ∉ B a := fun h => hn ⟨i, hi, h⟩
    simp [flip, hni]
  calc
    S.card ≤ (cqSel S fun a => cgHit T (B a)).card :=
      Finset.card_le_card fun a ha => cqSelMem.mpr ⟨ha, hit a ha⟩
    _ ≤ T.card * d := by
      apply cgHitBound
      intro i _
      apply (Finset.card_le_card ?_).trans (load i)
      intro a ha
      exact Finset.mem_filter.mpr (cqSelMem.mp ha)

private theorem cgGreedy {α : Type} (S : Finset α) (r e : α → α → Prop) (M N : ℕ)
    (refl : ∀ a ∈ S, r a a)
    (rev : ∀ a ∈ S, ∀ b ∈ S, r b a → r a b ∨ e b a)
    (big : ∀ a ∈ S, (cqSel S (r a)).card ≤ M)
    (small : ∀ a ∈ S, (cqSel S (e a)).card ≤ N) :
    ∃ G ⊆ S, (∀ a ∈ G, ∀ b ∈ G, a ≠ b → ¬ r a b) ∧ S.card ≤ (M + N) * G.card := by
  classical
  suffices aux : ∀ U : Finset α, U ⊆ S →
      ∃ G ⊆ U, (∀ a ∈ G, ∀ b ∈ G, a ≠ b → ¬ r a b) ∧ U.card ≤ (M + N) * G.card by
    exact aux S (fun _ h => h)
  intro U
  induction U using Finset.strongInductionOn
  rename_i U ih
  intro hU
  by_cases hn : U.Nonempty
  · obtain ⟨a, ha, hin⟩ := cgIncoming U hn e N (fun b hb =>
      (cgMono hU (e b)).trans (small b (hU hb)))
    let K := cqSel U fun b => ¬ r a b ∧ ¬ r b a
    let O := cqSel U (r a)
    let J := cqSel U fun b => e b a
    have hKU : K ⊆ U := fun _ h => (cqSelMem.mp h).1
    have hna : a ∉ K := fun h => (cqSelMem.mp h).2.1 (refl a (hU ha))
    have hlt : K ⊂ U :=
      lt_of_le_of_ne hKU (fun eq => hna (by simpa only [eq] using ha))
    obtain ⟨G, hGK, hsep, hsize⟩ := ih K hlt (hKU.trans hU)
    have cover : U ⊆ K ∪ (O ∪ J) := by
      intro b hb
      by_cases hab : r a b
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inl (cqSelMem.mpr ⟨hb, hab⟩))))
      · by_cases hba : r b a
        · have hh := (rev a (hU ha) b (hU hb) hba).resolve_left hab
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
            (Or.inr (cqSelMem.mpr ⟨hb, hh⟩))))
        · exact Finset.mem_union.mpr (Or.inl (cqSelMem.mpr ⟨hb, hab, hba⟩))
    have hO : O.card ≤ M := (cgMono hU (r a)).trans (big a (hU ha))
    have hJ : J.card ≤ N := hin
    have used : U.card ≤ K.card + (M + N) := calc
      _ ≤ (K ∪ (O ∪ J)).card := Finset.card_le_card cover
      _ ≤ K.card + (O ∪ J).card := by apply Finset.card_union_le
      _ ≤ K.card + (O.card + J.card) := by
        apply Nat.add_le_add_left
        apply Finset.card_union_le
      _ ≤ _ := Nat.add_le_add_left (Nat.add_le_add hO hJ) _
    have hag : a ∉ G := fun h => hna (hGK h)
    refine ⟨insert a G, ?_, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with eq | hg
      · simpa only [eq] using ha
      · exact hKU (hGK hg)
    · intro b hb c hc hbc
      rcases Finset.mem_insert.mp hb with eq | hb
      · subst b
        rcases Finset.mem_insert.mp hc with eq | hc
        · exact (hbc eq.symm).elim
        · exact (cqSelMem.mp (hGK hc)).2.1
      · rcases Finset.mem_insert.mp hc with eq | hc
        · subst c
          exact (cqSelMem.mp (hGK hb)).2.2
        · exact hsep b hb c hc hbc
    · simpa [hag, Nat.mul_add] using used.trans (Nat.add_le_add_right hsize (M + N))
  · have hz : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst U
    exact ⟨∅, by simp, by simp, by simp⟩

private theorem cgCompatible {I α : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (G : Finset α) (C D : α → Finset I) (s : ℕ)
    (ds : ∀ a ∈ G, D a ⊆ C a)
    (sep : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → ¬ cgHit (C a) (D b))
    (force : ∀ a ∈ G, ∀ V : Finset I, (∀ i ∈ C a, i ∈ V ↔ i ∈ D a) →
      f (flip x V) ≠ f x)
    (cap : ∀ y, f y = f x → sensitivityAt f y ≤ s) : G.card ≤ s := by
  classical
  let U := G.biUnion D
  let F := U.powerset.filter fun V => f (flip x V) = f x
  have emptyFlip : flip x (∅ : Finset I) = x := by funext i; simp [flip]
  have h0 : ∅ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), congrArg f emptyFlip⟩
  obtain ⟨V, hV, hmax⟩ := Finset.exists_max_image F (fun V => V.card) ⟨_, h0⟩
  have hvu : V ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
  have same : f (flip x V) = f x := (Finset.mem_filter.mp hV).2
  have missing (a : ↥G) : ∃ i ∈ D a.val, i ∉ V := by
    by_contra! hall
    apply force a.val a.property V ?_ same
    intro i hi
    constructor
    · intro hv
      obtain ⟨b, hb, hid⟩ := Finset.mem_biUnion.mp (hvu hv)
      by_cases eq : a.val = b
      · simpa only [eq] using hid
      · exact (sep _ a.property _ hb eq ⟨i, hi, hid⟩).elim
    · exact hall i
  choose dir hd hn using missing
  have inj : Function.Injective dir := by
    intro a b eq
    by_contra hne
    have hv : a.val ≠ b.val := fun h => hne (Subtype.ext h)
    exact sep _ a.property _ b.property hv ⟨dir a, ds _ a.property (hd a),
      by simpa only [eq] using hd b⟩
  have sensitive (a : ↥G) : f (flip (flip x V) {dir a}) ≠ f (flip x V) := by
    have he : flip (flip x V) {dir a} = flip x (insert (dir a) V) := by
      funext i
      by_cases e : i = dir a
      · subst i
        simp [flip, hn a]
      · simp [flip, e]
    rw [he, same]
    intro h
    have hh : insert (dir a) V ∈ F := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, h⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with eq | hv
      · subst i
        exact Finset.mem_biUnion.mpr ⟨a.val, a.property, hd a⟩
      · exact hvu hv
    have hbad := hmax _ hh
    simp [hn a] at hbad
  let H := cqSel (Finset.univ : Finset I) fun i =>
    f (flip (flip x V) {i}) ≠ f (flip x V)
  let g : ↥G → ↥H := fun a => ⟨dir a, cqSelMem.mpr ⟨Finset.mem_univ _, sensitive a⟩⟩
  have hg : Function.Injective g := fun _ _ h => inj (congrArg Subtype.val h)
  calc
    G.card ≤ H.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg
    _ ≤ sensitivityAt f (flip x V) := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cqSelMem.mp hi).2⟩
    _ ≤ s := cap _ same

theorem congestion_le_of_opposite_certificates {I α : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset α) (B C : α → Finset I)
    (d t s : ℕ) (load : ∀ i, (S.filter fun a => i ∈ B a).card ≤ d)
    (width : ∀ a ∈ S, (C a).card ≤ t)
    (cert : ∀ a ∈ S, ∀ y : I → Bool, (∀ i ∈ C a, y i = flip x (B a) i) → f y ≠ f x)
    (cap : ∀ y, f y = f x → sensitivityAt f y ≤ s) :
    S.card ≤ d * (t + (t - 1)) * s := by
  classical
  let D (a : α) := C a ∩ B a
  have ds (a : α) : D a ⊆ C a := fun _ h => (Finset.mem_inter.mp h).1
  have force (a : α) (ha : a ∈ S) (V : Finset I)
      (h : ∀ i ∈ C a, i ∈ V ↔ i ∈ D a) : f (flip x V) ≠ f x := by
    apply cert a ha
    intro i hi
    have hh : i ∈ V ↔ i ∈ B a := by simpa [D, hi] using h i hi
    by_cases hv : i ∈ V
    · simp [flip, hv, hh.mp hv]
    · have hb : i ∉ B a := fun h => hv (hh.mpr h)
      simp [flip, hv, hb]
  have dne (a : α) (ha : a ∈ S) : (D a).Nonempty := by
    by_contra hn
    have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    have bad := force a ha ∅ (fun i _ => by simp [hz])
    apply bad
    exact congrArg f (by funext i; simp [flip])
  let r (a b : α) := cgHit (C a) (D b)
  let e (a b : α) := cgHit (C a \ D a) (D b)
  have refl (a : α) (ha : a ∈ S) : r a a := by
    obtain ⟨i, hi⟩ := dne a ha
    exact ⟨i, ds a hi, hi⟩
  have rev (a : α) (_ : a ∈ S) (b : α) (_ : b ∈ S) (h : r b a) : r a b ∨ e b a := by
    obtain ⟨i, hi, hd⟩ := h
    by_cases hb : i ∈ D b
    · exact Or.inl ⟨i, ds a hd, hb⟩
    · exact Or.inr ⟨i, Finset.mem_sdiff.mpr ⟨hi, hb⟩, hd⟩
  have ld (i : I) : (cqSel S fun a => i ∈ D a).card ≤ d := by
    apply (Finset.card_le_card ?_).trans (load i)
    intro a ha
    obtain ⟨hs, hi⟩ := cqSelMem.mp ha
    exact Finset.mem_filter.mpr ⟨hs, (Finset.mem_inter.mp hi).2⟩
  have row (a : α) (ha : a ∈ S) : (cqSel S (r a)).card ≤ t * d :=
    (cgHitBound S D (C a) d fun i _ => ld i).trans (Nat.mul_le_mul_right d (width a ha))
  have short (a : α) (ha : a ∈ S) : (cqSel S (e a)).card ≤ (t - 1) * d := by
    apply (cgHitBound S D (C a \ D a) d fun i _ => ld i).trans
    apply Nat.mul_le_mul_right
    rw [Finset.card_sdiff_of_subset (ds a)]
    have hp := Finset.card_pos.mpr (dne a ha)
    have hw := width a ha
    omega
  obtain ⟨G, hGS, hsep, hcount⟩ :=
    cgGreedy S r e (t * d) ((t - 1) * d) refl rev row short
  have hg : G.card ≤ s := cgCompatible f x G C D s (fun a _ => ds a) hsep
    (fun a ha => force a (hGS ha)) cap
  calc
    S.card ≤ (t * d + (t - 1) * d) * G.card := hcount
    _ ≤ (t * d + (t - 1) * d) * s := Nat.mul_le_mul_left _ hg
    _ = _ := by ring

theorem congestion_of_one_sided_sensitivity_le_two {I α : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset α) (B : α → Finset I)
    (c : Bool) (k d : ℕ) (hk : 0 < k)
    (hc : ∀ y, f y = c → sensitivityAt f y ≤ 2)
    (ho : ∀ y, f y ≠ c → sensitivityAt f y ≤ k)
    (load : ∀ i, (S.filter fun a => i ∈ B a).card ≤ d)
    (sens : ∀ a ∈ S, f (flip x (B a)) ≠ f x) :
    S.card ≤ d * (if f x = c then 8 * k - 6 else 2 * k - 1) := by
  classical
  have twoColors {a b v : Bool} (ha : a ≠ v) (hb : b ≠ a) : b = v := by
    cases a <;> cases b <;> cases v <;> simp_all
  have get (z : I → Bool) (hz : f z ≠ c) :
      ∃ T : Finset I, T.card ≤ 2 * k - 1 ∧
        ∀ y : I → Bool, (∀ i ∈ T, y i = z i) → f y = f z := by
    obtain ⟨T, ht, hT⟩ := certificate_of_opposite_sensitivity_le_two f z k hk
      (fun y hy => ho y (fun e => hz (hy.symm.trans e)))
      (fun y hy => hc y (twoColors hz hy))
    exact ⟨T, by omega, hT⟩
  by_cases hx : f x = c
  · have hex (a : α) : ∃ T : Finset I, a ∈ S →
        T.card ≤ 2 * k - 1 ∧ ∀ y : I → Bool,
          (∀ i ∈ T, y i = flip x (B a) i) → f y ≠ f x := by
      by_cases ha : a ∈ S
      · have hz := sens a ha
        obtain ⟨T, ht, hT⟩ := get (flip x (B a)) (fun e => hz (e.trans hx.symm))
        exact ⟨T, fun _ => ⟨ht, fun y hy e => hz ((hT y hy).symm.trans e)⟩⟩
      · exact ⟨∅, fun h => (ha h).elim⟩
    choose C hC using hex
    have bound := congestion_le_of_opposite_certificates f x S B C d (2 * k - 1) 2 load
      (fun a ha => (hC a ha).1) (fun a ha => (hC a ha).2) (fun y hy => hc y (hy.trans hx))
    have arith : (2 * k - 1 + (2 * k - 1 - 1)) * 2 = 8 * k - 6 := by omega
    simpa only [if_pos hx, Nat.mul_assoc, arith] using bound
  · obtain ⟨T, ht, hT⟩ := get x hx
    rw [if_neg hx]
    calc
      S.card ≤ T.card * d := congestion_le_of_base_certificate f x S B d load sens T hT
      _ ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d ht
      _ = _ := Nat.mul_comm _ _

theorem quadratic_of_one_sided_le_two_of_eight_le {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (c : Bool) (hc : ∀ y, f y = c → sensitivityAt f y ≤ 2)
    (h8 : 8 ≤ sensitivity f) : blockSensitivity f ≤ sensitivity f ^ 2 := by
  classical
  have cap (y : I → Bool) (_ : f y ≠ c) : sensitivityAt f y ≤ sensitivity f := by
    unfold sensitivity
    apply Finset.le_sup
    exact Finset.mem_univ _
  have hsq : 8 * sensitivity f ≤ sensitivity f ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right (sensitivity f) h8
  unfold blockSensitivity
  apply Finset.sup_le
  intro x _
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro S _
  split_ifs with good
  · have bound := congestion_of_one_sided_sensitivity_le_two f x S id c (sensitivity f) 1
      (by omega) hc cap (by
        intro i
        apply Finset.card_le_one.mpr
        intro A hA B hB
        obtain ⟨ha, hia⟩ := Finset.mem_filter.mp hA
        obtain ⟨hb, hib⟩ := Finset.mem_filter.mp hB
        by_contra hne
        exact Finset.disjoint_left.mp (good.1 A ha B hb hne) hia hib)
      (fun A ha => (good.2 A ha).2)
    simp only [one_mul] at bound
    by_cases hx : f x = c
    · rw [if_pos hx] at bound
      omega
    · rw [if_neg hx] at bound
      omega
  · exact Nat.zero_le _



end Problem
