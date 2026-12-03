```lean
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
    have e0 : flip y (∅ : Finset I) = y := by
      funext a
      simp [flip]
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
```
