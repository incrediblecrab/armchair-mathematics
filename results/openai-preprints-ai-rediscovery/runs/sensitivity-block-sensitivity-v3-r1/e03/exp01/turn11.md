```lean
namespace OneSide

noncomputable def turn {I : Type} (x : I → Bool) (i : I) := flip x {i}

noncomputable def fixedDirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (turn x i) = false

theorem turn_twice {I : Type} (x : I → Bool) (i : I) :
    turn (turn x i) i = x := by
  classical
  funext k
  by_cases hk : k = i <;> simp [turn,flip,hk]

theorem turn_comm {I : Type} (x : I → Bool) (i j : I) :
    turn (turn x i) j = turn (turn x j) i := by
  classical
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [turn,flip]

theorem two_true {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (cap : ∀ x, f x = false → sensitivityAt f x ≤ 1)
    (x : I → Bool) {i j : I} (hne : i ≠ j)
    (hi : f (turn x i) = true) (hj : f (turn x j) = true) :
    f x = true := by
  classical
  cases h : f x with
  | true => rfl
  | false =>
    let U := Finset.univ.filter fun k => f (flip x {k}) ≠ f x
    have incl : ({i,j} : Finset I) ⊆ U := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change f (turn x i) ≠ f x
          simp [hi,h]⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change f (turn x j) ≠ f x
          simp [hj,h]⟩
    have hh := (Finset.card_le_card incl).trans (cap x h)
    simp [hne] at hh

theorem square_true {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (cap : ∀ x, f x = false → sensitivityAt f x ≤ 1)
    (x : I → Bool) {i j : I} (hne : i ≠ j)
    (hi : f (turn x i) = true) (hj : f (turn x j) = true) :
    f (turn (turn x j) i) = true := by
  apply two_true f cap _ hne
  · simpa only [turn_twice] using hj
  · rw [turn_comm x j i,turn_twice]
    exact hi

theorem fixed_step {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (cap : ∀ x, f x = false → sensitivityAt f x ≤ 1)
    (x : I → Bool) (j : I) (hx : f x = true) (hj : f (turn x j) = true) :
    fixedDirs f (turn x j) = fixedDirs f x := by
  classical
  ext i
  simp only [fixedDirs, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases he : i = j
  · subst i
    simp [turn_twice,hx,hj]
  have fw := square_true f cap x he
  have bw := square_true f cap (turn x j) he
  rw [turn_twice] at bw
  cases ha : f (turn x i) <;> cases hb : f (turn (turn x j) i) <;> simp_all

theorem cube_fill {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (cap : ∀ x, f x = false → sensitivityAt f x ≤ 1)
    (x : I → Bool) (hx : f x = true) (z : I → Bool)
    (agree : ∀ i ∈ fixedDirs f x, z i = x i) :
    f z = true ∧ fixedDirs f z = fixedDirs f x := by
  classical
  have fill (T : Finset I) (free : ∀ i ∈ T, i ∉ fixedDirs f x) :
      f (flip x T) = true ∧ fixedDirs f (flip x T) = fixedDirs f x := by
    induction T using Finset.induction_on with
    | empty =>
      have he : flip x (∅ : Finset I) = x := by funext i; simp [flip]
      simpa only [he] using And.intro hx (rfl : fixedDirs f x = fixedDirs f x)
    | @insert i T hi ih =>
      obtain ⟨ht,hd⟩ := ih (fun k hk => free k (Finset.mem_insert_of_mem hk))
      have hf := free i (Finset.mem_insert_self i T)
      rw [← hd] at hf
      have ht' : f (turn (flip x T) i) = true := by simpa [fixedDirs] using hf
      have he : flip x (insert i T) = turn (flip x T) i := by
        funext k
        by_cases hk : k = i <;> simp [turn,flip,hk,hi]
      rw [he]
      exact ⟨ht',(fixed_step f cap _ i ht ht').trans hd⟩
  let D := Finset.univ.filter fun i => x i ≠ z i
  have he : flip x D = z := by
    funext i
    cases ha : x i <;> cases hb : z i <;> simp [flip,D,ha,hb]
  rw [← he]
  exact fill D fun i hi hfix => (Finset.mem_filter.mp hi).2 (agree i hfix).symm

noncomputable def charge {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x y : I → Bool) : ℕ :=
  ((fixedDirs f x).filter fun i => y i = true).card

theorem missed_charge {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (base : f (fun _ => false) = false)
    (cap : ∀ x, f x = false → sensitivityAt f x ≤ 1)
    (x y : I → Bool) (hx : f x = true) (hy : f y = true)
    (miss : charge f x y = 0) : 2 ≤ charge f y x := by
  classical
  have empty : ((fixedDirs f x).filter fun i => y i = true) = ∅ :=
    Finset.card_eq_zero.mp miss
  have off (i : I) (hi : i ∈ fixedDirs f x) : y i = false := by
    cases he : y i with
    | false => rfl
    | true =>
      have h := Finset.mem_filter.mpr (And.intro hi he)
      rw [empty] at h
      contradiction
  let w (i : I) := if i ∈ fixedDirs f x then x i else y i
  obtain ⟨hw,fw⟩ := cube_fill f cap x hx w (fun i hi => by simp [w,hi])
  have mismatch (i : I) (hne : w i ≠ y i) : i ∈ fixedDirs f x ∧ x i = true := by
    by_cases hi : i ∈ fixedDirs f x
    · exact ⟨hi,by simpa [w,hi,off i hi] using hne⟩
    · simp [w,hi] at hne
  by_contra! hsmall
  have lone : (((fixedDirs f y).filter fun i => x i = true).card) ≤ 1 := by
    change charge f y x ≤ 1
    omega
  by_cases agree : ∀ i ∈ fixedDirs f y, w i = y i
  · have eq := (cube_fill f cap y hy w agree).2
    have he : fixedDirs f y = fixedDirs f x := eq.symm.trans fw
    have ht := (cube_fill f cap y hy (fun _ => false) (fun i hi =>
      (off i (he ▸ hi)).symm)).1
    simp [base] at ht
  · push_neg at agree
    obtain ⟨i,hi,hd⟩ := agree
    obtain ⟨hix,hit⟩ := mismatch i hd
    have ht : f (turn w i) = true := by
      apply (cube_fill f cap y hy _ ?_).1
      intro j hj
      by_cases ji : j = i
      · subst j
        simp [turn,flip,w,hix,hit,off i hix]
      · have same : w j = y j := by
          by_contra hne
          exact ji (Finset.card_le_one.mp lone _ (Finset.mem_filter.mpr
            ⟨hj,(mismatch j hne).2⟩) _ (Finset.mem_filter.mpr ⟨hi,hit⟩))
        simpa [turn,flip,ji] using same
    have hiw : i ∈ fixedDirs f w := fw.symm ▸ hix
    have hf : f (turn w i) = false := (Finset.mem_filter.mp hiw).2
    simp [ht] at hf

end OneSide
```
