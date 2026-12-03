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
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← turn,hi,h]⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← turn,hj,h]⟩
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

end OneSide
```
