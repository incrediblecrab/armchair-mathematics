```lean
namespace SliceRigidity

abbrev neighbor {I : Type} (x : I → Bool) (i : I) := flip x {i}

private theorem back {I : Type} (x : I → Bool) (i : I) :
    neighbor (neighbor x i) i = x := by
  classical
  funext k
  by_cases hk : k = i <;> simp [neighbor, flip, hk]

private theorem square {I : Type} (x : I → Bool) (i j : I) :
    neighbor (neighbor x i) j = neighbor (neighbor x j) i := by
  classical
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [neighbor, flip, hi, hj]

-- A cube coloring with at most one differently colored neighbor at
-- each vertex has at most one active direction, even for many colors.
theorem matching_direction {I A : Type} [Fintype I] (R : (I → Bool) → A)
    (localBound : ∀ x i j, R (neighbor x i) ≠ R x →
      R (neighbor x j) ≠ R x → i = j)
    {x : I → Bool} {i : I} (hit : R (neighbor x i) ≠ R x) :
    ∀ y j, R (neighbor y j) ≠ R y → j = i := by
  classical
  have step (u : I → Bool) (hu : R (neighbor u i) ≠ R u) (k : I) :
      R (neighbor (neighbor u k) i) ≠ R (neighbor u k) := by
    by_cases hk : k = i
    · subst k
      simpa only [back] using hu.symm
    · have stay (v : I → Bool) (hv : R (neighbor v i) ≠ R v) :
          R (neighbor v k) = R v := by
        by_contra hn
        exact hk (localBound v k i hn hv)
      have hr : R (neighbor (neighbor u i) i) ≠ R (neighbor u i) := by
        simpa only [back] using hu.symm
      rw [square u k i, stay (neighbor u i) hr, stay u hu]
      exact hu
  have reach (S : Finset I) : R (neighbor (flip x S) i) ≠ R (flip x S) := by
    induction S using Finset.induction_on with
    | empty => simpa [flip] using hit
    | @insert k S hk ih =>
      have e : flip x (insert k S) = neighbor (flip x S) k := by
        funext a
        by_cases ha : a = k
        · subst a; simp [neighbor, flip, hk]
        · simp [neighbor, flip, ha]
      rw [e]
      exact step _ ih k
  intro y j hj
  let S := Finset.univ.filter fun k => y k ≠ x k
  have e : flip x S = y := by
    funext k
    cases hx : x k <;> cases hy : y k <;> simp [flip, S, hx, hy]
  exact localBound y j i hj (e ▸ reach S)

end SliceRigidity
```
