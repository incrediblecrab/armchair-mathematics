```lean
open scoped BigOperators

theorem scalarStable_pow_card {K ι : Type*} [Field K] [Nonempty ι]
    (s : Finset (ι → K)) {z : K} (hz : z ≠ 0)
    (h0 : (0 : ι → K) ∉ s)
    (hs : ∀ v ∈ s, (fun i => z * v i) ∈ s) :
    z ^ s.card = 1 := by
  classical
  let T (v : ↥s) : ↥s := ⟨_, hs v.val v.property⟩
  have hinj : Function.Injective T := by
    intro v w h
    apply Subtype.ext
    funext i
    have hi := congrArg (fun u : ↥s => u.val i) h
    exact mul_left_cancel₀ hz hi
  let e : ↥s ≃ ↥s := Equiv.ofBijective T ⟨hinj, by exact?⟩
  let supp (v : ↥s) : Set ι := {i | v.val i ≠ 0}
  let idx (U : Set ι) : ι :=
    if h : U.Nonempty then h.choose else Classical.arbitrary ι
  have hnonempty (v : ↥s) : (supp v).Nonempty := by
    by_contra h
    have hv : v.val = 0 := by
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    exact h0 (hv ▸ v.property)
  let w (v : ↥s) : K := v.val (idx (supp v))
  have hw (v : ↥s) : w v ≠ 0 := by
    change idx (supp v) ∈ supp v
    simpa only [idx, dif_pos (hnonempty v)] using (hnonempty v).choose_spec
  have he (v : ↥s) : w (e v) = z * w v := by
    have hset : supp (e v) = supp v := by
      ext i
      change z * v.val i ≠ 0 ↔ v.val i ≠ 0
      simp [hz]
    change z * v.val (idx (supp (e v))) = z * v.val (idx (supp v))
    rw [hset]
  have hprod : (∏ v : ↥s, w v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun v _ => hw v)
  have heq := e.prod_comp w
  simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe] at heq
  exact mul_right_cancel₀ hprod (heq.trans (one_mul _).symm)

theorem scalarStable_card_ne_field_pow {K ι : Type*} [Field K] [Fintype K] [Nonempty ι]
    (s : Finset (ι → K)) {z : K} (hz : z ≠ 0) (hz1 : z ≠ 1)
    (h0 : (0 : ι → K) ∉ s)
    (hs : ∀ v ∈ s, (fun i => z * v i) ∈ s) (d : ℕ) :
    s.card ≠ Fintype.card K ^ d := by
  intro hc
  have hfrob (j : ℕ) : z ^ (Fintype.card K ^ j) = z := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
  have he := scalarStable_pow_card s hz h0 hs
  rw [hc, hfrob] at he
  exact hz1 he
```
