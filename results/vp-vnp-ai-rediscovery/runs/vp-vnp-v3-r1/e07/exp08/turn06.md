```lean
noncomputable section
open Classical

def fcPHPprefix {I : Type} (e : Option I → I → Bool) : Prop :=
  (∀ i : I, ∃ j, e (some i) j = true) ∧
  (∀ (r r' : Option I) (j : I), e r j = true → e r' j = true → r = r')

def fcPHPmatch {I : Type} [DecidableEq I] (p : Equiv.Perm I) :
    Option I → I → Bool
  | none, _ => false
  | some i, j => decide (p i = j)

theorem fcPHPmatch_ok {I : Type} [DecidableEq I] (p : Equiv.Perm I) :
    fcPHPprefix (fcPHPmatch p) := by
  constructor
  · intro i
    exact ⟨p i, by simp [fcPHPmatch]⟩
  · intro r r' j hr hr'
    cases r with
    | none => simp [fcPHPmatch] at hr
    | some i =>
      cases r' with
      | none => simp [fcPHPmatch] at hr'
      | some i' =>
        have h : p i = j := of_decide_eq_true hr
        have h' : p i' = j := of_decide_eq_true hr'
        exact congrArg some (p.injective (h.trans h'.symm))

theorem fcPHPmatch_injective {I : Type} [DecidableEq I] :
    Function.Injective (fcPHPmatch (I := I)) := by
  intro p q hpq
  ext i
  have h : fcPHPmatch q (some i) (p i) = true := by
    rw [← hpq]
    simp [fcPHPmatch]
  exact (of_decide_eq_true h).symm

theorem fcPHPprefix_match {I : Type} [Fintype I] [DecidableEq I]
    (e : Option I → I → Bool) (h : fcPHPprefix e) :
    ∃ p : Equiv.Perm I, e = fcPHPmatch p := by
  let w (i : I) := Classical.choose (h.1 i)
  have hw (i : I) : e (some i) (w i) = true := Classical.choose_spec (h.1 i)
  have hi : Function.Injective w := by
    intro i k he
    exact Option.some.inj (h.2 (some i) (some k) (w k) (he ▸ hw i) (hw k))
  let p := Equiv.ofBijective w ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  refine ⟨p, ?_⟩
  funext r j
  obtain ⟨i, rfl⟩ := p.surjective j
  have hc : e r (p i) = true → r = some i := fun he => h.2 r (some i) (p i) he (hw i)
  cases r with
  | none =>
    change e none (p i) = false
    cases he : e none (p i) with
    | false => rfl
    | true => cases hc he
  | some k =>
    by_cases hk : k = i
    · subst k
      simpa only [fcPHPmatch, decide_true] using hw i
    · have hne : p k ≠ p i := fun hki => hk (p.injective hki)
      have hn : e (some k) (p i) ≠ true := fun he => hk (Option.some.inj (hc he))
      cases he : e (some k) (p i) <;> simp_all [fcPHPmatch]

theorem fcPHP_unsat {I : Type} [Fintype I] [DecidableEq I]
    (e : Option I → I → Bool) :
    ¬ (fcPHPprefix e ∧ ∃ j, e none j = true) := by
  rintro ⟨h, j, hj⟩
  obtain ⟨p, rfl⟩ := fcPHPprefix_match e h
  simp [fcPHPmatch] at hj

theorem fcPHP_sum {I A : Type} [Fintype I] [DecidableEq I] [AddCommMonoid A]
    (W : (Option I → I → Bool) → A) :
    (∑ e : Option I → I → Bool, if fcPHPprefix e then W e else 0) =
      ∑ p : Equiv.Perm I, W (fcPHPmatch p) := by
  have h (e : Option I → I → Bool) :
      (if fcPHPprefix e then W e else 0) =
        ∑ p : Equiv.Perm I, if e = fcPHPmatch p then W e else 0 := by
    by_cases he : fcPHPprefix e
    · obtain ⟨p, rfl⟩ := fcPHPprefix_match e he
      simp [fcPHPmatch_ok, fcPHPmatch_injective.eq_iff]
    · have hn (p : Equiv.Perm I) : e ≠ fcPHPmatch p := fun hp =>
        he (hp ▸ fcPHPmatch_ok p)
      simp [he, hn]
  calc
    _ = ∑ e, ∑ p : Equiv.Perm I, if e = fcPHPmatch p then W e else 0 :=
      Finset.sum_congr rfl fun e _ => h e
    _ = ∑ p : Equiv.Perm I, ∑ e, if e = fcPHPmatch p then W e else 0 := Finset.sum_comm
    _ = _ := by simp

def fcPHProw {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (x : I → I → A) (i j : I) : A :=
  x i j * ∏ k ∈ Finset.univ.erase j, (1 - x i k)

theorem fcPHP_weighted_perm {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (x : I → I → A) :
    (∑ e : Option I → I → Bool, if fcPHPprefix e then
        ∏ i : I, ∏ j : I, (if e (some i) j then x i j else 1 - x i j) else 0) =
      ∑ p : Equiv.Perm I, ∏ i : I, fcPHProw x i (p i) := by
  rw [fcPHP_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.prod_congr rfl
  intro i _
  let f (j : I) := if fcPHPmatch p (some i) j then x i j else 1 - x i j
  change (∏ j, f j) = _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (p i))]
  have hf : f (p i) = x i (p i) := by simp [f, fcPHPmatch]
  rw [hf, fcPHProw]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hne : p i ≠ j := (Finset.mem_erase.mp hj).1.symm
  simp [f, fcPHPmatch, hne]

end
```
