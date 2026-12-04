```lean
noncomputable def satTag {n : ℕ} (e : Fin n → Bool) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if e i then 1 else 0)

theorem satTag_injective {n : ℕ} :
    Function.Injective (satTag (n := n)) := by
  intro e f h
  have hh : (fun i => if e i then (1 : ℕ) else 0) =
      (fun i => if f i then (1 : ℕ) else 0) :=
    Finsupp.equivFunOnFinite.symm.injective h
  funext i
  have hi := congrFun hh i
  cases he : e i <;> cases hf : f i <;> simp_all

noncomputable def taggedAssignments {R : Type} [CommSemiring R] {n : ℕ}
    (accept : (Fin n → Bool) → Bool) : MvPolynomial (Fin n) R :=
  ∑ e : Fin n → Bool, monomial (satTag e) (if accept e then 1 else 0)

theorem taggedAssignments_coeff {R : Type} [CommSemiring R] {n : ℕ}
    (accept : (Fin n → Bool) → Bool) (e : Fin n → Bool) :
    (taggedAssignments (R := R) accept).coeff (satTag e) =
      (if accept e then 1 else 0) := by
  classical
  rw [taggedAssignments, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro f _ hfe
    have h : satTag f ≠ satTag e := fun heq => hfe (satTag_injective heq)
    simp [MvPolynomial.coeff_monomial, h, Ne.symm h]
  · simp

theorem taggedAssignments_ne_zero_iff {R : Type} [CommSemiring R] [Nontrivial R]
    {n : ℕ} (accept : (Fin n → Bool) → Bool) :
    taggedAssignments (R := R) accept ≠ 0 ↔ ∃ e, accept e = true := by
  classical
  constructor
  · intro hn
    by_contra! h
    apply hn
    unfold taggedAssignments
    exact Finset.sum_eq_zero fun e _ => by simp [h e]
  · rintro ⟨e, he⟩ hz
    have h := taggedAssignments_coeff (R := R) accept e
    rw [hz] at h
    simpa [he] using h

-- A selector bit includes its clause; `clause j e` is that clause's truth value.
def selectedAccept {n m : ℕ} (clause : Fin m → (Fin n → Bool) → Bool)
    (s : Fin m → Bool) (e : Fin n → Bool) : Bool :=
  decide (∀ j, s j = true → clause j e = true)

theorem selected_sat_iff_nonzero {F : Type} [Field F] {n m : ℕ}
    (clause : Fin m → (Fin n → Bool) → Bool) (s : Fin m → Bool) :
    (∃ e, ∀ j, s j = true → clause j e = true) ↔
      taggedAssignments (R := F) (selectedAccept clause s) ≠ 0 := by
  rw [taggedAssignments_ne_zero_iff]
  simp [selectedAccept]
```
