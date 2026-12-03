```lean
namespace RootSplit

abbrev I (n : ℕ) := Fin (n + 1)
abbrev S (n : ℕ) := Option (Option (I n))
abbrev E (n : ℕ) := Option (Option (Fin n))

def tail {n : ℕ} : E n → S n
  | none => none
  | some none => some (some (Fin.last n))
  | some (some i) => some (some i.castSucc)

def head {n : ℕ} : E n → S n
  | none => some (some 0)
  | some none => some none
  | some (some i) => some (some i.succ)

theorem head_hits {n : ℕ} (v : S n) (hv : v ≠ none) :
    ∃ e : E n, head e = v := by
  rcases v with _ | (_ | i)
  · exact (hv rfl).elim
  · exact ⟨some none, rfl⟩
  · exact Fin.cases (motive := fun j : I n => ∃ e : E n, head e = some (some j))
      ⟨none, rfl⟩ (fun j => ⟨some (some j), rfl⟩) i

theorem tail_hits {n : ℕ} (v : S n) (hv : v ≠ some none) :
    ∃ e : E n, tail e = v := by
  rcases v with _ | (_ | i)
  · exact ⟨none, rfl⟩
  · exact (hv rfl).elim
  · exact Fin.lastCases (motive := fun j : I n => ∃ e : E n, tail e = some (some j))
      ⟨some none, rfl⟩ (fun j => ⟨some (some j), rfl⟩) i

noncomputable def edgeImage {R : Type} [CommSemiring R] {n : ℕ} :
    S n × S n → MvPolynomial (Option (I n) × Option (I n)) R
  | (none, some (some j)) => X (none, some j)
  | (some (some i), some (some j)) => X (some i, some j)
  | (some (some i), some none) => X (some i, none)
  | _ => 0

noncomputable def pathPoly (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (S n × S n) R :=
  ∑ σ : Equiv.Perm (S n), ∏ e : E n, X (σ (tail e), σ (head e))

theorem image_weight_zero {R : Type} [CommSemiring R] {n : ℕ}
    (σ : Equiv.Perm (S n)) (h : σ none ≠ none ∨ σ (some none) ≠ some none) :
    (∏ e : E n, edgeImage (R := R) (σ (tail e), σ (head e))) = 0 := by
  classical
  rcases h with h | h
  · have hn : σ.symm none ≠ none := by
      intro hh
      exact h ((congrArg σ hh).symm.trans (σ.apply_symm_apply none))
    obtain ⟨e, he⟩ := head_hits _ hn
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rw [he, σ.apply_symm_apply]
    rcases σ (tail e) with _ | (_ | i) <;> rfl
  · have hn : σ.symm (some none) ≠ some none := by
      intro hh
      exact h ((congrArg σ hh).symm.trans (σ.apply_symm_apply (some none)))
    obtain ⟨e, he⟩ := tail_hits _ hn
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rw [he, σ.apply_symm_apply]
    rcases σ (head e) with _ | (_ | i) <;> rfl

def extend {n : ℕ} (τ : Equiv.Perm (I n)) : Equiv.Perm (S n) :=
  τ.optionCongr.optionCongr

theorem extend_injective {n : ℕ} : Function.Injective (@extend n) := by
  intro u v huv
  apply Equiv.ext
  intro i
  have h := congrArg (fun p : Equiv.Perm (S n) => p (some (some i))) huv
  exact Option.some.inj (Option.some.inj h)

def internalLabel {n : ℕ} : S n → I n
  | some (some i) => i
  | _ => 0

theorem exists_extend {n : ℕ} (σ : Equiv.Perm (S n))
    (hs : σ none = none) (ht : σ (some none) = some none) :
    ∃ τ : Equiv.Perm (I n), extend τ = σ := by
  let f := fun i : I n => internalLabel (σ (some (some i)))
  have hf (i : I n) : σ (some (some i)) = some (some (f i)) := by
    dsimp only [f]
    cases he : σ (some (some i)) with
    | none =>
      have hh := σ.injective (he.trans hs.symm)
      cases hh
    | some a =>
      cases a with
      | none =>
        have hh := σ.injective (he.trans ht.symm)
        cases hh
      | some j => rfl
  have hi : Function.Injective f := by
    intro i j h
    have hh := σ.injective ((hf i).trans
      ((congrArg (fun t : I n => some (some t)) h).trans (hf j).symm))
    exact Option.some.inj (Option.some.inj hh)
  let τ : Equiv.Perm (I n) := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  refine ⟨τ, ?_⟩
  apply Equiv.ext
  rintro (_ | (_ | i))
  · exact hs.symm
  · exact ht.symm
  · exact (hf i).symm

def cycleEdge {n : ℕ} (τ : Equiv.Perm (I n)) : E n → Option (I n) × Option (I n)
  | none => (none, some (τ 0))
  | some none => (some (τ (Fin.last n)), none)
  | some (some i) => (some (τ i.castSucc), some (τ i.succ))

noncomputable def rootedCyclePoly (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Option (I n) × Option (I n)) R :=
  ∑ τ : Equiv.Perm (I n), ∏ e : E n, X (cycleEdge τ e)

theorem path_projects (R : Type) [CommSemiring R] (n : ℕ) :
    aeval edgeImage (pathPoly R n) = rootedCyclePoly R n := by
  classical
  let w := fun σ : Equiv.Perm (S n) =>
    ∏ e : E n, edgeImage (R := R) (σ (tail e), σ (head e))
  calc
    _ = ∑ σ, w σ := by simp [pathPoly, w]
    _ = ∑ σ ∈ Finset.univ.image (@extend n), w σ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro σ _ hn
      apply image_weight_zero
      by_contra! h
      obtain ⟨τ, hτ⟩ := exists_extend σ h.1 h.2
      exact hn (Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, hτ⟩)
    _ = ∑ τ : Equiv.Perm (I n), w (extend τ) := by
      apply Finset.sum_image
      exact fun _ _ _ _ h => extend_injective h
    _ = rootedCyclePoly R n := by
      apply Finset.sum_congr rfl
      intro τ _
      apply Finset.prod_congr rfl
      rintro (_ | (_ | i)) _ <;> rfl

theorem computes_projection {R V W : Type} [CommSemiring R] (q : V → MvPolynomial W R)
    (hq : ∀ v, (∃ w, q v = X w) ∨ ∃ a : R, q v = C a)
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) : Computes (aeval q p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => aeval q (l i), ?_, k, hk, congrArg (aeval q) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · rcases hq v with ⟨w, hw⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨w, by simp [hv, hw]⟩
    · exact Or.inr (Or.inl ⟨c, by simp [hv, hc]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hm]⟩))

theorem cycle_computes_of_path {R : Type} [CommSemiring R] (n s : ℕ)
    (hp : Computes (pathPoly R n) s) : Computes (rootedCyclePoly R n) s := by
  rw [← path_projects]
  apply computes_projection _ _ hp
  rintro ⟨(_ | (_ | i)), (_ | (_ | j))⟩ <;>
    first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨0, by simp [edgeImage]⟩

end RootSplit
```
