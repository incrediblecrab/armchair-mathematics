```lean
namespace RootSplit

-- With n+2 cycle vertices, I n indexes the n+1 nonroot vertices.
abbrev I (n : ℕ) := Fin (n + 1)
abbrev S (n : ℕ) := Option (Option (I n))
abbrev E (n : ℕ) := Option (Option (Fin n))

-- Path positions in order: none, the internal positions, some none.
-- Edge indices: none = first edge, some none = last edge.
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

def edgeImage {R : Type} [CommSemiring R] {n : ℕ} :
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
      exact h (hh ▸ σ.apply_symm_apply none)
    obtain ⟨e, he⟩ := head_hits _ hn
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rw [he, σ.apply_symm_apply]
    rcases σ (tail e) with _ | (_ | i) <;> rfl
  · have hn : σ.symm (some none) ≠ some none := by
      intro hh
      exact h (hh ▸ σ.apply_symm_apply (some none))
    obtain ⟨e, he⟩ := tail_hits _ hn
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rw [he, σ.apply_symm_apply]
    rcases σ (head e) with _ | (_ | i) <;> rfl

#check Equiv.optionCongr
#check Equiv.removeNone
#check Equiv.some_removeNone
#check Finite.surjective_of_injective
#check Finset.sum_subset
#check Finset.sum_image

end RootSplit
```
