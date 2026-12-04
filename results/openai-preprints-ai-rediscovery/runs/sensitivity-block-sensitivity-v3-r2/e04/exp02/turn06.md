```lean
def tripleTerm {I : Type} (N : I → I → Finset (Fin 3))
    (x : I × Fin 3 → Bool) (i : I) : Prop :=
  (∀ k, x (i, k) = true) ∧ (∀ j, ∀ k ∈ N i j, x (j, k) = false)

noncomputable def tripleFun {I : Type} (N : I → I → Finset (Fin 3))
    (x : I × Fin 3 → Bool) : Bool :=
  if ∃ i, tripleTerm N x i then true else false

noncomputable def tripleCyclicMask {T G : Type} [Sub G] (M : G → Finset (Fin 3))
    (i j : T × G) : Finset (Fin 3) :=
  if i.1 = j.1 then M (j.2 - i.2) else ∅

theorem triple_cyclic_diag {T G : Type} [AddCommGroup G] (M : G → Finset (Fin 3))
    (h0 : M 0 = ∅) (i : T × G) : tripleCyclicMask M i i = ∅ := by
  simp [tripleCyclicMask, h0]

theorem triple_cyclic_degrees {T G : Type} [Fintype T] [Fintype G] [AddCommGroup G]
    (M : G → Finset (Fin 3)) (i : T × G) :
    (∑ j, (tripleCyclicMask M i j).card) = (∑ u, (M u).card) ∧
    (∑ j, (tripleCyclicMask M j i).card) = (∑ u, (M u).card) := by
  classical
  let er : G ≃ G :=
    { toFun := fun j => j - i.2
      invFun := fun u => u + i.2
      left_inv := fun j => by simp
      right_inv := fun u => by simp }
  let ec : G ≃ G :=
    { toFun := fun j => i.2 - j
      invFun := fun u => i.2 - u
      left_inv := fun j => by abel
      right_inv := fun u => by abel }
  constructor
  · calc
      _ = ∑ j : G, (M (j - i.2)).card := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp [tripleCyclicMask, apply_ite Finset.card]
      _ = _ := er.sum_comp (fun u => (M u).card)
  · calc
      _ = ∑ j : G, (M (i.2 - j)).card := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp [tripleCyclicMask, apply_ite Finset.card]
      _ = _ := ec.sum_comp (fun u => (M u).card)

theorem triple_cyclic_term_iff {T G : Type} [Sub G] (M : G → Finset (Fin 3))
    (x : (T × G) × Fin 3 → Bool) (t : T) (i : G) :
    tripleTerm (tripleCyclicMask M) x (t, i) ↔
      tripleTerm (fun u v : G => M (v - u)) (fun p => x ((t, p.1), p.2)) i := by
  classical
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro j k hk
    exact h.2 (t, j) k (by simpa [tripleCyclicMask] using hk)
  · intro h
    refine ⟨h.1, ?_⟩
    rintro ⟨u, j⟩ k hk
    by_cases hu : t = u
    · subst u
      exact h.2 j k (by simpa [tripleCyclicMask] using hk)
    · simp [tripleCyclicMask, hu] at hk

theorem triple_cyclic_is_OR {T G : Type} [Sub G] (M : G → Finset (Fin 3))
    (x : (T × G) × Fin 3 → Bool) :
    tripleFun (tripleCyclicMask M) x = true ↔
      ∃ t : T, tripleFun (fun u v : G => M (v - u)) (fun p => x ((t, p.1), p.2)) = true := by
  classical
  have acc {J : Type} (N : J → J → Finset (Fin 3)) (z : J × Fin 3 → Bool) :
      tripleFun N z = true ↔ ∃ i, tripleTerm N z i := by simp [tripleFun]
  simp only [acc]
  constructor
  · rintro ⟨⟨t, i⟩, hi⟩
    exact ⟨t, i, (triple_cyclic_term_iff M x t i).mp hi⟩
  · rintro ⟨t, i, hi⟩
    exact ⟨(t, i), (triple_cyclic_term_iff M x t i).mpr hi⟩
```
