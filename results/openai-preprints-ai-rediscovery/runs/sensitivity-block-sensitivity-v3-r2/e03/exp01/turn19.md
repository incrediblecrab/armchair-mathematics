```lean
-- Test whether the two-star certificate used for every four-input outer gate
-- also exists for the functions built by composing those gates.
def tsObNib (x : Fin 4 → Bool) : Bool :=
  (0x1bd8 : BitVec 16).getLsbD
    ((x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat)

def tsObToggle (a : Fin 4 → Bool) (i j : Fin 4) : Bool :=
  if j = i then !(a j) else a j

private theorem tsObZero : tsObNib (fun _ => false) = false := by decide

private theorem tsObMiss : ∀ a : Fin 4 → Bool, ∃ v : Fin 4 → Bool,
    tsObNib v = true ∧ ∀ j, v j = true → tsObNib (tsObToggle a j) = tsObNib a := by
  decide

-- At zero and at its sensitive neighbor 8, the two stars together do cover.
theorem tsObPair :
    let a : Fin 4 → Bool := fun _ => false
    let b := tsObToggle a 3
    tsObNib b = true ∧ ∀ v, tsObNib v = true → ∃ j, v j = true ∧
      (tsObNib (tsObToggle a j) ≠ tsObNib a ∨ tsObNib (tsObToggle b j) ≠ tsObNib b) := by
  decide

noncomputable def tsObAny {K : Type} (v : K → Bool) : Bool := by
  classical
  exact decide (∃ k, v k = true)

private theorem tsObAny_spec {K : Type} (v : K → Bool) :
    tsObAny v = true ↔ ∃ k, v k = true := by
  classical
  simp [tsObAny]

noncomputable def tsObOr {K : Type} (x : K × Fin 4 → Bool) : Bool :=
  tsObAny fun k => tsObNib fun j => x (k,j)

noncomputable def tsStar {I : Type} [Fintype I]
    (g : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => g (flip x {i}) ≠ g x

-- If all vertices in S agree on one copy, even the union of ALL their
-- sensitive stars misses an accepting block at zero, supported on that copy.
theorem ts_static_row_obstruction {K : Type} [Fintype K]
    (S : Set (K × Fin 4 → Bool)) (k : K) (a : Fin 4 → Bool)
    (hfix : ∀ x ∈ S, ∀ j, x (k,j) = a j) :
    ∃ z : K × Fin 4 → Bool, tsObOr z ≠ tsObOr (fun _ : K × Fin 4 => false) ∧
      ∀ x ∈ S, ∀ i ∈ tsStar tsObOr x, z i = false := by
  classical
  obtain ⟨v, hv, hquiet⟩ := tsObMiss a
  let y : K × Fin 4 → Bool := fun p => if p.1 = k then v p.2 else false
  refine ⟨y, ?_, ?_⟩
  · have hy : tsObOr y = true := by
      apply (tsObAny_spec _).2
      exact ⟨k, by simpa [y] using hv⟩
    intro he
    have h0 := (tsObAny_spec _).1 (he.symm.trans hy)
    obtain ⟨i, hi⟩ := h0
    change tsObNib (fun _ => false) = true at hi
    simp [tsObZero] at hi
  · intro x hx p hp
    obtain ⟨i,j⟩ := p
    by_cases e : i = k
    · subst i
      have hvj : v j = false := by
        cases hbit : v j with
        | false => rfl
        | true =>
          exfalso
          apply (Finset.mem_filter.mp hp).2
          apply congrArg (tsObAny (K := K))
          funext t
          by_cases htk : t = k
          · subst t
            have he : (fun l => flip x {(k,j)} (k,l)) = tsObToggle a j := by
              funext l
              simp [flip, tsObToggle, hfix x hx]
            have ha : (fun l => x (k,l)) = a := funext (hfix x hx)
            change tsObNib (fun l => flip x {(k,j)} (k,l)) = tsObNib (fun l => x (k,l))
            rw [he, ha, hquiet j hbit]
          · apply congrArg tsObNib
            funext l
            have hn : (t,l) ≠ (k,j) := fun h => htk (congrArg Prod.fst h)
            simp [flip, hn]
      simpa [y] using hvj
    · simp [y, e]

-- An explicit depth-two formula made entirely of allowed gates. Not even
-- one adjacent pair of vertices has a union of stars covering zero's blocks.
theorem ts_twin_no_adjacent_cover (x : Bool × Fin 4 → Bool) (i : Bool × Fin 4) :
    ∃ z : Bool × Fin 4 → Bool, tsObOr z ≠ tsObOr (fun _ : Bool × Fin 4 => false) ∧
      ∀ j, (j ∈ tsStar tsObOr x ∨ j ∈ tsStar tsObOr (flip x {i})) → z j = false := by
  classical
  obtain ⟨b,t⟩ := i
  let S : Set (Bool × Fin 4 → Bool) := {x, flip x {(b,t)}}
  have hfix : ∀ w ∈ S, ∀ j, w (!b,j) = x (!b,j) := by
    intro w hw j
    rcases (show w = x ∨ w = flip x {(b,t)} by simpa [S] using hw) with rfl | rfl
    · rfl
    · have hn : ((!b,j) : Bool × Fin 4) ≠ (b,t) := by cases b <;> simp
      simp [flip, hn]
  obtain ⟨z, hz, hm⟩ := ts_static_row_obstruction S (!b) (fun j => x (!b,j)) hfix
  refine ⟨z, hz, fun j h => ?_⟩
  rcases h with h | h
  · exact hm x (by simp [S]) j h
  · exact hm (flip x {(b,t)}) (by simp [S]) j h
```
