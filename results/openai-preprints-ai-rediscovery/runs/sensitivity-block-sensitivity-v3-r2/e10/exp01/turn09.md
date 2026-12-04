```lean
namespace SyndromePacking

abbrev Cube (d : ℕ) := Fin d → Bool
def tr {d : ℕ} (x t : Cube d) : Cube d := fun j => Bool.xor (x j) (t j)

theorem swap_tr {d : ℕ} (z v t : Cube d) : tr (tr z v) t = tr (tr z t) v := by
  funext j
  change Bool.xor (Bool.xor (z j) (v j)) (t j) =
    Bool.xor (Bool.xor (z j) (t j)) (v j)
  cases z j <;> cases v j <;> cases t j <;> rfl

theorem tr_cancel {d : ℕ} (x t : Cube d) : tr (tr x t) t = x := by
  funext i
  change Bool.xor (Bool.xor (x i) (t i)) (t i) = x i
  cases x i <;> cases t i <;> rfl

def rising {d : ℕ} (g : Cube d → Bool) (t : Cube d) : Finset (Cube d) :=
  Finset.univ.filter fun z => g z = false ∧ g (tr z t) = true

def exits {d : ℕ} (A : Finset (Cube d)) (w : Cube d) : Finset (Cube d) :=
  A.filter fun z => tr z w ∉ A

theorem card_filter_sum {V : Type} (A : Finset V) (p : V → Prop) [DecidablePred p] :
    (A.filter p).card = ∑ z ∈ A, if p z then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem rising_exit_budget {d s : ℕ} {I : Type} [DecidableEq I]
    (T : Finset I) (v : I → Cube d) (g : Cube d → Bool) (j : I) (hj : j ∈ T)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ s+1) :
    (∑ i ∈ T.erase j, (exits (rising g (v j)) (v i)).card) ≤
      (rising g (v j)).card * (2*s) := by
  classical
  let A := rising g (v j)
  let U := T.erase j
  let D := fun z : Cube d => U.filter fun i => g (tr z (v i)) ≠ g z
  have hd (z : Cube d) (hz : g (tr z (v j)) ≠ g z) : (D z).card ≤ s := by
    have hm : j ∈ T.filter (fun i => g (tr z (v i)) ≠ g z) :=
      Finset.mem_filter.mpr ⟨hj, hz⟩
    have he : D z = (T.filter (fun i => g (tr z (v i)) ≠ g z)).erase j := by
      ext i
      simp only [D, U, Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [he, Finset.card_erase_of_mem hm]
    have := hs z
    omega
  have hbound (z : Cube d) (hz : z ∈ A) :
      (U.filter fun i => tr z (v i) ∉ A).card ≤ 2*s := by
    obtain ⟨_, hz₀, hz₁⟩ := Finset.mem_filter.mp (show z ∈ rising g (v j) from hz)
    have h₀ := hd z (by simp [hz₀, hz₁])
    have h₁ := hd (tr z (v j)) (by simp [tr_cancel, hz₀, hz₁])
    have hsub : (U.filter fun i => tr z (v i) ∉ A) ⊆ D z ∪ D (tr z (v j)) := by
      intro i hi
      obtain ⟨hiU, hiA⟩ := Finset.mem_filter.mp hi
      by_contra hm
      have h₀' : g (tr z (v i)) = g z := by
        by_contra he
        exact hm (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiU, he⟩))
      have h₁' : g (tr (tr z (v j)) (v i)) = g (tr z (v j)) := by
        by_contra he
        exact hm (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiU, he⟩))
      apply hiA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀'.trans hz₀,
        (congrArg g (swap_tr z (v i) (v j))).trans (h₁'.trans hz₁)⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  change (∑ i ∈ U, (A.filter fun z => tr z (v i) ∉ A).card) ≤ A.card * (2*s)
  simp_rw [card_filter_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _z ∈ A, 2*s := by
      apply Finset.sum_le_sum
      intro z hz
      rw [← card_filter_sum]
      exact hbound z hz
    _ = _ := by simp

theorem nonperiod_budget {d s b : ℕ} {I : Type} [DecidableEq I]
    (T : Finset I) (v : I → Cube d) (g : Cube d → Bool) (j : I) (hj : j ∈ T)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ s+1)
    (hgap : ∀ i ∈ T.erase j, (exits (rising g (v j)) (v i)).Nonempty →
      b ≤ (exits (rising g (v j)) (v i)).card) :
    ((T.erase j).filter fun i => (exits (rising g (v j)) (v i)).Nonempty).card * b ≤
      (rising g (v j)).card * (2*s) := by
  classical
  let U := T.erase j
  let E := fun i => exits (rising g (v j)) (v i)
  let B := U.filter fun i => (E i).Nonempty
  calc
    _ = ∑ _i ∈ B, b := by simp [B, E, U]
    _ ≤ ∑ i ∈ B, (E i).card := Finset.sum_le_sum fun i hi =>
      hgap i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i ∈ U, (E i).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
    _ ≤ _ := rising_exit_budget T v g j hj hs

end SyndromePacking
```
