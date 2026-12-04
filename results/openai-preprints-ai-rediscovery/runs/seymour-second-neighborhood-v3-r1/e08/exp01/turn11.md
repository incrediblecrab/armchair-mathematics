```lean
namespace BatchRefit

open Matrix

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]

private theorem left_nonpos {J K : Type} [Fintype J] (z : J → ℚ)
    (T : Matrix J K ℚ) (hz : ∀ j, z j ≤ 0) (hT : ∀ j k, 0 ≤ T j k) (k : K) :
    (z ᵥ* T) k ≤ 0 :=
  Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hz j) (hT j k)

theorem projected_dual [DecidableEq I]
    (M B : Matrix V V ℚ) (U Q : Matrix V I ℚ) (A : Matrix I I ℚ)
    (hMB : M * B = 1) (hB : ∀ i j, 0 ≤ B i j) (hU : ∀ i j, 0 ≤ U i j)
    (y : V → ℚ) (hy : ∀ i, 0 ≤ y i) (hpos : ∃ i, 0 < y i)
    (hd : ∀ j, (y ᵥ* (M + U * A * Q.transpose)) j ≤ 0) :
    let z := y ᵥ* U
    (∀ i, 0 ≤ z i) ∧ (∃ i, 0 < z i) ∧
    (∀ k, y k + ((z ᵥ* A) ᵥ* (Q.transpose * B)) k ≤ 0) ∧
    (∀ k, (z ᵥ* (1 + A * (Q.transpose * B * U))) k ≤ 0) := by
  let z := y ᵥ* U
  have hz (i : I) : 0 ≤ z i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hy j) (hU j i)
  have he : (y ᵥ* (M + U * A * Q.transpose)) ᵥ* B =
      y + (z ᵥ* A) ᵥ* (Q.transpose * B) := by
    rw [vecMul_vecMul, add_mul, hMB, vecMul_add, vecMul_one]
    simp only [z, vecMul_vecMul, Matrix.mul_assoc]
  have hfull (k : V) : (y + (z ᵥ* A) ᵥ* (Q.transpose * B)) k ≤ 0 := by
    rw [← he]
    exact left_nonpos _ B hd hB k
  refine ⟨hz, ?_, hfull, ?_⟩
  · by_contra! h
    have e : z = 0 := funext fun i => le_antisymm (h i) (hz i)
    obtain ⟨k, hk⟩ := hpos
    have hh := hfull k
    simp [e] at hh
    exact hk.not_ge hh
  · intro k
    have hh := left_nonpos _ U hfull hU k
    simpa only [add_vecMul, vecMul_vecMul, vecMul_add, vecMul_one, Matrix.mul_assoc, z]
      using hh

section CommonWeights

variable [DecidableEq I]

def row (s : Equiv.Perm I) (H : Finset I) (g c w : I → ℚ) (i : I) : ℚ :=
  g i + (if i ∈ H then c i * w i else 0) -
    (if i ∈ H ∨ s i ∈ H then w (s i) else 0)

theorem first_in_run (s : Equiv.Perm I) (H : Finset I) (g c w : I → ℚ)
    (hg : ∀ i, 0 < g i) (hb : ∀ i, 0 < row s H g c w i)
    (j : I) (hj : j ∈ H) (hp : s.symm j ∉ H) :
    ∀ i, 0 < row s {j} g c w i := by
  intro i
  by_cases e : i = j
  · subst i
    simpa [row, hj] using hb j
  · by_cases f : s i = j
    · have hnot : i ∉ H := by simpa [← f] using hp
      simpa [row, e, f, hnot, hj] using hb i
    · simpa [row, e, f] using hg i

theorem proper_common_reduces (s : Equiv.Perm I)
    (cycle : ∀ i j : I, ∃ n : ℕ, (s^[n]) i = j)
    (H : Finset I) (hn : H.Nonempty) (hp : H ≠ Finset.univ)
    (g c w : I → ℚ) (hg : ∀ i, 0 < g i) (hb : ∀ i, 0 < row s H g c w i) :
    ∃ j ∈ H, ∀ i, 0 < row s {j} g c w i := by
  classical
  by_cases h : ∃ j ∈ H, s.symm j ∉ H
  · obtain ⟨j, hj, hjp⟩ := h
    exact ⟨j, hj, first_in_run s H g c w hg hb j hj hjp⟩
  · push Not at h
    have back (i : I) : s i ∈ H → i ∈ H := fun hi => by simpa using h (s i) hi
    have walk (n : ℕ) (i : I) : (s^[n]) i ∈ H → i ∈ H := by
      induction n generalizing i with
      | zero => exact id
      | succ n ih =>
        intro hi
        exact back i (ih (s i) (by simpa only [Function.iterate_succ_apply] using hi))
    exfalso
    apply hp
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨j, hj⟩ := hn
    obtain ⟨n, he⟩ := cycle i j
    exact walk n i (by rwa [he])

end CommonWeights
end BatchRefit
```
