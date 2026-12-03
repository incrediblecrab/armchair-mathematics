```lean
namespace ForcingPriceFaces

open Matrix
open _root_.Problem.Problem (signedNeighbor)

variable {V : Type} [Fintype V] [DecidableEq V]

def deficit (B : Matrix V V ℚ) (x p : V → ℚ) (m : ℚ) (i : V) : ℚ :=
  m * x i - (B *ᵥ p) i

-- N z is the actual deletion matrix on the positive support of z,
-- padded to the original vertex set. Only positive sources are tested.
def FacesOK (N : (V → ℚ) → Matrix V V ℚ) : Prop :=
  ∀ z : V → ℚ, (∀ i, 0 ≤ z i) → (∃ d, z d = 0) → (∃ j, 0 < z j) →
    ∃ i, 0 < z i ∧ ((N z) *ᵥ z) i ≤ 0

private theorem budget_identity (M B T : Matrix V V ℚ) (x p : V → ℚ)
    (m : ℚ) (hMB : M * B = 1) (bal : ∀ i, (M *ᵥ x) i = 1) (i : V) :
    let z := deficit B x p m
    (T *ᵥ z) i = m - p i + ((T - M) *ᵥ z) i := by
  let z := deficit B x p m
  have he : z = (fun j => m * x j) - B *ᵥ p := rfl
  have hm : (M *ᵥ z) i = m - p i := by
    rw [he, mulVec_sub, mulVec_mulVec, hMB, one_mulVec]
    have hs : (∑ j, M i j * (m * x j)) = m * (M *ᵥ x) i := by
      change _ = m * ∑ j, M i j * x j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    change (∑ j, M i j * (m * x j)) - p i = _
    rw [hs, bal, mul_one]
  have hs : ((T - M) *ᵥ z) i = (T *ᵥ z) i - (M *ᵥ z) i := by
    change (∑ j, (T i j - M i j) * z j) =
      (∑ j, T i j * z j) - ∑ j, M i j * z j
    simp only [sub_mul, Finset.sum_sub_distrib]
  change (T *ᵥ z) i = m - p i + ((T - M) *ᵥ z) i
  linarith only [hm, hs]

-- This is an equivalence even with all private-second losses retained.
-- In particular, varying prices over the whole space is not a relaxation
-- of the strict obstruction search on proper induced supports.
theorem price_faces_iff (M B : Matrix V V ℚ) (N : (V → ℚ) → Matrix V V ℚ)
    (x : V → ℚ) (hMB : M * B = 1) (hBM : B * M = 1)
    (bal : ∀ i, (M *ᵥ x) i = 1) :
    FacesOK N ↔
      ∀ (p : V → ℚ) (m : ℚ), let z := deficit B x p m
        (∀ i, 0 ≤ z i) → (∃ d, z d = 0) → (∃ j, 0 < z j) →
        ∃ i, 0 < z i ∧ m + ((N z - M) *ᵥ z) i ≤ p i := by
  constructor
  · intro h p m hn hd hj
    obtain ⟨i, hi, hb⟩ := h (deficit B x p m) hn hd hj
    exact ⟨i, hi, by
      linarith only [hb, budget_identity M B (N (deficit B x p m)) x p m hMB bal i]⟩
  · intro test z hn hd hj
    let p : V → ℚ := M *ᵥ (fun i => -z i)
    have bp : B *ᵥ p = fun i => -z i := by
      dsimp only [p]
      rw [mulVec_mulVec, hBM, one_mulVec]
    have he : deficit B x p 0 = z := by
      funext i
      simp [deficit, bp]
    have H := test p 0
    dsimp only at H
    rw [he] at H
    obtain ⟨i, hi, hb⟩ := H hn hd hj
    have hh := budget_identity M B (N z) x p 0 hMB bal i
    dsimp only at hh
    rw [he] at hh
    exact ⟨i, hi, by linarith only [hb, hh]⟩

def active (r : V → V → Prop) (z : V → ℚ) (i j : V) : Prop :=
  0 < z i ∧ 0 < z j ∧ r i j

noncomputable def mat (r : V → V → Prop) : Matrix V V ℚ :=
  Matrix.of fun i j => (signedNeighbor r i j : ℚ)

private theorem surviving (r : V → V → Prop) (z : V → ℚ) {i j : V}
    (hi : 0 < z i) (hj : 0 < z j) :
    mat r i j ≤ mat (active r z) i j := by
  classical
  have hf : j ∈ firstNeighbors (active r z) i ↔ j ∈ firstNeighbors r i := by
    simp [firstNeighbors, active, hi, hj]
  have hs : j ∈ secondNeighbors (active r z) i → j ∈ secondNeighbors r i := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hne, hn, k, hik, hkj⟩
    exact ⟨hne, fun h => hn ⟨hi, hj, h⟩, k, hik.2.2, hkj.2.2⟩
  have h : signedNeighbor r i j ≤ signedNeighbor (active r z) i j := by
    simp only [signedNeighbor, hf]
    by_cases h : j ∈ secondNeighbors (active r z) i
    · simp [h, hs h]
    · by_cases s : j ∈ secondNeighbors r i <;> simp [h, s]
  change (signedNeighbor r i j : ℚ) ≤ (signedNeighbor (active r z) i j : ℚ)
  exact_mod_cast h

-- For positive x, the zero deficits are exactly the maximizers of
-- (B p)_j / x_j. Some NONmaximizer must itself carry price at least m,
-- plus its weighted cost of seconds lost through all the maximizers.
theorem nonpeak_pays (r : V → V → Prop) (B : Matrix V V ℚ) (x p : V → ℚ)
    (m : ℚ) (hMB : mat r * B = 1) (hBM : B * mat r = 1)
    (bal : ∀ i, (mat r *ᵥ x) i = 1)
    (localOK : FacesOK (fun z => mat (active r z)))
    (hn : ∀ i, 0 ≤ deficit B x p m i) (hd : ∃ d, deficit B x p m d = 0)
    (hj : ∃ j, 0 < deficit B x p m j) :
    let z := deficit B x p m
    ∃ i, 0 < z i ∧ m ≤ p i ∧ m + ((mat (active r z) - mat r) *ᵥ z) i ≤ p i := by
  let z := deficit B x p m
  obtain ⟨i, hi, hb⟩ :=
    (price_faces_iff (mat r) B (fun w => mat (active r w)) x hMB hBM bal).mp
      localOK p m hn hd hj
  have hc : 0 ≤ ((mat (active r z) - mat r) *ᵥ z) i := by
    change 0 ≤ ∑ j, (mat (active r z) i j - mat r i j) * z j
    apply Finset.sum_nonneg
    intro j _
    by_cases h : 0 < z j
    · exact mul_nonneg (sub_nonneg.mpr (surviving r z hi h)) (hn j)
    · simp [le_antisymm (le_of_not_gt h) (hn j) : z j = 0]
  change m + ((mat (active r z) - mat r) *ᵥ z) i ≤ p i at hb
  exact ⟨i, hi, by linarith only [hb, hc], hb⟩

end ForcingPriceFaces
```
