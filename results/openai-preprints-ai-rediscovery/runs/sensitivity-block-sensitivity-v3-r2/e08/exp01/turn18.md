```lean
namespace MixedCharge

variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

theorem transpose_count {V : Type} (A : Finset V) (R : I → V → Prop) [DecidableRel R] :
    (∑ j : I, (A.filter fun k => R j k).card) =
      ∑ k ∈ A, (Finset.univ.filter fun j => R j k).card := by
  calc
    _ = ∑ j : I, ∑ k ∈ A, if R j k then 1 else 0 := by simp
    _ = ∑ k ∈ A, ∑ j : I, if R j k then 1 else 0 := Finset.sum_comm
    _ = _ := by simp

theorem sum_charge (L : I → ℕ) (Q : I → I → ℕ) (c : ℕ)
    (H : ∀ i j, L i + L j ≤ 2*c + Q i j + Q j i) :
    Fintype.card I * (∑ i, L i) ≤
      c * Fintype.card I ^ 2 + ∑ i, ∑ j, Q i j := by
  let m := Fintype.card I
  have hr (i : I) : m * L i + (∑ j, L j) ≤ m * (2*c) + (∑ j, Q i j) + ∑ j, Q j i := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => H i j)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, m] using hh
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  have he : (∑ i, ∑ j, Q j i) = ∑ j, ∑ i, Q j i := Finset.sum_comm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, he, m] at hh
  nlinarith only [hh]

-- I: rejecting singleton coordinates; J: accepting singleton coordinates.
-- N and A: accepting pair-neighbors in I and J. Y and Z: accepting
-- extensions of {i,j} in I and J. A singleton-side neighbor is charged
-- only half as much as an N-neighbor; no bound on its own degree is needed.
theorem mixed_radius_three (N : I → Finset I) (A : I → Finset J)
    (Y : I → I → Finset I) (Z : I → I → Finset J)
    (hs : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (hy : ∀ i j, Y i j = Y j i) (hz : ∀ i j, Z i j = Z j i)
    (hd : ∀ i, (N i).card + (A i).card ≤ 3)
    (hr : ∀ i j, j ∉ N i → (Y i j).card + (Z i j).card ≤ 3)
    (hb : ∀ i k, k ∈ N i → (Finset.univ.filter fun j => k ∉ Y i j).card ≤ 1)
    (ha : ∀ i s, s ∈ A i → (Finset.univ.filter fun j => s ∉ Z i j).card ≤ 3) :
    Fintype.card I * (2 * (∑ i, (N i).card) + ∑ i, (A i).card) ≤
      3 * Fintype.card I ^ 2 + 8 * (∑ i, (N i).card) + 3 * ∑ i, (A i).card := by
  let C := fun i j : I => (N i).filter fun k => k ∈ N j
  let D := fun i j : I => (N i).filter fun k => k ∉ Y i j
  let F := fun i j : I => (A i).filter fun k => k ∉ Z i j
  let Q := fun i j : I => (if j ∈ N i then 3 else 0) +
    (C i j).card + 2*(D i j).card + (F i j).card
  let L := fun i : I => 2*(N i).card + (A i).card
  have hc (i : I) : (∑ j, (C i j).card) ≤ 3*(N i).card := by
    dsimp only [C]
    rw [transpose_count (N i) (fun j k => k ∈ N j)]
    have he (k : I) : (Finset.univ.filter fun j => k ∈ N j) = N k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hs k j
    simp only [he]
    calc
      _ ≤ ∑ _k ∈ N i, 3 := Finset.sum_le_sum (fun k _ => by have := hd k; omega)
      _ = _ := by simp [Nat.mul_comm]
  have hD (i : I) : (∑ j, (D i j).card) ≤ (N i).card := by
    dsimp only [D]
    rw [transpose_count (N i) (fun j k => k ∉ Y i j)]
    simpa using Finset.sum_le_sum (s := N i) (g := fun _ => 1) (hb i)
  have hF (i : I) : (∑ j, (F i j).card) ≤ 3*(A i).card := by
    dsimp only [F]
    rw [transpose_count (A i) (fun j k => k ∉ Z i j)]
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := A i) (g := fun _ => 3) (ha i)
  have hQ (i : I) : (∑ j, Q i j) ≤ 8*(N i).card + 3*(A i).card := by
    have he : (∑ j : I, if j ∈ N i then 3 else 0) = 3*(N i).card := by simp [Nat.mul_comm]
    simp only [Q, Finset.sum_add_distrib, ← Finset.mul_sum, he]
    have := hc i
    have := hD i
    have := hF i
    omega
  have card_split {V : Type} [DecidableEq V] (B T : Finset V) :
      B.card ≤ T.card + (B.filter fun k => k ∉ T).card := by
    have hsub : B ⊆ T ∪ (B.filter fun k => k ∉ T) := by
      intro k hk
      by_cases h : k ∈ T
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk,h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have H (i j : I) : L i + L j ≤ 2*3 + Q i j + Q j i := by
    have hj := hd j
    have hi := hd i
    by_cases h : j ∈ N i
    · have h' := (hs i j).mpr h
      simp only [L, Q, if_pos h, if_pos h']
      omega
    have h' : i ∉ N j := fun hh => h ((hs i j).mp hh)
    have hcap := hr i j h
    have hAi : (A i).card ≤ (Z i j).card + (F i j).card := card_split _ _
    have hAj : (A j).card ≤ (Z i j).card + (F j i).card := by
      rw [hz i j]
      exact card_split _ _
    have hsub : N i ∪ N j ⊆ (Y i j ∪ D i j) ∪ D j i := by
      intro k hk
      by_cases hY : k ∈ Y i j
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hY)
      rcases Finset.mem_union.mp hk with hki | hkj
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hki, hY⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hkj, by rwa [← hy i j]⟩)
    have he (u v : I) : C u v = N u ∩ N v := by ext k; simp [C]
    have hcommon : (C j i).card = (C i j).card := by rw [he, he, Finset.inter_comm]
    have hu := Finset.card_union_add_card_inter (N i) (N j)
    rw [← he] at hu
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_union_le (Y i j ∪ D i j) (D j i)
    have h₃ := Finset.card_union_le (Y i j) (D i j)
    simp only [L, Q, if_neg h, if_neg h', hcommon]
    omega
  have htot := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hQ i)
  have hcharge := sum_charge L Q 3 H
  simp only [L, Finset.sum_add_distrib, ← Finset.mul_sum] at hcharge htot
  omega

-- D = sum of pair degrees = 2e, G = total number of accepting mixed
-- pairs. Projection gives 2m ≤ D+6h, and singleton budgets give hm ≤ G+3h.
-- This excludes h=0,1,2 without fractional half-integrality, the
-- seven-pair obstruction, SAT, extremality, or pair-graph enumeration.
theorem mixed_dimension (h m D G : ℤ)
    (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hp : 2*m ≤ D+6*h) (hg : h*m ≤ G+3*h)
    (hc : m*(2*D+G) ≤ 3*m^2 + 8*D + 3*G) : m+2*h ≤ 18 := by
  by_contra! hbig
  have hm : 15 ≤ m := by omega
  have h₁ := mul_nonneg (show 0 ≤ 2*m-8 by omega) (show 0 ≤ D+6*h-2*m by omega)
  have h₂ := mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ G+3*h-h*m by omega)
  interval_cases h
  · nlinarith only [hc, h₁, h₂, mul_pos (show 0 < m by omega) (show 0 < m-16 by omega)]
  · nlinarith only [hc, h₁, h₂, mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-17 by omega)]
  · nlinarith only [hc, h₁, h₂, sq_nonneg (m-15), hm]

end MixedCharge
```
