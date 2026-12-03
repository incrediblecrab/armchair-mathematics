```lean
namespace OneVertexTransfer

open _root_.Problem.Problem

variable {V : Type} [Fintype V]

theorem blocking_row (A : V → V → ℚ) (x : V → ℚ)
    (hx : ∀ i, 0 < x i)
    (hsupport : ∀ u : V → ℚ, (∀ j, 0 ≤ u j) →
      (∀ i, 0 < ∑ j, A i j * u j) → ∀ j, 0 < u j)
    {s t : V} (hst : s ≠ t) (k : ℚ) (hk : 0 ≤ k) :
    ∃ i, (∑ j, A i j * x j) + A i t * k ≤ A i s * x s := by
  classical
  let u (j : V) := (x j - (if j = s then x s else 0)) + (if j = t then k else 0)
  have hu (j : V) : 0 ≤ u j := by
    apply add_nonneg
    · by_cases h : j = s
      · simp [h]
      · simpa [h] using (hx j).le
    · split
      · exact hk
      · exact le_rfl
  have he (i : V) :
      (∑ j, A i j * u j) = (∑ j, A i j * x j) - A i s * x s + A i t * k := by
    simp [u, mul_add, mul_sub, mul_ite, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  by_contra! h
  have hp := hsupport u hu (fun i => by rw [he]; linarith only [h i]) s
  simpa [u, hst] using hp

theorem nested_blockers (a b g : V → ℚ) (m : ℚ) (hm : 0 < m)
    (hg : ∀ i, 0 < g i)
    (ha : ∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1)
    (hb : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1)
    (hnest : ∀ i, a i = 1 → b i = 1)
    (hblock : ∀ k : ℚ, 0 ≤ k → ∃ i, g i + b i * k ≤ a i * m) :
    ∃ i j, a i = 1 ∧ b i = 1 ∧ a j = 0 ∧ b j = -1 ∧ g i + g j ≤ m := by
  classical
  obtain ⟨i₀, h₀⟩ := hblock 0 le_rfl
  simp only [mul_zero, add_zero] at h₀
  have hai : a i₀ = 1 := by
    rcases ha i₀ with h | h | h
    · rw [h] at h₀; linarith [hg i₀]
    · rw [h] at h₀; linarith [hg i₀]
    · exact h
  obtain ⟨j₀, hₘ⟩ := hblock m hm.le
  have habj : a j₀ = 0 ∧ b j₀ = -1 := by
    by_cases h : a j₀ = 1
    · rw [h, hnest j₀ h] at hₘ
      linarith [hg j₀]
    · rcases ha j₀ with p | p | p <;> rcases hb j₀ with q | q | q <;>
        first | exact ⟨p, q⟩ | exact (h p).elim | (rw [p, q] at hₘ; linarith [hg j₀])
  let I := Finset.univ.filter (fun i => a i = 1)
  let J := Finset.univ.filter (fun j => a j = 0 ∧ b j = -1)
  have memI (i : V) : i ∈ I ↔ a i = 1 := by simp [I]
  have memJ (j : V) : j ∈ J ↔ a j = 0 ∧ b j = -1 := by simp [J]
  obtain ⟨i, hi, him⟩ := Finset.exists_min_image I g ⟨i₀, (memI _).mpr hai⟩
  obtain ⟨j, hj, hjm⟩ := Finset.exists_min_image J g ⟨j₀, (memJ _).mpr habj⟩
  have hgi : g i ≤ m := (him i₀ ((memI _).mpr hai)).trans (by simpa [hai] using h₀)
  have hgj : g j ≤ m := by
    have hh := hjm j₀ ((memJ _).mpr habj)
    rw [habj.1, habj.2] at hₘ
    linarith
  refine ⟨i, j, (memI _).mp hi, hnest i ((memI _).mp hi),
    ((memJ _).mp hj).1, ((memJ _).mp hj).2, ?_⟩
  by_contra! hsum
  let k := (m - g i + g j) / 2
  have hk : 0 ≤ k := by dsimp [k]; linarith [hg j]
  have hki : m - g i < k := by dsimp [k]; linarith
  have hkj : k < g j := by dsimp [k]; linarith
  obtain ⟨q, hq⟩ := hblock k hk
  rcases ha q with p | p | p
  · rcases hb q with h | h | h <;> rw [p, h] at hq <;> linarith [hg q]
  · rcases hb q with h | h | h
    · have hh := hjm q ((memJ _).mpr ⟨p, h⟩)
      rw [p, h] at hq
      linarith
    · rw [p, h] at hq; linarith [hg q]
    · rw [p, h] at hq; linarith [hg q]
  · have hh := him q ((memI _).mpr p)
    rw [p, hnest q p] at hq
    linarith

noncomputable abbrev coeff (r : V → V → Prop) (i j : V) : ℚ :=
  (signedNeighbor r i j : ℚ)

noncomputable def margin (r : V → V → Prop) (x : V → ℚ) (i : V) : ℚ :=
  ∑ j, coeff r i j * x j

theorem coeff_spec (r : V → V → Prop) (i j : V) :
    (coeff r i j = -1 ∨ coeff r i j = 0 ∨ coeff r i j = 1) ∧
    (coeff r i j = 1 ↔ r i j) ∧
    (coeff r i j = -1 ↔ j ∈ secondNeighbors r i) := by
  classical
  by_cases hf : r i j
  · have hs : j ∉ secondNeighbors r i := by simp [secondNeighbors, hf]
    simp [coeff, signedNeighbor, firstNeighbors, hf, hs]
  · by_cases hs : j ∈ secondNeighbors r i <;>
      simp [coeff, signedNeighbor, firstNeighbors, hf, hs]

theorem nested_incoming_inequality (r : V → V → Prop) (x : V → ℚ)
    (hx : ∀ i, 0 < x i) (hg : ∀ i, 0 < margin r x i)
    (hsupport : ∀ u : V → ℚ, (∀ j, 0 ≤ u j) →
      (∀ i, 0 < margin r u i) → ∀ j, 0 < u j)
    {s t : V} (hst : s ≠ t) (hnest : ∀ i, r i s → r i t) :
    ∃ i j, r i s ∧ r i t ∧ ¬ r j s ∧ s ∉ secondNeighbors r j ∧
      t ∈ secondNeighbors r j ∧ margin r x i + margin r x j ≤ x s := by
  obtain ⟨i, j, his, hit, hjs, hjt, hsum⟩ := nested_blockers
    (fun q => coeff r q s) (fun q => coeff r q t) (margin r x) (x s) (hx s) hg
    (fun q => (coeff_spec r q s).1) (fun q => (coeff_spec r q t).1)
    (fun q h => (coeff_spec r q t).2.1.mpr (hnest q ((coeff_spec r q s).2.1.mp h)))
    (blocking_row (coeff r) x hx hsupport hst)
  refine ⟨i, j, (coeff_spec r i s).2.1.mp his, (coeff_spec r i t).2.1.mp hit,
    ?_, ?_, (coeff_spec r j t).2.2.mp hjt, hsum⟩
  · intro h
    have he := (coeff_spec r j s).2.1.mpr h
    linarith only [he, hjs]
  · intro h
    have he := (coeff_spec r j s).2.2.mpr h
    linarith only [he, hjs]

end OneVertexTransfer
```
