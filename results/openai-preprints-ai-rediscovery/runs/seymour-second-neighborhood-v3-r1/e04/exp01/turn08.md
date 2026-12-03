```lean
namespace CleanIncoming

variable {V : Type} [Fintype V]

def act (A : V → V → ℚ) (x : V → ℚ) (i : V) := ∑ j, A i j * x j

-- T consists only of deleted tails with no private second target.
-- The other deleted tails need not have this property.
theorem clean_capacity_iff [DecidableEq V] (T : Finset V) (u : V)
    (B D : V → V → ℚ) (c : V → ℚ)
    (hB : ∀ i j, 0 ≤ B i j) (hc : ∀ i ∈ T, 0 < c i)
    (hD : ∀ i ∈ T, ∀ j, D i j = if j = u then c i else 0) :
    (1 ≤ ∑ i ∈ T, B u i * c i) ↔
      ∃ α : V → ℚ, (∀ i, 0 ≤ α i) ∧ (∀ i ∉ T, α i = 0) ∧
        (∃ i ∈ T, 0 < α i) ∧
        (∀ j, α j ≤ ∑ i ∈ T, α i * act D (fun k => B k j) i) ∧
        (∀ β z : V → ℚ, β u ≤ z u →
          (∑ i ∈ T, α i * act D β i) ≤ ∑ i ∈ T, α i * act D z i) := by
  classical
  have row (x : V → ℚ) (i : V) (hi : i ∈ T) : act D x i = c i * x u := by
    simp [act, hD i hi, ite_mul]
  have pairing (α x : V → ℚ) :
      (∑ i ∈ T, α i * act D x i) = (∑ i ∈ T, α i * c i) * x u := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [row x i hi, mul_assoc]
  constructor
  · intro h
    let α : V → ℚ := fun i => if i ∈ T then B u i else 0
    have onT (i : V) (hi : i ∈ T) : α i = B u i := if_pos hi
    have mass : 1 ≤ ∑ i ∈ T, α i * c i := by
      convert h using 1
      exact Finset.sum_congr rfl fun i hi => by rw [onT i hi]
    have hα (i : V) : 0 ≤ α i := by by_cases hi : i ∈ T <;> simp [α, hi, hB]
    refine ⟨α, hα, fun i hi => if_neg hi, ?_, ?_, ?_⟩
    · by_contra! hz
      have hzero : (∑ i ∈ T, α i * c i) = 0 := Finset.sum_eq_zero fun i hi => by
        rw [le_antisymm (hz i hi) (hα i), zero_mul]
      linarith
    · intro j
      rw [pairing]
      calc
        α j ≤ B u j := by by_cases hj : j ∈ T <;> simp [α, hj, hB]
        _ ≤ _ := le_mul_of_one_le_left (hB u j) mass
    · intro β z hz
      rw [pairing, pairing]
      exact mul_le_mul_of_nonneg_left hz (by linarith)
  · rintro ⟨α, hα, _, ⟨i, hi, hp⟩, hcol, _⟩
    let a := ∑ k ∈ T, α k * c k
    have ha : 0 < a := Finset.sum_pos'
      (fun k hk => mul_nonneg (hα k) (hc k hk).le) ⟨i, hi, mul_pos hp (hc i hi)⟩
    have hsum : a ≤ a * (∑ k ∈ T, B u k * c k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have h := hcol k
      rw [pairing] at h
      simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right h (hc k hk).le
    exact (le_mul_iff_one_le_right ha).mp hsum

-- When *all* deleted tails are clean, the reverse cut at u already
-- supplies the capacity, so no additional interval obstruction is possible.
theorem capacity_of_reverse (H : Finset V) (u : V) (B : V → V → ℚ) (c : V → ℚ)
    (hB : ∀ i, 0 ≤ B u i) (hout : ∀ i ∉ H, c i ≤ 0)
    (hcut : 1 ≤ ∑ i, B u i * c i) : 1 ≤ ∑ i ∈ H, B u i * c i := by
  classical
  apply hcut.trans
  calc
    (∑ i, B u i * c i) ≤ ∑ i, if i ∈ H then B u i * c i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ H
      · simp [hi]
      · simpa [hi] using mul_nonpos_of_nonneg_of_nonpos (hB i) (hout i hi)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

-- A clean arc can fail its singleton capacity after adding a second
-- deletion only at its unique transitive witness.
def survives (r : V → V → Prop) (i u : V) (H : Finset V) : Prop :=
  ∃ k, r i k ∧ r k u ∧ k ∉ H

noncomputable def coeff (r : V → V → Prop) (i u : V) (H : Finset V) : ℚ := by
  classical
  exact if survives r i u H then 2 else 1

theorem only_dangerous_partner [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) {v u w : V} (b : ℚ)
    (hs : 1 ≤ b * coeff r v u {v})
    (hp : b * coeff r v u {v,w} < 1) :
    r v w ∧ r w u ∧ (∀ k, r v k → r k u → k = w) ∧ 1/2 ≤ b ∧ b < 1 := by
  classical
  by_cases hl : survives r v u {v,w}
  · obtain ⟨k, hvk, hku, hk⟩ := hl
    have h1 : survives r v u {v} := ⟨k, hvk, hku, by
      intro h; exact hk (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
    have h2 : survives r v u {v,w} := ⟨k, hvk, hku, hk⟩
    simp [coeff, h1, h2] at hs hp
    linarith
  · by_cases h1 : survives r v u {v}
    · have huniq (k : V) (hvk : r v k) (hku : r k u) : k = w := by
        by_contra hne
        have hnv : k ≠ v := fun h => hr.loopless v (h ▸ hvk)
        exact hl ⟨k, hvk, hku, by simp [hnv, hne]⟩
      have he : r v w ∧ r w u := by
        obtain ⟨k, hvk, hku, _⟩ := h1
        obtain rfl := huniq k hvk hku
        exact ⟨hvk, hku⟩
      simp [coeff, h1, hl] at hs hp
      exact ⟨he.1, he.2, huniq, by linarith, by linarith⟩
    · simp [coeff, h1, hl] at hs hp
      linarith

end CleanIncoming
```
