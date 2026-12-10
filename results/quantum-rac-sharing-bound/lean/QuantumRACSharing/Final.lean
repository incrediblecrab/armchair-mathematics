import QuantumRACSharing.CertTable

/-!
# The sharing bound for 10 ≤ n ≤ 99

`sharing_at` turns the vector inequality at one size into the bound of `SharingBound` at that size.
With the certificates of `CertTable` for even `10 ≤ n ≤ 98` and the deletion step for odd `n`, the
bound `(S₁ + S₂)/2 ≤ S_C(n, 2)` holds for every `10 ≤ n ≤ 99` and every parallel qubit strategy.
-/

namespace QuantumRAC

/-- The vector inequality at size `n` gives the sharing bound at size `n`. -/
theorem sharing_at {n : ℕ} (hn : 0 < n) (hE : EllipsoidBound n) (ρ : (Fin n → Fin 2) → Op)
    (J : Op3) (M₁ M₂ : Fin n → Fin 2 → Op) (hρ : ∀ x, IsState (ρ x)) (hJ : IsChannel J)
    (h₁ : ∀ y, IsMeasurement (M₁ y)) (h₂ : ∀ y, IsMeasurement (M₂ y)) :
    (S₁ n ρ J M₁ + S₂ n ρ J M₂) / 2 ≤ classicalValue n := by
  obtain ⟨o₁, o₂, ho₁, ho₂, hscore⟩ := reduction hn ρ J M₁ M₂ hρ hJ h₁ h₂
  have hgeom := meanNorm_le_beta hE (transfer1 J) (transfer2 J) (channelConstraint hJ) o₁ o₂
    ho₁ ho₂
  calc
    _ ≤ _ := hscore
    _ ≤ 1 / 2 + beta n / (2 * n) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hgeom (by positivity))
    _ = classicalValue n := classicalValue_eq n hn

theorem ellipsoidBound_10_99 {n : ℕ} (h10 : 10 ≤ n) (h99 : n ≤ 99) : EllipsoidBound n := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨r, hr⟩ := he
    exact ellipsoidBound_mid h10 (by omega) ⟨r, hr⟩
  · obtain ⟨m, hm⟩ := ho
    have he : Even (2 * m) := even_two_mul m
    have hE := ellipsoidBound_odd (2 * m) (by omega) he
      (ellipsoidBound_mid (by omega) (by omega) he)
    rw [hm]
    exact hE

/-- **The sharing bound for `10 ≤ n ≤ 99`.** For every parallel qubit strategy for the `(n, 2)`
random access code with two receivers, `(S₁ + S₂)/2 ≤ S_C(n, 2)`. -/
theorem sharingBound_10_99 :
    ∀ n : ℕ, 10 ≤ n → n ≤ 99 → ∀ (ρ : (Fin n → Fin 2) → Op) (J : Op3)
      (M₁ M₂ : Fin n → Fin 2 → Op), (∀ x, IsState (ρ x)) → IsChannel J →
      (∀ y, IsMeasurement (M₁ y)) → (∀ y, IsMeasurement (M₂ y)) →
      (S₁ n ρ J M₁ + S₂ n ρ J M₂) / 2 ≤ classicalValue n := by
  intro n h10 h99 ρ J M₁ M₂ hρ hJ h₁ h₂
  exact sharing_at (by omega) (ellipsoidBound_10_99 h10 h99) ρ J M₁ M₂ hρ hJ h₁ h₂

/-- For `10 ≤ n ≤ 99` the two receivers cannot both exceed the classical value. -/
theorem noSharedAdvantage_10_99 :
    ∀ n : ℕ, 10 ≤ n → n ≤ 99 → ∀ (ρ : (Fin n → Fin 2) → Op) (J : Op3)
      (M₁ M₂ : Fin n → Fin 2 → Op), (∀ x, IsState (ρ x)) → IsChannel J →
      (∀ y, IsMeasurement (M₁ y)) → (∀ y, IsMeasurement (M₂ y)) →
      ¬ (classicalValue n < S₁ n ρ J M₁ ∧ classicalValue n < S₂ n ρ J M₂) := by
  intro n h10 h99 ρ J M₁ M₂ hρ hJ h₁ h₂ ⟨a, b⟩
  have := sharingBound_10_99 n h10 h99 ρ J M₁ M₂ hρ hJ h₁ h₂
  linarith

end QuantumRAC
