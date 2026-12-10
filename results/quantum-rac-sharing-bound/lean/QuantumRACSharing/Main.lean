import QuantumRACSharing.Final
import QuantumRACSharing.Small
import QuantumRACSharing.Large

/-!
# The sharing bound for every n ≥ 8

`EllipsoidBound n` for every even `n ≥ 8`: `n = 8` from `Small`, even `10 ≤ n ≤ 98` from
`CertTable`, even `n ≥ 100` from `Large`. The odd sizes follow by deleting a coordinate, and
`sharing_at` turns the vector inequality into the bound `(S₁ + S₂)/2 ≤ S_C(n, 2)`.
-/

namespace QuantumRAC

theorem ellipsoidBound_ge8 : ∀ n : ℕ, 8 ≤ n → Even n → EllipsoidBound n := by
  intro n h8 he
  rcases Nat.lt_or_ge n 10 with h | h
  · have : n = 8 := by obtain ⟨r, hr⟩ := he; omega
    subst this; exact ellipsoidBound_8
  · rcases Nat.lt_or_ge n 100 with h' | h'
    · exact ellipsoidBound_mid (n := n) h (by obtain ⟨r, hr⟩ := he; omega) he
    · exact ellipsoidBound_large n h' he

theorem ellipsoidBound_ge8_all {n : ℕ} (h8 : 8 ≤ n) : EllipsoidBound n := by
  rcases Nat.even_or_odd n with he | ho
  · exact ellipsoidBound_ge8 n h8 he
  · obtain ⟨m, hm⟩ := ho
    have he : Even (2 * m) := even_two_mul m
    have hE := ellipsoidBound_odd (2 * m) (by omega) he (ellipsoidBound_ge8 (2 * m) (by omega) he)
    rw [hm]; exact hE

/-- **The sharing bound for every `n ≥ 8`.** -/
theorem sharingBound_ge8 :
    ∀ n : ℕ, 8 ≤ n → ∀ (ρ : (Fin n → Fin 2) → Op) (J : Op3)
      (M₁ M₂ : Fin n → Fin 2 → Op), (∀ x, IsState (ρ x)) → IsChannel J →
      (∀ y, IsMeasurement (M₁ y)) → (∀ y, IsMeasurement (M₂ y)) →
      (S₁ n ρ J M₁ + S₂ n ρ J M₂) / 2 ≤ classicalValue n := by
  intro n h8 ρ J M₁ M₂ hρ hJ h₁ h₂
  exact sharing_at (by omega) (ellipsoidBound_ge8_all h8) ρ J M₁ M₂ hρ hJ h₁ h₂

end QuantumRAC
