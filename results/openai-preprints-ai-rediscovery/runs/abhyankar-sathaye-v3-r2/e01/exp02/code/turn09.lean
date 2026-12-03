import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial in
theorem quadratic_presentation_rank_obstruction (a b c d e f : ℂ) :
    ∃ u v s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧
      (2*u + a)*s + b*t = 0 ∧
      (v + c)*s + (u + d)*t = 0 ∧
      e*s + (2*v + f)*t = 0 := by
  by_cases he : e = 0
  · subst e
    exact ⟨-a/2, -c, 1, 0, Or.inl one_ne_zero, by ring, by ring, by ring⟩
  let R : ℂ[X] := C e * X^3 + C (f - 2*c) * X^2 + C (a - 2*d) * X + C b
  have hc : R.coeff 3 = e := by
    simp only [R, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num
  have h3 : 3 ≤ R.natDegree :=
    le_natDegree_of_ne_zero (show R.coeff 3 ≠ 0 by rwa [hc])
  have hn : R.natDegree ≠ 0 := by omega
  have hR : R ≠ 0 := fun hz => he (by simpa [hz] using hc.symm)
  have hd : R.degree ≠ 0 := by
    rw [degree_eq_natDegree hR]
    exact_mod_cast hn
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root R hd
  have h : e*s^3 + (f - 2*c)*s^2 + (a - 2*d)*s + b = 0 := by
    simpa [Polynomial.IsRoot, R] using hs
  let v := -(e*s + f)/2
  refine ⟨-(v + c)*s - d, v, s, 1, Or.inr one_ne_zero, ?_, by ring, ?_⟩
  · dsimp [v]
    linear_combination h
  · dsimp [v]
    ring

theorem quadratic_injective_unspanned {ι : Type*}
    (A B C D E H : ι → ℂ) (p : ℂ → ℂ → ι → ℂ)
    (hp : ∀ u v i, p u v i =
      A i*u^2 + B i*u*v + C i*v^2 + D i*u + E i*v + H i)
    (hi : ∀ u v u' v', p u v = p u' v' → u = u' ∧ v = v') :
    ¬ ((∃ a c e : ℂ, ∀ i, D i = A i*a + B i*c + C i*e) ∧
       (∃ b d f : ℂ, ∀ i, E i = A i*b + B i*d + C i*f)) := by
  rintro ⟨⟨a, c, e, hD⟩, ⟨b, d, f, hE⟩⟩
  obtain ⟨u, v, s, t, hst, h₁, h₂, h₃⟩ :=
    quadratic_presentation_rank_obstruction a b c d e f
  have heq : p (u+s) (v+t) = p (u-s) (v-t) := by
    funext i
    simp only [hp, hD, hE]
    linear_combination 2 * A i * h₁ + 2 * B i * h₂ + 2 * C i * h₃
  obtain ⟨hs, ht⟩ := hi _ _ _ _ heq
  rcases hst with h | h
  · exact h (by linear_combination (1/2 : ℂ) * hs)
  · exact h (by linear_combination (1/2 : ℂ) * ht)

theorem quadratic_injective_affine_projection {ι : Type*}
    (A B C D E H : ι → ℂ) (p : ℂ → ℂ → ι → ℂ)
    (hp : ∀ u v i, p u v i =
      A i*u^2 + B i*u*v + C i*v^2 + D i*u + E i*v + H i)
    (hi : ∀ u v u' v', p u v = p u' v' → u = u' ∧ v = v') :
    ∃ (L : (ι → ℂ) →ₗ[ℂ] ℂ) (a b c : ℂ), (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ u v, L (p u v) = a*u + b*v + c := by
  classical
  let S : Submodule ℂ (ι → ℂ) := {
    carrier := {x | ∃ a b c : ℂ, ∀ i, x i = A i*a + B i*b + C i*c}
    zero_mem' := ⟨0, 0, 0, fun i => by simp⟩
    add_mem' := by
      rintro x y ⟨a, b, c, hx⟩ ⟨d, e, f, hy⟩
      refine ⟨a+d, b+e, c+f, fun i => ?_⟩
      change x i + y i = _
      rw [hx, hy]
      ring
    smul_mem' := by
      rintro k x ⟨a, b, c, hx⟩
      refine ⟨k*a, k*b, k*c, fun i => ?_⟩
      change k * x i = _
      rw [hx]
      ring }
  have hDE : ¬ (D ∈ S ∧ E ∈ S) := quadratic_injective_unspanned A B C D E H p hp hi
  have hA : A ∈ S := ⟨1, 0, 0, fun i => by simp⟩
  have hB : B ∈ S := ⟨0, 1, 0, fun i => by simp⟩
  have hC : C ∈ S := ⟨0, 0, 1, fun i => by simp⟩
  have separates (x : ι → ℂ) (hx : x ∉ S) :
      ∃ L : (ι → ℂ) →ₗ[ℂ] ℂ, (∀ y ∈ S, L y = 0) ∧ L x ≠ 0 := by
    let b := Module.Free.chooseBasis ℂ ((ι → ℂ) ⧸ S)
    have hq : S.mkQ x ≠ 0 := by
      intro hz
      have hmem : x ∈ LinearMap.ker S.mkQ := hz
      exact hx (by simpa only [Submodule.ker_mkQ] using hmem)
    have hn : b.repr (S.mkQ x) ≠ 0 := fun hz =>
      hq (b.repr.injective (hz.trans (map_zero b.repr).symm))
    obtain ⟨j, hj⟩ : ∃ j, b.repr (S.mkQ x) j ≠ 0 := by
      by_contra! hall
      apply hn
      apply Finsupp.ext
      intro j
      exact hall j
    refine ⟨(b.coord j).comp S.mkQ, ?_, hj⟩
    intro y hy
    have hy' : y ∈ LinearMap.ker S.mkQ := by simpa only [Submodule.ker_mkQ] using hy
    change b.coord j (S.mkQ y) = 0
    rw [show S.mkQ y = 0 from hy', map_zero]
  obtain ⟨L, hL, hab⟩ : ∃ L : (ι → ℂ) →ₗ[ℂ] ℂ,
      (∀ y ∈ S, L y = 0) ∧ (L D ≠ 0 ∨ L E ≠ 0) := by
    by_cases hd : D ∈ S
    · obtain ⟨L, hL, hne⟩ := separates E (fun he => hDE ⟨hd, he⟩)
      exact ⟨L, hL, Or.inr hne⟩
    · obtain ⟨L, hL, hne⟩ := separates D hd
      exact ⟨L, hL, Or.inl hne⟩
  refine ⟨L, L D, L E, L H, hab, fun u v => ?_⟩
  have pp : p u v = u^2 • A + (u*v) • B + v^2 • C + u • D + v • E + H := by
    funext i
    change p u v i = u^2*A i + (u*v)*B i + v^2*C i + u*D i + v*E i + H i
    rw [hp]
    ring
  rw [pp]
  simp only [map_add, map_smul, smul_eq_mul, hL A hA, hL B hB, hL C hC,
    mul_zero, zero_add] <;> ring



end Problem
