```lean
namespace SixFields
open MvPolynomial
noncomputable section

abbrev S := MvPolynomial (Fin 7) ℂ
abbrev v (i : Fin 7) : S := X i
def a : S := v 0 * v 2 - v 1 * v 1
def b : S := v 0 * v 3 * v 3 - (v 1 + v 1) * v 2 * v 3 + v 2 * v 2 * v 2
def r : S := v 0 * v 3 - v 1 * v 2
def F : S := a * v 5 + b * v 6 - v 4 - r * v 4 * v 4
abbrev I : Ideal S := Ideal.span {F}
abbrev A := S ⧸ I
abbrev π : S →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I

def t₀ : S := a * v 4 + b * v 5
def enc : Fin 7 → S :=
  ![v 0, v 1, v 2, v 3, t₀, (1+r*t₀)*v 4 + b*v 6, (1+r*t₀)*v 5 - a*v 6]
def chart : S →ₐ[ℂ] S := aeval enc
theorem chart_X (j : Fin 7) : chart (v j) = enc j := aeval_X _ _
theorem chart_a : chart a = a := by simp [a, chart_X, enc]
theorem chart_b : chart b = b := by simp [b, chart_X, enc]
theorem chart_r : chart r = r := by simp [r, chart_X, enc]
theorem chart_F : chart F = 0 := by
  simp [F, chart_a, chart_b, chart_r, chart_X, enc, t₀]
  ring

theorem chart_zero {p : S} (hp : π p = 0) : chart p = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
  rw [map_mul, chart_F, zero_mul]

def α : S := -(v 2 * v 2 * v 4 * v 4)
def β : S := v 0 * v 4 * v 4
def u₁ : S := (1-r*v 4)*v 5 + α*v 4
def v₁ : S := (1-r*v 4)*v 6 + β*v 4
def w₁ : S := β*v 5 - α*v 6
def dec : Fin 7 → S := ![v 0, v 1, v 2, v 3, u₁, v₁, w₁]
def back : S →ₐ[ℂ] A := aeval (fun j => π (dec j))
theorem back_X (j : Fin 7) : back (v j) = π (dec j) := aeval_X _ _
theorem back_a : back a = π a := by simp [a, back_X, dec]
theorem back_b : back b = π b := by simp [b, back_X, dec]
theorem back_r : back r = π r := by simp [r, back_X, dec]

theorem decoder_id {R : Type*} [CommRing R] (a b r T U V α β : R)
    (hF : a*U + b*V = (1+r*T)*T) (hs : a*α + b*β = (r*T)^2) :
    let u := (1-r*T)*U + α*T
    let v := (1-r*T)*V + β*T
    let w := β*U - α*V
    a*u+b*v = T ∧ (1+r*T)*u+b*w = U ∧ (1+r*T)*v-a*w = V := by
  dsimp only
  constructor
  · linear_combination (1-r*T)*hF + T*hs
  constructor
  · linear_combination U*hs - α*hF
  · linear_combination V*hs - β*hF

set_option maxHeartbeats 1200000 in
theorem dec_eqs :
    π a * π u₁ + π b * π v₁ = π (v 4) ∧
    (1+π r*π (v 4))*π u₁ + π b*π w₁ = π (v 5) ∧
    (1+π r*π (v 4))*π v₁ - π a*π w₁ = π (v 6) := by
  have hf : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton F))
  have hf' : π a * π (v 5) + π b * π (v 6) = (1+π r*π (v 4))*π (v 4) := by
    simp only [F, map_sub, map_add, map_mul] at hf
    linear_combination hf
  have hs : a*α + b*β = (r*v 4)^2 := by unfold a b r α β; ring
  have hs' := congrArg π hs
  simp only [map_add, map_mul, map_pow] at hs'
  simpa only [u₁, v₁, w₁, map_sub, map_one, map_mul, map_add] using
    decoder_id _ _ _ _ _ _ _ _ hf' hs'

theorem back_t : back t₀ = π (v 4) := by
  rw [t₀, map_add, map_mul, map_mul, back_a, back_b, back_X, back_X]
  exact dec_eqs.1

set_option maxHeartbeats 1000000 in
theorem back_chart : back.comp chart = π := by
  apply MvPolynomial.algHom_ext
  intro j
  change back (chart (v j)) = π (v j)
  rw [chart_X]
  fin_cases j
  · exact back_X 0
  · exact back_X 1
  · exact back_X 2
  · exact back_X 3
  · exact back_t
  · change back ((1+r*t₀)*v 4 + b*v 6) = _
    simp only [map_add, map_one, map_mul, back_r, back_t, back_b, back_X]
    exact dec_eqs.2.1
  · change back ((1+r*t₀)*v 5 - a*v 6) = _
    simp only [map_sub, map_add, map_one, map_mul, back_r, back_t, back_a, back_X]
    exact dec_eqs.2.2

theorem chart_reflects_constants (p : S) (c : ℂ) (h : chart p = C c) :
    π p = algebraMap ℂ A c := by
  calc
    π p = (back.comp chart) p := by rw [back_chart]
    _ = back (C c) := congrArg back h
    _ = algebraMap ℂ A c := back.commutes c

theorem constant_of_partials {ι : Type} (p : MvPolynomial ι ℂ)
    (hp : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext d
  by_cases hd : d = 0
  · simp [hd]
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hd (Finsupp.ext h)
  let m := d - Finsupp.single i 1
  have hm : m + Finsupp.single i 1 = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have he := congrArg (MvPolynomial.coeff m) (hp i)
  rw [coeff_pderiv, hm] at he
  have hz : p.coeff d = 0 := (mul_eq_zero.mp he).resolve_right (by positivity)
  simp [hz, coeff_C, Ne.symm hd]

end
end SixFields
```
