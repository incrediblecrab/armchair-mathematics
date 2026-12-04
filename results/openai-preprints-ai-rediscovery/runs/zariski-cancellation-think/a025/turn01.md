```lean
namespace SixfoldTransverseSection

open MvPolynomial

noncomputable section

abbrev B := Polynomial (Polynomial ℂ)
abbrev Plane := MvPolynomial (Fin 2) B

def s : B := Polynomial.X
def t : B := Polynomial.C Polynomial.X

/-
On the sixfold section x=1, y=0, z=s, h=t, set u=U+s²V.
The equation becomes su+t²V=T+tT². Setting
v=V+(T²-tV)(su+T) gives T=su-t(su)²+t²v; conversely
V=v+(tv-(su)²)(T+su). Thus the section is a polynomial plane
over B. We obstruct making its distinguished T affine-linear,
rather than claiming the section itself is nonpolynomial.
-/
def distinguished : Plane :=
  C s * X 0 - C (t * s ^ 2) * (X 0 * X 0) + C (t ^ 2) * X 1

abbrev du (p : Plane) := pderiv (0 : Fin 2) p
abbrev dv (p : Plane) := pderiv (1 : Fin 2) p

def jac (f g : Plane) : Plane := du f * dv g - dv f * du g

private def drift (p : Plane) : Plane :=
  C (t ^ 2) * du p - (C s - C (2 * t * s ^ 2) * X 0) * dv p

private abbrev atS0 : B →+* Polynomial ℂ := Polynomial.constantCoeff
private abbrev atOrigin : Plane →+* B := eval (0 : Fin 2 → B)

private theorem atS0_s : atS0 s = 0 := Polynomial.coeff_X_zero
private theorem atS0_t : atS0 t = Polynomial.X := Polynomial.coeff_C_zero

private theorem peel (z y : B) (h : t ^ 2 * z = s * y) :
    ∃ k : B, z = s * k := by
  have he : (Polynomial.X : Polynomial ℂ) ^ 2 * atS0 z = 0 := by
    simpa only [map_mul, map_pow, atS0_s, atS0_t, zero_mul] using congrArg atS0 h
  have hc : z.coeff 0 = 0 :=
    (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 Polynomial.X_ne_zero)
  obtain ⟨k, hk⟩ := Polynomial.X_dvd_sub_C (p := z)
  exact ⟨k, by simpa only [hc, map_zero, sub_zero, s] using hk⟩

private theorem jet_algebra (v uu uv vv : B)
    (hu : t ^ 2 * uu + 2 * t * s ^ 2 * v = s * uv)
    (hv : t ^ 2 * uv = s * vv) :
    ∃ k : B, uu = s ^ 2 * k ∧ uv = s * t ^ 2 * k + 2 * t * s * v := by
  obtain ⟨l, hl⟩ := peel uv vv hv
  obtain ⟨m, hm⟩ := peel uu (uv - 2 * t * s * v) (by linear_combination hu)
  have he : t ^ 2 * m = s * (l - 2 * t * v) := by
    apply mul_left_cancel₀ (show s ≠ 0 from Polynomial.X_ne_zero)
    rw [hl, hm] at hu
    linear_combination hu
  obtain ⟨k, hk⟩ := peel m _ he
  refine ⟨k, by rw [hm, hk]; ring, ?_⟩
  apply mul_left_cancel₀ (show s ≠ 0 from Polynomial.X_ne_zero)
  rw [hm, hk] at hu
  linear_combination -hu

private theorem drift_jet (p : Plane) (c : B) (hp : drift p = C c) :
    ∃ k : B, atOrigin (du (du p)) = s ^ 2 * k ∧
      atOrigin (du (dv p)) =
        s * t ^ 2 * k + 2 * t * s * atOrigin (dv p) := by
  apply jet_algebra (atOrigin (dv p)) (atOrigin (du (du p)))
    (atOrigin (du (dv p))) (atOrigin (dv (dv p)))
  · have h := congrArg (fun z : Plane => atOrigin (du z)) hp
    simp [drift, du, dv, atOrigin, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply] at h ⊢ <;> linear_combination h
  · have swap : du (dv p) = dv (du p) := pderiv_comm 0 1 p
    rw [swap]
    have h := congrArg (fun z : Plane => atOrigin (dv z)) hp
    simp [drift, du, dv, atOrigin, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply] at h ⊢ <;> linear_combination h

private theorem no_translation_pair (f g : Plane) (c d : B)
    (hf : drift f = C c) (hg : drift g = C d) (hj : jac f g = 1) : False := by
  obtain ⟨k, hfuu, hfuv⟩ := drift_jet f c hf
  obtain ⟨l, hguu, hguv⟩ := drift_jet g d hg
  have j0 : atOrigin (du f) * atOrigin (dv g) -
      atOrigin (dv f) * atOrigin (du g) = 1 := by
    simpa only [jac, map_sub, map_mul, map_one] using congrArg atOrigin hj
  have ju : atOrigin (du (du f)) * atOrigin (dv g) +
      atOrigin (du f) * atOrigin (du (dv g)) -
      (atOrigin (du (dv f)) * atOrigin (du g) +
        atOrigin (dv f) * atOrigin (du (du g))) = 0 := by
    have h := congrArg (fun z : Plane => atOrigin (du z)) hj
    simp [jac, du, dv, Derivation.leibniz, smul_eq_mul] at h ⊢ <;>
      linear_combination h
  rw [hfuu, hfuv, hguu, hguv] at ju
  let w := atOrigin (du f) * l - k * atOrigin (du g)
  have hz : s * (k * atOrigin (dv g) - atOrigin (dv f) * l) +
      t ^ 2 * w + 2 * t = 0 := by
    apply mul_left_cancel₀ (show s ≠ 0 from Polynomial.X_ne_zero)
    dsimp only [w]
    linear_combination ju - (2 * t * s) * j0
  have he : (Polynomial.X : Polynomial ℂ) ^ 2 * atS0 w + 2 * Polynomial.X = 0 := by
    simpa only [map_add, map_mul, map_pow, map_sub, map_ofNat, map_zero,
      atS0_s, atS0_t, zero_mul, zero_add] using congrArg atS0 hz
  have he' : (Polynomial.X : Polynomial ℂ) * atS0 w + 2 = 0 := by
    apply mul_left_cancel₀ (show (Polynomial.X : Polynomial ℂ) ≠ 0 from Polynomial.X_ne_zero)
    linear_combination he
  have hX : (Polynomial.constantCoeff : Polynomial ℂ →+* ℂ) Polynomial.X = 0 :=
    Polynomial.coeff_X_zero
  have bad : (2 : ℂ) = 0 := by
    simpa only [map_add, map_mul, hX, map_ofNat, map_zero, zero_mul, zero_add] using
      congrArg (Polynomial.constantCoeff : Polynomial ℂ →+* ℂ) he'
  norm_num at bad

theorem distinguished_not_affine_in_normalized_chart
    (f g : Plane) (hj : jac f g = 1) (c a b : B) :
    distinguished ≠ C c + C a * f + C b * g := by
  intro h
  have hu : C s - C (2 * t * s ^ 2) * X (0 : Fin 2) =
      C a * du f + C b * du g := by
    have hh := congrArg du h
    simp [distinguished, du, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply, map_mul, map_pow] at hh ⊢ <;> linear_combination hh
  have hv : C (t ^ 2) = C a * dv f + C b * dv g := by
    have hh := congrArg dv h
    simp [distinguished, dv, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply, map_mul, map_pow] at hh ⊢ <;> linear_combination hh
  apply no_translation_pair f g b (-a) ?_ ?_ hj
  · unfold drift
    rw [hu, hv]
    unfold jac at hj
    linear_combination (C b) * hj
  · unfold drift
    rw [hu, hv, map_neg]
    unfold jac at hj
    linear_combination -(C a) * hj

end
end SixfoldTransverseSection
```
