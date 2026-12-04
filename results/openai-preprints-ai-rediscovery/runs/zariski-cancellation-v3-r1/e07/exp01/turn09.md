```lean
namespace SixFields
open MvPolynomial

inductive Move
  | dt | dv | dh | lower | upper | cross

def axis : Move → Fin 7
  | .cross => 6
  | _ => 5

def denCoeff {R : Type*} (a b : R) : Move → R
  | .cross => b
  | _ => a

def dir {R : Type*} [CommRing R] (x y z h : R) : Move → (Fin 7 → R) → R
  | .dt, g => g 4
  | .dv, g => g 6
  | .dh, g => g 3
  | .lower, g => x * g 1 + 2*y * g 2
  | .upper, g => 2*y * g 0 + z * g 1
  | .cross, g => 2*z * g 0 + h * g 1

theorem rank_three {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (x y z h dx dy dz : K) (hy : y ≠ 0) (hm : z^2 - y*h ≠ 0)
    (e₁ : x*dy + 2*y*dz = 0)
    (e₂ : 2*y*dx + z*dy = 0)
    (e₃ : 2*z*dx + h*dy = 0) :
    dx = 0 ∧ dy = 0 ∧ dz = 0 := by
  have E : (z^2 - y*h)*dy = 0 := by linear_combination z*e₂ - y*e₃
  have Y := (mul_eq_zero.mp E).resolve_left hm
  have X : (2*y)*dx = 0 := by simpa [Y] using e₂
  have Z : (2*y)*dz = 0 := by simpa [Y] using e₁
  exact ⟨(mul_eq_zero.mp X).resolve_left (mul_ne_zero (by norm_num) hy), Y,
    (mul_eq_zero.mp Z).resolve_left (mul_ne_zero (by norm_num) hy)⟩

theorem conormal {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (x y z h a b : R) (g f : Fin 7 → R)
    (hf₅ : f 5 = a) (hf₆ : f 6 = b)
    (hy : y ≠ 0) (hm : z^2 - y*h ≠ 0) (hb : b ≠ 0)
    (H : ∀ m, denCoeff a b m * dir x y z h m g -
      dir x y z h m f * g (axis m) = 0) :
    ∀ j, a*g j = f j*g 5 := by
  let w := fun j => a*g j - f j*g 5
  have h₄ : w 4 = 0 := H .dt
  have h₆ : w 6 = 0 := H .dv
  have h₃ : w 3 = 0 := H .dh
  have h₅ : w 5 = 0 := by simp [w, hf₅]
  have hL := H .lower
  have hU := H .upper
  have hC := H .cross
  dsimp only [denCoeff, dir, axis] at hL hU hC
  have eL : x*w 1 + 2*y*w 2 = 0 := by
    dsimp only [w]
    linear_combination hL
  have eU : 2*y*w 0 + z*w 1 = 0 := by
    dsimp only [w]
    linear_combination hU
  have hV : a*g 6 - b*g 5 = 0 := by simpa only [w, hf₆] using h₆
  have eC : b * (2*z*w 0 + h*w 1) = 0 := by
    dsimp only [w]
    linear_combination a*hC + (2*z*f 0 + h*f 1)*hV
  obtain ⟨h₀, h₁, h₂⟩ := rank_three x y z h _ _ _ hy hm eL eU
    ((mul_eq_zero.mp eC).resolve_left hb)
  intro j
  apply sub_eq_zero.mp
  change w j = 0
  fin_cases j <;> assumption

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
  have he : p.coeff d * ((m i : ℂ) + 1) = 0 := by
    simpa only [coeff_pderiv, hm, coeff_zero] using
      congrArg (fun q : MvPolynomial ι ℂ => q.coeff m) (hp i)
  have hn : (m i : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show m i + 1 ≠ 0 by omega)
  have hz := (mul_eq_zero.mp he).resolve_right hn
  simp [hz, coeff_C, Ne.symm hd]

end SixFields
```
