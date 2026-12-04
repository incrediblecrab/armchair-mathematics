```lean
def seTower {R : Type*} [CommRing R] (x y : R) : R :=
  let v := y + x*x
  let b := x + v*v
  v + b*b

theorem se_tower_coordinate {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    IsCoordinate n (seTower (MvPolynomial.X i) (MvPolynomial.X j)) := by
  classical
  let R := MvPolynomial (Fin n) ℂ
  let x : R := MvPolynomial.X i
  let y : R := MvPolynomial.X j
  let sub (u v : R) : R →ₐ[ℂ] R :=
    MvPolynomial.aeval (fun k => if k = i then u else if k = j then v else MvPolynomial.X k)
  have subX (u v : R) (k : Fin n) : sub u v (MvPolynomial.X k) =
      (if k = i then u else if k = j then v else MvPolynomial.X k) :=
    MvPolynomial.aeval_X _ _
  have sx (u v : R) : sub u v x = u := by simp [x, subX]
  have sy (u v : R) : sub u v y = v := by simp [y, subX, hij.symm]
  let f := sub (y + x*x) x
  let g := sub y (x - y*y)
  have fx : f x = y + x*x := sx _ _
  have fy : f y = x := sy _ _
  have gx : g x = y := sx _ _
  have gy : g y = x - y*y := sy _ _
  have fg : f.comp g = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro k
    change f (g (MvPolynomial.X k)) = MvPolynomial.X k
    by_cases hi : k = i
    · subst k
      exact (congrArg f gx).trans fy
    by_cases hj : k = j
    · subst k
      change f (g y) = y
      rw [gy, map_sub, map_mul, fx, fy, add_sub_cancel_right]
    simp only [g, f, subX, if_neg hi, if_neg hj]
  have gf : g.comp f = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro k
    change g (f (MvPolynomial.X k)) = MvPolynomial.X k
    by_cases hi : k = i
    · subst k
      change g (f x) = x
      rw [fx, map_add, map_mul, gy, gx, sub_add_cancel]
    by_cases hj : k = j
    · subst k
      exact (congrArg g fy).trans gx
    simp only [g, f, subX, if_neg hi, if_neg hj]
  let σ := AlgEquiv.ofAlgHom f g fg gf
  refine ⟨(σ.trans σ).trans σ, i, ?_⟩
  change f (f (f x)) = seTower x y
  simp only [fx, fy, map_add, map_mul, seTower]

private theorem se_x_axis_coeff (a b d e c l : ℂ)
    (h : ∀ t : ℂ, (8*t^7 + 10*t^4 + 4*t)*(a+b*t) +
      (4*t^6 + 4*t^3 + 1)*(d+e*t) = c + l*(t^8 + 2*t^5 + 2*t^2)) : c = 0 := by
  have hd : 4*d = 0 := by
    linear_combination (-5 / 96) * h 0 + (29 / 720) * (h 1 + h (-1)) -
      (13 / 720) * (h 2 + h (-2)) + (1 / 240) * (h 3 + h (-3)) -
      (1 / 2880) * (h 4 + h (-4))
  have h0 : d = c := by simpa using h 0
  linear_combination hd / 4 - h0

private theorem se_y_axis_coeff (a d e c l : ℂ)
    (h : ∀ t : ℂ, 2*t^2*a + (1+4*t^3)*(d+e*t) = c + l*(t+t^4)) : c = 0 := by
  have hd : 48*d = 0 := by
    linear_combination h 2 - h (-2) - 2 * (h 1 - h (-1))
  have h0 : d = c := by simpa using h 0
  linear_combination hd / 48 - h0

theorem se_tower_axis_obstruction
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (x y : R) (D : Derivation ℂ R R) (c l : ℂ)
    (hD : D (seTower x y) = algebraMap ℂ R c + algebraMap ℂ R l * seTower x y)
    (haxes :
      (∃ a b d e : ℂ, ∀ t : ℂ, ∃ z : R →ₐ[ℂ] ℂ,
        z x = t ∧ z y = 0 ∧ z (D x) = a+b*t ∧ z (D y) = d+e*t) ∨
      (∃ a d e : ℂ, ∀ t : ℂ, ∃ z : R →ₐ[ℂ] ℂ,
        z x = 0 ∧ z y = t ∧ z (D x) = a ∧ z (D y) = d+e*t)) : c = 0 := by
  have rule : D (seTower x y) =
      let v := y + x*x
      let b := x + v*v
      2*b*D x + (1+4*v*b)*(D y+2*x*D x) := by
    simp only [seTower, map_add, Derivation.leibniz, smul_eq_mul]
    ring
  have atPoint (z : R →ₐ[ℂ] ℂ) :
      let u := z x
      let v := z y + u*u
      let b := u + v*v
      2*b*z (D x) + (1+4*v*b)*(z (D y)+2*u*z (D x)) = c+l*(v+b*b) := by
    simpa [seTower] using congrArg z (rule.symm.trans hD)
  rcases haxes with ⟨a,b,d,e,h⟩ | ⟨a,d,e,h⟩
  · apply se_x_axis_coeff a b d e c l
    intro t
    obtain ⟨z,hx,hy,hu,hv⟩ := h t
    have he := atPoint z
    dsimp only at he
    rw [hx,hy,hu,hv] at he
    linear_combination he
  · apply se_y_axis_coeff a d e c l
    intro t
    obtain ⟨z,hx,hy,hu,hv⟩ := h t
    have he := atPoint z
    dsimp only at he
    rw [hx,hy,hu,hv] at he
    linear_combination he
```
