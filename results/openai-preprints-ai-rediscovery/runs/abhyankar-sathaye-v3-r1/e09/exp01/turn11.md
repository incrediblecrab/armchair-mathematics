```lean
open scoped Polynomial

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
    have h2 : z (2 : R) = 2 := calc
      z (2 : R) = z (1+1) := congrArg z (by norm_num)
      _ = (1:ℂ)+1 := by rw [map_add, map_one]
      _ = 2 := by norm_num
    have h4 : z (4 : R) = 4 := calc
      z (4 : R) = z (2+2) := congrArg z (by norm_num)
      _ = 4 := by rw [map_add, h2]; norm_num
    simpa [seTower, h2, h4] using congrArg z (rule.symm.trans hD)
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

inductive SEWeight {n : ℕ} (w : Fin n → ℕ) : ℕ → MvPolynomial (Fin n) ℂ → Prop
  | coeff (a : ℂ) : SEWeight w 0 (MvPolynomial.C a)
  | gen (j : Fin n) : SEWeight w (w j) (MvPolynomial.X j)
  | add {d p q} : SEWeight w d p → SEWeight w d q → SEWeight w d (p+q)
  | mul {d e p q} : SEWeight w d p → SEWeight w e q → SEWeight w (d+e) (p*q)
  | weaken {d e p} : SEWeight w d p → d ≤ e → SEWeight w e p

noncomputable def seAxis {n : ℕ} (i : Fin n) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ[X] :=
  MvPolynomial.aeval (fun j => if j = i then Polynomial.X else 0)

private theorem se_axis_X {n : ℕ} (i j : Fin n) :
    seAxis i (MvPolynomial.X j) = (if j = i then Polynomial.X else 0) :=
  MvPolynomial.aeval_X _ _

theorem se_axis_weight_bound {n : ℕ} {w : Fin n → ℕ} {d : ℕ}
    {p : MvPolynomial (Fin n) ℂ} (hp : SEWeight w d p) (i : Fin n) :
    (seAxis i p).natDegree * w i ≤ d := by
  induction hp with
  | coeff a =>
    have h : seAxis i (MvPolynomial.C a) = Polynomial.C a := (seAxis i).commutes a
    simp [h]
  | gen j =>
    by_cases h : j = i <;> simp [se_axis_X, h]
  | @add d p q _ _ hp hq =>
    rw [map_add]
    apply (Nat.mul_le_mul_right (w i) (Polynomial.natDegree_add_le _ _)).trans
    rcases le_total (seAxis i p).natDegree (seAxis i q).natDegree with h | h
    · simpa only [max_eq_right h] using hq
    · simpa only [max_eq_left h] using hp
  | @mul d e p q _ _ hp hq =>
    rw [map_mul]
    apply (Nat.mul_le_mul_right (w i) Polynomial.natDegree_mul_le).trans
    rw [Nat.add_mul]
    exact Nat.add_le_add hp hq
  | weaken _ h ih => exact ih.trans h

private theorem se_affine_eval (p : ℂ[X]) (hp : p.natDegree ≤ 1) (t : ℂ) :
    Polynomial.aeval t p = p.coeff 0 + p.coeff 1*t := by
  have h : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1)*Polynomial.X := by
    apply Polynomial.ext
    intro k
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ k =>
        have hz : p.coeff (k+1+1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hz]
  calc
    Polynomial.aeval t p = Polynomial.aeval t
      (Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1)*Polynomial.X) :=
        congrArg (Polynomial.aeval t) h
    _ = _ := by simp

theorem se_tower_no_weighted_derivation {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (w : Fin n → ℕ) (hw : ∀ k, 0 < w k)
    (D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))
    (hpres : ∀ k, SEWeight w (w k) (D (MvPolynomial.X k)))
    (c l : ℂ)
    (hD : D (seTower (MvPolynomial.X i) (MvPolynomial.X j)) =
      MvPolynomial.C c + MvPolynomial.C l * seTower (MvPolynomial.X i) (MvPolynomial.X j)) :
    c = 0 := by
  classical
  let p (u v : Fin n) := seAxis u (D (MvPolynomial.X v))
  have bound (u v : Fin n) : (p u v).natDegree * w u ≤ w v :=
    se_axis_weight_bound (hpres v) u
  have lin (u v : Fin n) (huv : w v ≤ w u) : (p u v).natDegree ≤ 1 := by
    by_contra! h
    have hh := Nat.mul_le_mul_right (w u) (show 2 ≤ (p u v).natDegree by omega)
    have hle := (bound u v).trans huv
    have hpos := hw u
    omega
  have con (u v : Fin n) (huv : w v < w u) : (p u v).natDegree = 0 := by
    by_contra h
    have hh := Nat.mul_le_mul_right (w u) (Nat.pos_of_ne_zero h)
    have hle := bound u v
    rw [Nat.one_mul] at hh
    omega
  let z (u : Fin n) (t : ℂ) := (Polynomial.aeval t : ℂ[X] →ₐ[ℂ] ℂ).comp (seAxis u)
  have zsame (u : Fin n) (t : ℂ) : z u t (MvPolynomial.X u) = t := by
    simp [z, se_axis_X]
  have zother (u v : Fin n) (huv : v ≠ u) (t : ℂ) : z u t (MvPolynomial.X v) = 0 := by
    simp [z, se_axis_X, huv]
  apply se_tower_axis_obstruction _ _ D c l hD
  rcases le_or_gt (w j) (w i) with h | h
  · left
    refine ⟨(p i i).coeff 0, (p i i).coeff 1, (p i j).coeff 0, (p i j).coeff 1,
      fun t => ⟨z i t, zsame i t, zother i j hij.symm t, ?_, ?_⟩⟩
    · exact se_affine_eval (p i i) (lin i i le_rfl) t
    · exact se_affine_eval (p i j) (lin i j h) t
  · right
    refine ⟨(p j i).coeff 0, (p j j).coeff 0, (p j j).coeff 1,
      fun t => ⟨z j t, zother j i hij t, zsame j t, ?_, ?_⟩⟩
    · change Polynomial.aeval t (p j i) = (p j i).coeff 0
      calc
        _ = Polynomial.aeval t (Polynomial.C ((p j i).coeff 0)) :=
          congrArg (Polynomial.aeval t) (Polynomial.eq_C_of_natDegree_eq_zero (con j i h))
        _ = _ := by simp
    · exact se_affine_eval (p j j) (lin j j le_rfl) t

theorem se_coordinate_without_weighted_certificate {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ∃ F : MvPolynomial (Fin n) ℂ, IsCoordinate n F ∧
      ¬ ∃ (w : Fin n → ℕ) (_ : ∀ k, 0 < w k)
          (D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)),
          (∀ k, SEWeight w (w k) (D (MvPolynomial.X k))) ∧
          ∃ c l : ℂ, c ≠ 0 ∧ D F = MvPolynomial.C c + MvPolynomial.C l * F := by
  refine ⟨_, se_tower_coordinate i j hij, ?_⟩
  rintro ⟨w, hw, D, hpres, c, l, hc, hD⟩
  exact hc (se_tower_no_weighted_derivation i j hij w hw D hpres c l hD)
```
