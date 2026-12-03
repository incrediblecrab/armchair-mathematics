```lean
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def quadValue (c : ι → ℂ) (L : Matrix ι ι ℂ) (Q : ι → Matrix ι ι ℂ)
    (x : ι → ℂ) (i : ι) : ℂ :=
  c i + (∑ j, L i j * x j) + ∑ j, ∑ k, Q i j k * (x j * x k)

def quadJac (L : Matrix ι ι ℂ) (Q : ι → Matrix ι ι ℂ)
    (m : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => L i j + ∑ k, (Q i j k + Q i k j) * m k

def quadMid (x y : ι → ℂ) (j : ι) : ℂ := (x j + y j) / 2

theorem quadJac_action (L : Matrix ι ι ℂ) (Q : ι → Matrix ι ι ℂ)
    (m d : ι → ℂ) (i : ι) :
    (quadJac L Q m).mulVec d i =
      (∑ j, L i j * d j) + ∑ j, ∑ k, Q i j k * (d j * m k + m j * d k) := by
  change (∑ j, (L i j + ∑ k, (Q i j k + Q i k j) * m k) * d j) = _
  have hs : (∑ j, ∑ k, Q i k j * m k * d j) =
      ∑ k, ∑ j, Q i k j * m k * d j := Finset.sum_comm
  simp only [add_mul, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  rw [hs]
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem quad_midpoint_difference (c : ι → ℂ) (L : Matrix ι ι ℂ)
    (Q : ι → Matrix ι ι ℂ) (x y : ι → ℂ) :
    (quadJac L Q (quadMid x y)).mulVec (x - y) =
      quadValue c L Q x - quadValue c L Q y := by
  funext i
  rw [quadJac_action]
  simp only [Pi.sub_apply, quadMid, quadValue]
  have h (j k : ι) :
      (x j - y j) * ((x k + y k) / 2) + (x j + y j) / 2 * (x k - y k) =
        x j * x k - y j * y k := by ring
  simp only [h, mul_sub, Finset.sum_sub_distrib]
  ring

theorem quad_injective_of_det (c : ι → ℂ) (L : Matrix ι ι ℂ)
    (Q : ι → Matrix ι ι ℂ) (hdet : ∀ m, IsUnit (quadJac L Q m).det) :
    Function.Injective (quadValue c L Q) := by
  intro x y hxy
  let J := quadJac L Q (quadMid x y)
  have he : J.mulVec (x - y) = 0 := by
    change (quadJac L Q (quadMid x y)).mulVec (x - y) = 0
    rw [quad_midpoint_difference, hxy, sub_self]
  have h := congrArg (fun v => (J⁻¹).mulVec v) he
  change (J⁻¹).mulVec (J.mulVec (x - y)) = (J⁻¹).mulVec 0 at h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdet _),
    Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact sub_eq_zero.mp h

theorem quad_total_injective (c : ℂ → ι → ℂ) (L : ℂ → Matrix ι ι ℂ)
    (Q : ℂ → ι → Matrix ι ι ℂ)
    (hdet : ∀ u m, IsUnit (quadJac (L u) (Q u) m).det) :
    Function.Injective (fun p : ℂ × (ι → ℂ) =>
      (p.1, quadValue (c p.1) (L p.1) (Q p.1) p.2)) := by
  rintro ⟨u, x⟩ ⟨v, y⟩ hp
  obtain ⟨rfl, hxy⟩ := Prod.mk.inj hp
  exact congrArg (Prod.mk u) (quad_injective_of_det _ _ _ (hdet u) hxy)

section Example

variable {A : Type*} [CommRing A]

def exChart (p : A × A × A) : A × A × A :=
  let f := p.1 + p.2.1 ^ 2
  (f, p.2.1 + f ^ 2, p.2.2)

def exUnchart (p : A × A × A) : A × A × A :=
  let y := p.2.1 - p.1 ^ 2
  (p.1 - y ^ 2, y, p.2.2)

def exEquiv : (A × A × A) ≃ (A × A × A) where
  toFun := exChart
  invFun := exUnchart
  left_inv := by rintro ⟨x, y, z⟩; simp [exChart, exUnchart]
  right_inv := by rintro ⟨f, b, z⟩; simp [exChart, exUnchart]

def exRepair (u : A) (p : A × A × A) : A × A × A :=
  exUnchart ((exChart p).1 - u, (exChart p).2)

theorem exRepair_inverse (u : A) (p : A × A × A) :
    exRepair (-u) (exRepair u p) = p := by
  have h := exEquiv.apply_symm_apply ((exChart p).1 - u, (exChart p).2)
  change exChart (exUnchart _) = _ at h
  simp only [exRepair, h, sub_neg_eq_add, sub_add_cancel]
  exact exEquiv.symm_apply_apply p

theorem exRepair_formula (u x y z : A) :
    let f := x + y ^ 2
    let Y := y + 2 * u * f - u ^ 2
    exRepair u (x,y,z) = (f-u-Y^2,Y,z) := by
  dsimp [exRepair, exChart, exUnchart]
  congr 1 <;> first | ring | congr 1 <;> ring

end Example
end
```
