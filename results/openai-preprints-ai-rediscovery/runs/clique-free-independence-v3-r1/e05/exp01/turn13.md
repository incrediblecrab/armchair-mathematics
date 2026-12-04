```lean
namespace IncAffine

variable {F A : Type} [Field F] (f : A → F)

abbrev Layer (A F : Type) := A × F × F

def Step (m : F) (x y : Layer A F) : Prop :=
  y.2.1 - x.2.1 = m * (f y.1 - f x.1) ∧
  y.2.2 - x.2.2 = m^2 * (f y.1 - f x.1)

theorem step_symm {m : F} {x y : Layer A F} (h : Step f m x y) :
    Step f m y x := by
  constructor
  · linear_combination -h.1
  · linear_combination -h.2

theorem step_trans {m : F} {x y z : Layer A F}
    (h : Step f m x y) (k : Step f m y z) : Step f m x z := by
  constructor
  · linear_combination h.1 + k.1
  · linear_combination h.2 + k.2

theorem first_ne (hf : Function.Injective f) {m : F} {x y : Layer A F}
    (h : Step f m x y) (hne : x ≠ y) : f y.1 - f x.1 ≠ 0 := by
  intro e
  have ha := hf (sub_eq_zero.mp e)
  have hb : y.2.1 = x.2.1 := sub_eq_zero.mp (by simpa only [e,mul_zero] using h.1)
  have hc : y.2.2 = x.2.2 := sub_eq_zero.mp (by simpa only [e,mul_zero] using h.2)
  exact hne (Prod.ext ha (Prod.ext hb hc)).symm

theorem step_unique (hf : Function.Injective f) {i j : F} {x y : Layer A F}
    (h : Step f i x y) (k : Step f j x y) (hne : x ≠ y) : i = j := by
  have he : (i-j) * (f y.1 - f x.1) = 0 := by linear_combination k.1 - h.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (first_ne f hf h hne))

theorem triangle_axes (hf : Function.Injective f) {i j k : F} {x y z : Layer A F}
    (h : Step f i x y) (u : Step f j x z) (v : Step f k y z) (hne : x ≠ y) :
    i = j ∨ i = k := by
  have he : (i-j) * (i-k) * (f y.1 - f x.1) = 0 := by
    linear_combination -h.2 + (j+k)*h.1 + u.2 - (j+k)*u.1 - v.2 + (j+k)*v.1
  have he' := (mul_eq_zero.mp he).resolve_right (first_ne f hf h hne)
  exact (mul_eq_zero.mp he').imp sub_eq_zero.mp sub_eq_zero.mp

def lineEquiv (m : F) (x : Layer A F) :
    A ≃ {y : Layer A F // Step f m x y} where
  toFun a := ⟨(a, x.2.1 + m*(f a-f x.1), x.2.2 + m^2*(f a-f x.1)), by
    constructor <;> dsimp <;> ring⟩
  invFun y := y.val.1
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    apply Prod.ext rfl
    apply Prod.ext
    · change x.2.1 + m*(f y.val.1-f x.1) = y.val.2.1
      linear_combination -y.property.1
    · change x.2.2 + m^2*(f y.val.1-f x.1) = y.val.2.2
      linear_combination -y.property.2

end IncAffine
```
