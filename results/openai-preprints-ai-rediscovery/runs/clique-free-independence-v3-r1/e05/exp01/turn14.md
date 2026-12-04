```lean
namespace IncAffine

variable {F A : Type} [Field F] (f : A → F)

abbrev Layer (A F : Type) := A × F × F

def Step (m : F) (x y : Layer A F) : Prop :=
  y.2.1 - x.2.1 = m * (f y.1 - f x.1) ∧
  y.2.2 - x.2.2 = m^2 * (f y.1 - f x.1)

theorem step_refl (m : F) (x : Layer A F) : Step f m x x := by
  simp [Step]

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
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change x.2.1 + m*(f y.val.1-f x.1) = y.val.2.1
        linear_combination -y.property.1
      · change x.2.2 + m^2*(f y.val.1-f x.1) = y.val.2.2
        linear_combination -y.property.2

variable {I V : Type} (E : I → Set V) (m : I → F)

def Along (i : I) (p q : Layer A F × V) : Prop :=
  p.2 ∈ E i ∧ q.2 ∈ E i ∧ Step f (m i) p.1 q.1

variable (hf : Function.Injective f)
    (proper : ∀ i j x, x ∈ E i → x ∈ E j → m i = m j → i = j)
    (lin : ∀ i j x y, x ∈ E i → y ∈ E i → x ∈ E j → y ∈ E j → x ≠ y → i = j)

include hf proper lin in
theorem unique_axis {i j : I} {p q : Layer A F × V}
    (h : Along f E m i p q) (k : Along f E m j p q) (hne : p ≠ q) : i = j := by
  by_cases e : p.1 = q.1
  · exact lin i j p.2 q.2 h.1 h.2.1 k.1 k.2.1 (fun s => hne (Prod.ext e s))
  · exact proper i j p.2 h.1 k.1 (step_unique f hf h.2.2 k.2.2 e)

include hf proper in
theorem capture {i j k : I} {p q z : Layer A F × V}
    (h : Along f E m i p q) (u : Along f E m j p z) (v : Along f E m k q z)
    (hne : p.1 ≠ q.1) : Along f E m i p z := by
  rcases triangle_axes f hf h.2.2 u.2.2 v.2.2 hne with e | e
  · have eqij := proper i j p.2 h.1 u.1 e
    simpa only [eqij] using u
  · have eqik := proper i k q.2 h.2.1 v.1 e
    subst k
    exact ⟨h.1,v.2.1,step_trans f h.2.2 v.2.2⟩

include hf proper in
theorem common_neighbors_captured {i : I} {p q : Layer A F × V}
    (h : Along f E m i p q) (hne : p.1 ≠ q.1) :
    {z | (∃ j, Along f E m j p z) ∧ (∃ k, Along f E m k q z)} =
    {z | Along f E m i p z} := by
  ext z
  constructor
  · rintro ⟨⟨j,u⟩,⟨k,v⟩⟩
    exact capture f E m hf proper h u v hne
  · intro u
    exact ⟨⟨i,u⟩,⟨i,h.2.1,u.2.1,step_trans f (step_symm f h.2.2) u.2.2⟩⟩

end IncAffine
```
