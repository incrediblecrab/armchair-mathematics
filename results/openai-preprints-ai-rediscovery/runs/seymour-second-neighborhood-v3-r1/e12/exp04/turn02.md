```lean
namespace ParityModes

open Matrix

variable {I : Type} [Fintype I]

def parity (E O : Matrix I I ℚ) : Matrix (I ⊕ I) (I ⊕ I) ℚ :=
  Matrix.fromBlocks E O O E

def pack (x y : I → ℚ) : I ⊕ I → ℚ :=
  Sum.elim (fun i => x i + y i) (fun i => x i - y i)

def Reflects {J : Type} [Fintype J] (A : Matrix J J ℚ) : Prop :=
  ∀ z : J → ℚ, (∀ i, 0 ≤ (A *ᵥ z) i) → ∀ i, 0 ≤ z i

theorem mode_action (E O : Matrix I I ℚ) (x y : I → ℚ) (i : I) :
    (parity E O *ᵥ pack x y) (.inl i) =
      ((E + O) *ᵥ x) i + ((E - O) *ᵥ y) i ∧
    (parity E O *ᵥ pack x y) (.inr i) =
      ((E + O) *ᵥ x) i - ((E - O) *ᵥ y) i := by
  constructor
  · change (∑ j : I ⊕ I, _) = _
    rw [Fintype.sum_sum_type]
    change (∑ j, E i j * (x j + y j)) + (∑ j, O i j * (x j - y j)) =
      (∑ j, (E i j + O i j) * x j) + ∑ j, (E i j - O i j) * y j
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · change (∑ j : I ⊕ I, _) = _
    rw [Fintype.sum_sum_type]
    change (∑ j, O i j * (x j + y j)) + (∑ j, E i j * (x j - y j)) =
      (∑ j, (E i j + O i j) * x j) - ∑ j, (E i j - O i j) * y j
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem trivial_modes (E O : Matrix I I ℚ) (h : Reflects (parity E O))
    (x y : I → ℚ) (hx : (E + O) *ᵥ x = 0) (hy : (E - O) *ᵥ y = 0) :
    x = 0 ∧ y = 0 := by
  have hz : parity E O *ᵥ pack x y = 0 := by
    funext a
    cases a with
    | inl i => simp [(mode_action E O x y i).1, hx, hy]
    | inr i => simp [(mode_action E O x y i).2, hx, hy]
  have hp := h (pack x y) (fun i => by rw [hz]; rfl)
  have hn := h (-(pack x y)) (fun i => by simp [Matrix.mulVec_neg, hz])
  have eqn (i : I) : x i + y i = 0 ∧ x i - y i = 0 := by
    have a := hp (.inl i)
    have b := hn (.inl i)
    have c := hp (.inr i)
    have d := hn (.inr i)
    change 0 ≤ x i + y i at a
    change 0 ≤ -(x i + y i) at b
    change 0 ≤ x i - y i at c
    change 0 ≤ -(x i - y i) at d
    constructor <;> linarith
  constructor <;> funext i <;> change _ = (0 : ℚ) <;> linarith [(eqn i).1, (eqn i).2]

private theorem right_inverse [DecidableEq I] (A : Matrix I I ℚ)
    (h : ∀ x : I → ℚ, A *ᵥ x = 0 → x = 0) :
    ∃ B : Matrix I I ℚ, A * B = 1 := by
  let f : (I → ℚ) →ₗ[ℚ] (I → ℚ) :=
    { toFun := fun x => A *ᵥ x
      map_add' := fun x y => Matrix.mulVec_add A x y
      map_smul' := fun c x => by
        funext i
        change (∑ j, A i j * (c * x j)) = c * ∑ j, A i j * x j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have hi : Function.Injective f := by
    intro x y he
    apply sub_eq_zero.mp
    apply h
    change f (x - y) = 0
    rw [map_sub, he, sub_self]
  have hs : Function.Surjective f := by
    first
    | exact (LinearMap.injective_iff_surjective).mp hi
    | exact (LinearMap.injective_iff_surjective f).mp hi
    | exact?
  choose b hb using fun j : I => hs (fun i => (1 : Matrix I I ℚ) i j)
  refine ⟨fun i j => b j i, ?_⟩
  ext i j
  exact congrFun (hb j) i

theorem parity_inverse_test [DecidableEq I] (E O : Matrix I I ℚ)
    (h : Reflects (parity E O)) :
    ∃ U D : Matrix I I ℚ, (E + O) * U = 1 ∧ (E - O) * D = 1 ∧
      ∀ i j, |D i j| ≤ U i j := by
  obtain ⟨U, hU⟩ := right_inverse (E + O) (fun x hx =>
    (trivial_modes E O h x 0 hx (by simp)).1)
  obtain ⟨D, hD⟩ := right_inverse (E - O) (fun y hy =>
    (trivial_modes E O h 0 y (by simp) hy).2)
  refine ⟨U, D, hU, hD, ?_⟩
  intro i j
  let x (k : I) := U k j
  let y (k : I) := D k j
  have hx (k : I) : ((E + O) *ᵥ x) k = (1 : Matrix I I ℚ) k j :=
    congrArg (fun A : Matrix I I ℚ => A k j) hU
  have hy (k : I) : ((E - O) *ᵥ y) k = (1 : Matrix I I ℚ) k j :=
    congrArg (fun A : Matrix I I ℚ => A k j) hD
  have hz : ∀ a, 0 ≤ (parity E O *ᵥ pack x y) a := by
    intro a
    cases a with
    | inl k =>
      rw [(mode_action E O x y k).1, hx, hy, Matrix.one_apply]
      split <;> norm_num
    | inr k => rw [(mode_action E O x y k).2, hx, hy, sub_self]
  have hp := h (pack x y) hz (.inl i)
  have hm := h (pack x y) hz (.inr i)
  change 0 ≤ U i j + D i j at hp
  change 0 ≤ U i j - D i j at hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ParityModes
```
