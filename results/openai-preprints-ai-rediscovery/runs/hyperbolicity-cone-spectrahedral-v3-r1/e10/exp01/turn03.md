```lean
namespace FibreSum

noncomputable section
open scoped BigOperators

def cwTensor {U J : Type} (u : U → ℝ) (y : J → ℝ) : U → J → ℝ :=
  fun a j => u a * y j

def cwForm {U J : Type} [Fintype U] [Fintype J]
    (Y : Matrix J J ℝ) (w : U → J → ℝ) : ℝ :=
  ∑ a, glueQ Y (w a)

def cwEnergy {X U J R : Type} [AddCommGroup X] [Module ℝ X] [Fintype R]
    {W : Submodule ℝ (U → J → ℝ)}
    (V : R → X →ₗ[ℝ] W →ₗ[ℝ] ℝ) (x : X) (w : W) : ℝ :=
  ∑ r, (V r x w)^2

structure CWWitness {X U J R : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype U] [Fintype J] [Fintype R] (Q : X → Matrix J J ℝ) where
  W : Submodule ℝ (U → J → ℝ)
  V : R → X →ₗ[ℝ] W →ₗ[ℝ] ℝ
  bound : ∀ x (w : W), cwEnergy V x w ≤ cwForm (Q x) w.val
  attain : ∀ x (y : J → ℝ), (∑ j, y j ^ 2) = 1 →
    ∃ (u : U → ℝ) (hm : cwTensor u y ∈ W),
      (∑ a, u a ^ 2) = 1 ∧ cwEnergy V x ⟨cwTensor u y, hm⟩ = glueQ (Q x) y

theorem cwQ_scale {J : Type} [Fintype J] (M : Matrix J J ℝ) (c : ℝ) (y : J → ℝ) :
    glueQ M (c • y) = c ^ 2 * glueQ M y := by
  simp only [glueQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cwForm_tensor {U J : Type} [Fintype U] [Fintype J]
    (Y : Matrix J J ℝ) (u : U → ℝ) (y : J → ℝ) :
    cwForm Y (cwTensor u y) = (∑ a, u a^2) * glueQ Y y := by
  change (∑ a, glueQ Y (u a • y)) = _
  simp only [cwQ_scale, Finset.sum_mul]

theorem cwQ_test_unit {J : Type} [Fintype J] (M N : Matrix J J ℝ) (a b : ℝ)
    (h : ∀ y : J → ℝ, (∑ j, y j ^ 2) = 1 → a * glueQ M y ≤ b * glueQ N y) :
    ∀ y : J → ℝ, a * glueQ M y ≤ b * glueQ N y := by
  classical
  intro y
  let d := ∑ j, y j ^ 2
  have hd : 0 ≤ d := Finset.sum_nonneg (fun j _ => sq_nonneg (y j))
  by_cases hd0 : d = 0
  · have hy : y = 0 := by
      funext j
      have hj := Finset.single_le_sum (s := Finset.univ) (f := fun k => y k ^ 2)
        (fun k _ => sq_nonneg (y k)) (Finset.mem_univ j)
      change y j ^ 2 ≤ d at hj
      change y j = 0
      nlinarith only [hj, hd0, sq_nonneg (y j)]
    simp [hy, glueQ]
  · let c := (Real.sqrt d)⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 (lt_of_le_of_ne hd (Ne.symm hd0)))
    have hy : (∑ j, ((c • y) j)^2) = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      change (Real.sqrt d)⁻¹ ^ 2 * d = 1
      rw [inv_pow, Real.sq_sqrt hd, inv_mul_cancel₀ hd0]
    have hh := h (c • y) hy
    simp only [cwQ_scale] at hh
    by_contra! hbad
    nlinarith only [hh, mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hbad)]

theorem CWWitness.scaled_test {X U J R : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype U] [Fintype J] [Fintype R] {Q : X → Matrix J J ℝ}
    (h : CWWitness (U := U) (R := R) Q) (x : X) (Y : Matrix J J ℝ)
    (a b : ℝ) (ha : 0 ≤ a) :
    (∀ w : h.W, a * cwEnergy h.V x w ≤ b * cwForm Y w.val) ↔
      ∀ y : J → ℝ, a * glueQ (Q x) y ≤ b * glueQ Y y := by
  constructor
  · intro hw
    apply cwQ_test_unit
    intro y hy
    obtain ⟨u, hm, hu, he⟩ := h.attain x y hy
    have hh := hw ⟨cwTensor u y, hm⟩
    change a * cwEnergy h.V x ⟨cwTensor u y, hm⟩ ≤ b * cwForm Y (cwTensor u y) at hh
    simpa only [he, cwForm_tensor, hu, one_mul] using hh
  · intro hy w
    calc
      a * cwEnergy h.V x w ≤ a * cwForm (Q x) w.val :=
        mul_le_mul_of_nonneg_left (h.bound x w) ha
      _ ≤ b * cwForm Y w.val := by
        simpa only [cwForm, Finset.mul_sum] using
          (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hy (w.val i)))

theorem CWWitness.threshold {X U J R : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype U] [Fintype J] [Fintype R] {Q : X → Matrix J J ℝ}
    (h : CWWitness (U := U) (R := R) Q) (x : X) (Y : Matrix J J ℝ)
    (hs : (Y - Q x).IsHermitian) :
    (∀ w : h.W, cwEnergy h.V x w ≤ cwForm Y w.val) ↔ (Y - Q x).PosSemidef := by
  have ht := h.scaled_test x Y 1 1 zero_le_one
  simp only [one_mul] at ht
  rw [ht, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsub (y : J → ℝ) : glueQ (Y - Q x) y = glueQ Y y - glueQ (Q x) y := by
    simp [glueQ, mul_sub, sub_mul, Finset.sum_sub_distrib]
  constructor
  · intro hy
    exact ⟨hs, fun y => by rw [← glueQ_eq, hsub]; exact sub_nonneg.mpr (hy y)⟩
  · rintro ⟨_, hp⟩ y
    have hh := hp y
    rw [← glueQ_eq, hsub] at hh
    exact sub_nonneg.mp hh

end
end FibreSum
```
