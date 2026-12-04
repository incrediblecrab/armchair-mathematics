```lean
namespace FibreSum

noncomputable section
open scoped BigOperators
open Set

abbrev cwCoeff (I J : Type) := I → I → J → J → ℝ

def cwEval {I J : Type} [Fintype I] :
    cwCoeff I J →ₗ[ℝ] (I → ℝ) → Matrix J J ℝ where
  toFun H x a b := glueQ (fun i j => H i j a b) x
  map_add' H G := by
    funext x a b
    exact glueQ_add (fun i j => H i j a b) (fun i j => G i j a b) x
  map_smul' c H := by
    funext x a b
    exact glueQ_smul c (fun i j => H i j a b) x

def cwTrace {I J : Type} [Fintype I] [Fintype J] : cwCoeff I J →ₗ[ℝ] ℝ where
  toFun H := ∑ i, ∑ a, H i i a a
  map_add' H G := by simp [Finset.sum_add_distrib]
  map_smul' c H := by simp [smul_eq_mul, Finset.mul_sum]

def cwCoeffCone (I J : Type) [Fintype I] [Fintype J] : Set (cwCoeff I J) :=
  {H | (∀ i j a b, H i j a b = H j i a b) ∧
       (∀ i j a b, H i j a b = H i j b a) ∧
       ∀ x y, 0 ≤ glueQ (cwEval H x) y}

theorem cwUnit_test {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ) (i : I) :
    glueQ M (fun k => if k = i then 1 else 0) = M i i := by
  simp [glueQ, ite_mul, mul_ite]

theorem cwScalar_vanish {I : Type} [Fintype I] (M : Matrix I I ℝ)
    (hs : ∀ i j, M i j = M j i) (hp : ∀ y, 0 ≤ glueQ M y) (hd : ∀ i, M i i = 0) :
    ∀ i j, M i j = 0 := by
  classical
  intro i j
  have h₁ := hp (fun k => (if k=i then 1 else 0) + (if k=j then 1 else 0))
  have h₂ := hp (fun k => (if k=i then 1 else 0) - (if k=j then 1 else 0))
  simp [glueQ, mul_add, add_mul, mul_ite, ite_mul, Finset.sum_add_distrib, hd] at h₁
  simp [glueQ, mul_sub, sub_mul, mul_ite, ite_mul, Finset.sum_sub_distrib, hd] at h₂
  linarith only [h₁, h₂, hs i j]

theorem cwTrace_positive {I J : Type} [Fintype I] [Fintype J]
    (H : cwCoeff I J) (hH : H ∈ cwCoeffCone I J) (hne : H ≠ 0) : 0 < cwTrace H := by
  classical
  obtain ⟨hsI, hsJ, hp⟩ := hH
  have hQdiag (x : I → ℝ) (a : J) : 0 ≤ cwEval H x a a := by
    simpa only [cwUnit_test] using hp x (fun k => if k=a then 1 else 0)
  have hdiag (i : I) (a : J) : 0 ≤ H i i a a := by
    have hh := hQdiag (fun k => if k=i then 1 else 0) a
    change 0 ≤ glueQ (fun k l => H k l a a) (fun k => if k=i then 1 else 0) at hh
    simpa only [cwUnit_test] using hh
  have hi (i : I) : 0 ≤ ∑ a, H i i a a := Finset.sum_nonneg fun a _ => hdiag i a
  have hnon : 0 ≤ cwTrace H := Finset.sum_nonneg fun i _ => hi i
  apply lt_of_le_of_ne hnon
  intro he
  apply hne
  change 0 = ∑ i, ∑ a, H i i a a at he
  have hd0 (i : I) (a : J) : H i i a a = 0 := by
    have h₁ := Finset.single_le_sum (s := Finset.univ) (f := fun b => H i i b b)
      (fun b _ => hdiag i b) (Finset.mem_univ a)
    have h₂ := Finset.single_le_sum (s := Finset.univ) (f := fun k => ∑ b, H k k b b)
      (fun k _ => hi k) (Finset.mem_univ i)
    exact le_antisymm ((h₁.trans h₂).trans he.ge) (hdiag i a)
  have haa (a : J) : ∀ i j, H i j a a = 0 :=
    cwScalar_vanish (fun i j => H i j a a) (fun i j => hsI i j a a)
      (fun x => hQdiag x a) (fun i => hd0 i a)
  have hzero (x : I → ℝ) : ∀ a b, cwEval H x a b = 0 := by
    apply cwScalar_vanish _ _ (hp x)
    · intro a b
      exact congrArg (fun M : Matrix I I ℝ => glueQ M x)
        (funext fun i => funext fun j => hsJ i j a b)
    · intro a
      change glueQ (fun i j => H i j a a) x = 0
      simp [glueQ, haa]
  funext i j a b
  apply cwScalar_vanish (fun k l => H k l a b) (fun k l => hsI k l a b) _ _ i j
  · intro x
    exact (hzero x a b).ge
  · intro k
    have hh := hzero (fun l => if l=k then 1 else 0) a b
    change glueQ (fun p q => H p q a b) (fun l => if l=k then 1 else 0) = 0 at hh
    simpa only [cwUnit_test] using hh

end
end FibreSum
```
