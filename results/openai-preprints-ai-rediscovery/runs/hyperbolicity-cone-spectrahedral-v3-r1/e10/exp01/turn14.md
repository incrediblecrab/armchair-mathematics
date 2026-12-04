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

def cwCoeffCone (I J : Type) [Fintype I] [Fintype J] : Set (cwCoeff I J) :=
  {H | (∀ i j a b, H i j a b = H j i a b) ∧
       (∀ i j a b, H i j a b = H i j b a) ∧
       ∀ x y, 0 ≤ glueQ (cwEval H x) y}

private theorem cwClosedAll {E D : Type} [TopologicalSpace E]
    (p : D → E → Prop) (h : ∀ i, IsClosed {z : E | p i z}) :
    IsClosed {z : E | ∀ i, p i z} := by
  have he : {z : E | ∀ i, p i z} = ⋂ i, {z : E | p i z} := by
    ext z
    simp only [mem_setOf_eq, mem_iInter]
  rw [he]
  exact isClosed_iInter h

theorem cwCoeffCone_closed (I J : Type) [Fintype I] [Fintype J] :
    IsClosed (cwCoeffCone I J) := by
  have hI : IsClosed {H : cwCoeff I J | ∀ i j a b, H i j a b = H j i a b} := by
    refine cwClosedAll _ (fun i => cwClosedAll _ (fun j =>
      cwClosedAll _ (fun a => cwClosedAll _ (fun b => ?_))))
    apply isClosed_eq <;> fun_prop
  have hJ : IsClosed {H : cwCoeff I J | ∀ i j a b, H i j a b = H i j b a} := by
    refine cwClosedAll _ (fun i => cwClosedAll _ (fun j =>
      cwClosedAll _ (fun a => cwClosedAll _ (fun b => ?_))))
    apply isClosed_eq <;> fun_prop
  have hQ : IsClosed {H : cwCoeff I J | ∀ x y, 0 ≤ glueQ (cwEval H x) y} := by
    refine cwClosedAll _ (fun x => cwClosedAll _ (fun y => ?_))
    apply isClosed_le continuous_const
    change Continuous (fun H : cwCoeff I J =>
      ∑ a, ∑ b, y a * (∑ i, ∑ j, x i * H i j a b * x j) * y b)
    fun_prop
  exact hI.inter (hJ.inter hQ)

def cwPair {J : Type} [Fintype J] (Y : Matrix J J ℝ) (v w : J → ℝ) : ℝ :=
  ∑ j, v j * ∑ k, Y j k * w k

def cwExpand {D J : Type} [Fintype D] (F : D → J → ℝ) (w : D → ℝ) : J → ℝ :=
  fun j => ∑ i, w i * F i j

theorem cwQeqPair {J : Type} [Fintype J] (Y : Matrix J J ℝ) (v : J → ℝ) :
    glueQ Y v = cwPair Y v v := by
  simp [glueQ, cwPair, Finset.mul_sum, mul_assoc]

theorem cwPair_flip {J : Type} [Fintype J] (Y : Matrix J J ℝ) (v w : J → ℝ) :
    cwPair Y v w = cwPair Y.transpose w v := by
  simp only [cwPair, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cwPair_expand_left {D J : Type} [Fintype D] [Fintype J]
    (Y : Matrix J J ℝ) (F : D → J → ℝ) (w : D → ℝ) (v : J → ℝ) :
    cwPair Y (cwExpand F w) v = ∑ i, w i * cwPair Y (F i) v := by
  unfold cwPair cwExpand
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_assoc _ _ _

theorem cwPair_expand_right {D J : Type} [Fintype D] [Fintype J]
    (Y : Matrix J J ℝ) (v : J → ℝ) (F : D → J → ℝ) (w : D → ℝ) :
    cwPair Y v (cwExpand F w) = ∑ i, w i * cwPair Y v (F i) := by
  rw [cwPair_flip Y v (cwExpand F w), cwPair_expand_left]
  exact Finset.sum_congr rfl (fun i _ =>
    congrArg (w i * ·) (cwPair_flip Y v (F i)).symm)

theorem cwSingleCompression_form {D J : Type} [Fintype D] [Fintype J]
    (Y : Matrix J J ℝ) (F : D → J → ℝ) (w : D → ℝ) :
    glueQ (fun i k => cwPair Y (F i) (F k)) w = glueQ Y (cwExpand F w) := by
  rw [cwQeqPair Y, cwPair_expand_left]
  simp only [cwPair_expand_right]
  unfold glueQ
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

def cwPacked {D J U : Type} [Fintype U] [Fintype J] (F : U → D → J → ℝ)
    (Y : Matrix J J ℝ) : Matrix D D ℝ :=
  ∑ a, (fun i k => cwPair Y (F a i) (F a k) : Matrix D D ℝ)

theorem cwPacked_form {D J U : Type} [Fintype D] [Fintype J] [Fintype U]
    (F : U → D → J → ℝ) (Y : Matrix J J ℝ) (w : D → ℝ) :
    glueQ (cwPacked F Y) w = ∑ a, glueQ Y (cwExpand (F a) w) := by
  classical
  let A (a : U) : Matrix D D ℝ := fun i k => cwPair Y (F a i) (F a k)
  have he (s : Finset U) : glueQ (∑ a ∈ s, A a) w = ∑ a ∈ s, glueQ Y (cwExpand (F a) w) := by
    induction s using Finset.induction_on with
    | empty => simp [glueQ]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, glueQ_add, ih]
      exact congrArg (· + _) (cwSingleCompression_form Y (F a) w)
  exact he Finset.univ

theorem cwPacked_symm {D J U : Type} [Fintype J] [Fintype U]
    (F : U → D → J → ℝ) (Y : Matrix J J ℝ) (hs : Y.IsSymm) :
    (cwPacked F Y).IsSymm := by
  apply Matrix.ext
  intro i k
  change (cwPacked F Y) k i = (cwPacked F Y) i k
  simp only [cwPacked, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact (cwPair_flip Y (F a k) (F a i)).trans (by rw [show Y.transpose = Y from hs])

end
end FibreSum
```
