```lean
namespace OrbitReduction

private def splitCube (I J : Type*) : Cube (I ⊕ J) ≃ Cube I × Cube J where
  toFun x := (x ∘ Sum.inl, x ∘ Sum.inr)
  invFun p := Sum.elim p.1 p.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv p := by cases p; rfl

private theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℝ) :
    average (fun x => g (e x)) = average g := by
  classical
  unfold average
  rw [Fintype.card_congr e, e.sum_comp]

private theorem avg_pair {α β : Type*} [Fintype α] [Fintype β]
    (g : α → β → ℝ) :
    average (fun p : α × β => g p.1 p.2) = average (fun b => average (fun a => g a b)) := by
  classical
  unfold average
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  ring

private theorem avg_split {I J : Type*} [Fintype I] [Fintype J]
    (g : Cube I → Cube J → ℝ) :
    average (fun x : Cube (I ⊕ J) => g (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      average (fun u => average (fun y => g y u)) := by
  classical
  exact (avg_equiv (splitCube I J) (fun p => g p.1 p.2)).trans (avg_pair g)

private def permCube {I : Type*} (e : Equiv.Perm I) : Equiv.Perm (Cube I) where
  toFun y := y ∘ e
  invFun y := y ∘ e.symm
  left_inv y := by funext i; simp [Function.comp]
  right_inv y := by funext i; simp [Function.comp]

private theorem char_map {I : Type*} (e : Equiv.Perm I) (s : Finset I) (x : Cube I) :
    character (s.map e.toEmbedding) x = character s (x ∘ e) := by
  classical
  simp [character, Function.comp]

private theorem coeff_perm {I : Type*} [Fintype I] (e : Equiv.Perm I)
    (f : Cube I → ℝ) (s : Finset I) :
    fourierCoeff (fun x => f (x ∘ e)) s =
      fourierCoeff f (s.map e.symm.toEmbedding) := by
  classical
  unfold fourierCoeff
  calc
    _ = average (fun x => (fun y => f y * character (s.map e.symm.toEmbedding) y)
              (permCube e x)) := by
          congr 1
          funext x
          rw [char_map]
          simp [permCube, Function.comp_def]
    _ = _ := avg_equiv _ _

#check Finset.toLeft
#check Finset.toRight
#check Finset.toLeft_disjSum_toRight
#check Finset.disjSum_toLeft_toRight
#check Finset.prod_disjSum
#check Finset.card_disjSum
#check Finset.sup_le
#check Fintype.sum_sum_type
#check Finset.sum_comm
#check Finset.card_le_univ
#check Fintype.card_option
end OrbitReduction
```
