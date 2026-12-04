```lean
namespace HallRouting

open _root_.Problem.Problem (signedNeighbor)

variable {V : Type} [Fintype V]
attribute [local instance] Classical.propDecidable

noncomputable def pooled (B : V → V → ℚ) (l : V) (t : V → V → V → ℚ)
    (u j : V) : ℚ := ∑ v, B l v * t v u j

theorem pooled_divergence (r : V → V → Prop) (B : V → V → ℚ)
    (k d l : V) (t : V → V → V → ℚ)
    (hout : ∀ v u, (∑ j, t v u j) =
      (if r v u then 2 * B u k else 0) - (if v = k ∧ u = d then 1 else 0))
    (hin : ∀ v j, (∑ u, t v u j) =
      if j ∈ firstNeighbors r v ∪ secondNeighbors r v then B j k else 0)
    (hinv : ∀ u, (∑ v, B l v * (signedNeighbor r v u : ℚ)) =
      if u = l then 1 else 0) (u : V) :
    (∑ j, pooled B l t u j) - (∑ j, pooled B l t j u) =
      B l k * ((if u = l then 1 else 0) - (if u = d then 1 else 0)) := by
  classical
  have term (v : V) :
      B l v * (if r v u then 2 * B u k else 0) -
        B l v * (if u ∈ firstNeighbors r v ∪ secondNeighbors r v then B u k else 0) =
      B u k * (B l v * (signedNeighbor r v u : ℚ)) := by
    by_cases h : r v u
    · simp [signedNeighbor, firstNeighbors, secondNeighbors, h] <;> ring
    · by_cases hs : u ∈ secondNeighbors r v <;>
        simp [Finset.mem_union, signedNeighbor, firstNeighbors, h, hs] <;> ring
  have row (v : V) :
      B l v * (∑ j, t v u j) - B l v * (∑ j, t v j u) =
      B u k * (B l v * (signedNeighbor r v u : ℚ)) -
        (if v = k ∧ u = d then B l v else 0) := by
    rw [hout, hin, mul_sub, sub_right_comm, term]
    by_cases h : v = k ∧ u = d <;> simp [h]
  have swap (f : V → V → ℚ) :
      (∑ j, ∑ v, B l v * f v j) = ∑ v, B l v * (∑ j, f v j) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have loss : (∑ v : V, if v = k ∧ u = d then B l v else 0) =
      (if u = d then B l k else 0) := by
    by_cases h : u = d <;> simp [h]
  unfold pooled
  rw [swap (fun v j => t v u j), swap (fun v j => t v j u), ← Finset.sum_sub_distrib]
  simp_rw [row]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hinv u, loss, mul_sub]
  simp only [mul_ite, mul_one, mul_zero]
  by_cases h : u = l <;> simp [h]

end HallRouting
```
