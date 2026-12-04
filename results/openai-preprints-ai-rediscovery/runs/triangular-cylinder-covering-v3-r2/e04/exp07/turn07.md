```lean
namespace RepairArrangement

abbrev ZVec := Fin 3 → ℤ
abbrev RVec := Fin 3 → ℝ

-- Eliminate y₃ using y₃ = 12 - y₀ - y₁ - y₂. These are the normals of
-- yᵢ, yᵢ+yⱼ, yᵢ-yⱼ, up to sign and ignoring integer constant terms.
def normals : List ZVec :=
  [![1,0,0], ![0,1,0], ![0,0,1], ![-1,-1,-1],
   ![1,1,0], ![1,-1,0], ![1,0,1], ![1,0,-1],
   ![0,-1,-1], ![2,1,1], ![0,1,1], ![0,1,-1],
   ![-1,0,-1], ![1,2,1], ![-1,-1,0], ![1,1,2]]

def crossI (a b : ZVec) : ZVec :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

def detI (a b c : ZVec) : ℤ :=
  a 0 * crossI b c 0 + a 1 * crossI b c 1 + a 2 * crossI b c 2

def evalN (a : ZVec) (x : RVec) : ℝ :=
  (a 0 : ℝ)*x 0 + (a 1 : ℝ)*x 1 + (a 2 : ℝ)*x 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem detCheck :
    (normals.all fun a => normals.all fun b => normals.all fun c =>
      decide (detI a b c = 0 ∨ detI a b c ∣ (3 : ℤ) ∨
        detI a b c ∣ (4 : ℤ))) = true := by decide

private theorem adjIdentity (a b c : ZVec) (x : RVec) (i : Fin 3) :
    (detI a b c : ℝ) * x i =
      (crossI b c i : ℝ) * evalN a x +
      (crossI c a i : ℝ) * evalN b x +
      (crossI a b i : ℝ) * evalN c x := by
  fin_cases i <;> simp [detI, crossI, evalN] <;> ring

-- Thus the two grids checked by RepairDual.vertex_bound suffice: a
-- vertex never requires looking at a mixed-denominator grid of twelfths.
theorem simplex_vertex_grid (a b c : ZVec) (ha : a ∈ normals)
    (hb : b ∈ normals) (hc : c ∈ normals) (hd : detI a b c ≠ 0)
    (x : RVec) (w : ℝ) (hs : x 0 + x 1 + x 2 + w = 12)
    (A B C : ℤ) (hA : evalN a x = A) (hB : evalN b x = B)
    (hC : evalN c x = C) :
    ∃ q : ℤ, (q = 3 ∨ q = 4) ∧
      (∀ i, ∃ z : ℤ, (q : ℝ) * x i = z) ∧
      ∃ z : ℤ, (q : ℝ) * w = z := by
  have ht := detCheck
  simp only [List.all_eq_true, decide_eq_true_eq] at ht
  have hdiv : ∃ q : ℤ, (q = 3 ∨ q = 4) ∧ detI a b c ∣ q := by
    rcases ht a ha b hb c hc with h | h | h
    · exact (hd h).elim
    · exact ⟨3, Or.inl rfl, h⟩
    · exact ⟨4, Or.inr rfl, h⟩
  obtain ⟨q, hq, k, hk⟩ := hdiv
  have hk' : (q : ℝ) = (detI a b c : ℝ) * k := by exact_mod_cast hk
  have whole (i : Fin 3) : ∃ z : ℤ, (q : ℝ) * x i = z := by
    refine ⟨k * (crossI b c i * A + crossI c a i * B + crossI a b i * C), ?_⟩
    calc
      (q : ℝ) * x i = (k : ℝ) * ((detI a b c : ℝ) * x i) := by rw [hk']; ring
      _ = _ := by rw [adjIdentity, hA, hB, hC] <;> push_cast <;> ring
  obtain ⟨n₀,h₀⟩ := whole 0
  obtain ⟨n₁,h₁⟩ := whole 1
  obtain ⟨n₂,h₂⟩ := whole 2
  refine ⟨q, hq, whole, 12*q-n₀-n₁-n₂, ?_⟩
  push_cast
  linear_combination (q : ℝ) * hs - h₀ - h₁ - h₂

end RepairArrangement
```
