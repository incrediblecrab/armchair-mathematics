```lean
noncomputable section
open Polynomial
namespace Mom

variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]

def gen (G : ι → A) (x : ι → ℝ) : A := ∑ i, x i • G i

def sand (L : A →ₗ[ℝ] ℝ) (u v : A) : A →ₗ[ℝ] ℝ :=
  (L.comp (LinearMap.mulRight ℝ v)).comp (LinearMap.mulLeft ℝ (star u))

def block {N : ℕ} (L : A →ₗ[ℝ] ℝ) (w : Fin N → A) (a : A) :
    Matrix (Fin N) (Fin N) ℝ := fun j k => sand L (w j) (w k) a

def mix {N : ℕ} (w : Fin N → A) (v : Fin N → ℝ) : A := ∑ j, v j • w j

theorem block_sum {N : ℕ} (L : A →ₗ[ℝ] ℝ) (w : Fin N → A) (G : ι → A) (x : ι → ℝ) :
    (∑ i, x i • block L w (G i)) = block L w (gen G x) := by
  ext j k
  simp [block, gen, Matrix.sum_apply]

theorem block_symm {N : ℕ} (L : A →ₗ[ℝ] ℝ) (w : Fin N → A) (a : A)
    (hL : ∀ z, L (star z) = L z) (ha : star a = a) : (block L w a).IsSymm := by
  ext j k
  change L (star (w k) * a * w j) = L (star (w j) * a * w k)
  simpa only [star_mul, star_star, ha, mul_assoc] using hL (star (w j) * a * w k)

theorem gen_star (G : ι → A) (x : ι → ℝ) (hG : ∀ i, star (G i) = G i) :
    star (gen G x) = gen G x := by simp [gen, star_smul, hG]

theorem block_quad {N : ℕ} (L : A →ₗ[ℝ] ℝ) (w : Fin N → A) (a : A) (v : Fin N → ℝ) :
    glueQ (block L w a) v = sand L (mix w v) (mix w v) a := by
  simp [glueQ, block, sand, mix, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, star_smul, mul_left_comm, mul_comm, mul_assoc]

theorem pencil_of_sand {N : ℕ} (hN : 0 < N) (L : A →ₗ[ℝ] ℝ) (w : Fin N → A)
    (G : ι → A) (hL : ∀ z, L (star z) = L z) (hG : ∀ i, star (G i) = G i)
    (K : Set (ι → ℝ))
    (hK : ∀ x, x ∈ K ↔ ∀ v ∈ Submodule.span ℝ (Set.range w), 0 ≤ sand L v v (gen G x)) :
    IsSpectrahedral K := by
  classical
  refine ⟨N, hN, fun i => block L w (G i), fun i => block_symm L w _ hL (hG i), ?_⟩
  ext x
  change x ∈ K ↔ (∑ i, x i • block L w (G i)).PosSemidef
  rw [block_sum, hK, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hs := block_symm L w _ hL (gen_star G x hG)
  constructor
  · intro h
    constructor
    · ext j k
      exact congrFun (congrFun hs j) k
    · intro v
      rw [← glueQ_eq, block_quad]
      exact h _ ((Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨v,rfl⟩)
  · rintro ⟨_, hp⟩ z hz
    obtain ⟨v,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
    simpa only [← glueQ_eq, block_quad, mix] using hp v

theorem poly_star (a : A) (ha : star a = a) (f : Polynomial ℝ) :
    star (aeval a f) = aeval a f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
      ← Algebra.smul_def]
    simp [star_smul, ha]

def push (L : A →ₗ[ℝ] ℝ) (v a : A) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  (sand L v v).comp (aeval a).toLinearMap

theorem push_sq (L : A →ₗ[ℝ] ℝ) (v a : A) (ha : star a = a) (s : Polynomial ℝ) :
    push L v a (s^2) = L (star (aeval a s * v) * (aeval a s * v)) := by
  simp [push, sand, sq, star_mul, poly_star a ha, mul_assoc]

theorem push_test (L : A →ₗ[ℝ] ℝ) (a : A) (ha : star a = a) (s : Polynomial ℝ) :
    sand L (aeval a s) (aeval a s) a = L (aeval a (s * X * s)) := by
  simp [sand, poly_star a ha]

theorem sum_strict {α : Type} (rs : List α) (f : α → ℝ)
    (h : ∀ a ∈ rs, f a ≤ 0) (hh : ∃ a ∈ rs, f a < 0) : (rs.map f).sum < 0 := by
  have aux (l : List α) (hl : ∀ z ∈ l, f z ≤ 0) : (l.map f).sum ≤ 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      exact add_nonpos (hl _ (List.mem_cons_self ..))
        (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
  induction rs with
  | nil => simp at hh
  | cons a rs ih =>
    have ht (z) (hz : z ∈ rs) := h z (List.mem_cons_of_mem _ hz)
    obtain ⟨z,hz,hneg⟩ := hh
    rcases List.mem_cons.mp hz with he | he
    · subst z
      exact add_neg_of_neg_of_nonpos hneg (aux rs ht)
    · exact add_neg_of_nonpos_of_neg (h a (List.mem_cons_self ..)) (ih ht ⟨z,he,hneg⟩)

end Mom
end
```
