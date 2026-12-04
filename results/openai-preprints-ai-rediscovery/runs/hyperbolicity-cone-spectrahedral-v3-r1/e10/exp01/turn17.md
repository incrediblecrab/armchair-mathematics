```lean
namespace FibreSum

noncomputable section
open scoped BigOperators

theorem cwBilin_spectrahedral {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (B : ι → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    IsSpectrahedral {t : ι → ℝ | ∀ v : E, 0 ≤ ∑ i, t i * B i v v} := by
  classical
  let n := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let F (z : Fin n → ℝ) : E := ∑ k, z k • b k
  have hs : Function.Surjective F := fun v => ⟨fun k => b.repr v k, b.sum_repr v⟩
  let C (i : ι) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := (2 : ℝ)⁻¹ • (B i + (B i).flip)
  have hc (i : ι) (v w : E) : C i v w = C i w v := by
    change (2:ℝ)⁻¹ * (B i v w + B i w v) = (2:ℝ)⁻¹ * (B i w v + B i v w)
    rw [add_comm (B i v w)]
  have hd (i : ι) (v : E) : C i v v = B i v v := by
    change (2:ℝ)⁻¹ * (B i v v + B i v v) = B i v v
    ring
  let A (i : ι) : Matrix (Fin n) (Fin n) ℝ := fun j k => C i (b j) (b k)
  have ha (i : ι) : (A i).IsSymm := by
    ext j k
    exact hc i (b k) (b j)
  have hsingle (i : ι) (z : Fin n → ℝ) : glueQ (A i) z = B i (F z) (F z) := by
    rw [← hd]
    simp only [F, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, glueQ, A]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [hc i (b k) (b j)]
    ring
  have htotal (t : ι → ℝ) (z : Fin n → ℝ) (S : Finset ι) :
      glueQ (∑ i ∈ S, t i • A i) z = ∑ i ∈ S, t i * B i (F z) (F z) := by
    induction S using Finset.induction_on with
    | empty => simp [glueQ]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, glueQ_add, glueQ_smul, hsingle, ih]
  have hherm (t : ι → ℝ) : (∑ i, t i • A i).IsHermitian := by
    ext j k
    change (∑ i, t i • A i) k j = (∑ i, t i • A i) j k
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (t i * ·) (hc i (b k) (b j)))
  refine ⟨n, (Module.finrank_pos_iff_of_free ℝ E).2 inferInstance, A, ha, Set.ext (fun t => ?_)⟩
  change (∀ v : E, 0 ≤ ∑ i, t i * B i v v) ↔ (∑ i, t i • A i).PosSemidef
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨hherm t, fun z => ?_⟩
    rw [← glueQ_eq, htotal]
    exact h (F z)
  · rintro ⟨_, h⟩ v
    obtain ⟨z, rfl⟩ := hs v
    simpa only [← glueQ_eq, htotal] using h z

theorem cwLinearDiag_spectrahedral {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → (ι → ℝ) →ₗ[ℝ] ℝ)
    (diag : ∀ t : ι → ℝ, ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ∀ v, B v v = L v t) :
    IsSpectrahedral {t : ι → ℝ | ∀ v : E, 0 ≤ L v t} := by
  classical
  let e (i : ι) : ι → ℝ := fun j => if i = j then 1 else 0
  choose B hB using fun i => diag (e i)
  have ht (t : ι → ℝ) : ∑ i, t i • e i = t := by
    funext j
    simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite, smul_eq_mul]
  have he (v : E) (t : ι → ℝ) : (∑ i, t i * B i v v) = L v t := by
    calc
      _ = L v (∑ i, t i • e i) := by simp only [map_sum, map_smul, smul_eq_mul, hB]
      _ = _ := congrArg (L v) (ht t)
  simpa only [he] using cwBilin_spectrahedral B

def cwPure {E : Type} [AddCommGroup E] [Module ℝ E] (f g : E →ₗ[ℝ] ℝ) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ := f.smulRight g

theorem cwPure_apply {E : Type} [AddCommGroup E] [Module ℝ E] (f g : E →ₗ[ℝ] ℝ)
    (v w : E) : cwPure f g v w = f v * g w := rfl

abbrev cwBoard (R W : Type) := ℝ × (R → ℝ) × W

section Board
variable {U J R : Type} [Fintype U] [Fintype J] [Fintype R]
variable (W : Submodule ℝ (U → J → ℝ))
local notation "E" => cwBoard R W

def cwHead : E →ₗ[ℝ] ℝ where
  toFun p := p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwRow (r : R) : E →ₗ[ℝ] ℝ where
  toFun p := p.2.1 r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwWproj : E →ₗ[ℝ] W where
  toFun p := p.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwEntry (a : U) (j : J) : E →ₗ[ℝ] ℝ where
  toFun p := p.2.2.val a j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwBoardBilin (s : ℝ) (Y : Matrix J J ℝ) (V : R → W →ₗ[ℝ] ℝ) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  s • cwPure (cwHead W) (cwHead W) +
    (∑ a, ∑ j, ∑ k, Y j k • cwPure (cwEntry W a j) (cwEntry W a k)) +
    ∑ r, ((2:ℝ) • cwPure (cwRow W r) ((V r).comp (cwWproj W)) +
      s • cwPure (cwRow W r) (cwRow W r))

theorem cwBoardBilin_diag (s : ℝ) (Y : Matrix J J ℝ) (V : R → W →ₗ[ℝ] ℝ) (p : E) :
    cwBoardBilin W s Y V p p =
      s * p.1^2 + (∑ a, glueQ Y (p.2.2.val a)) +
        ∑ r, (2 * p.2.1 r * V r p.2.2 + s * (p.2.1 r)^2) := by
  simp only [cwBoardBilin, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, cwPure_apply, LinearMap.comp_apply, glueQ]
  change s * (p.1 * p.1) +
      (∑ a, ∑ j, ∑ k, Y j k * (p.2.2.val a j * p.2.2.val a k)) +
      (∑ r, (2 * (p.2.1 r * V r p.2.2) + s * (p.2.1 r * p.2.1 r))) = _
  simp only [sq, mul_assoc, mul_comm, mul_left_comm]

variable {ι : Type} [Fintype ι]
local notation "T" => (ι → ℝ)

def cwBoardL (s : T →ₗ[ℝ] ℝ) (Y : J → J → T →ₗ[ℝ] ℝ)
    (V : R → T →ₗ[ℝ] W →ₗ[ℝ] ℝ) (p : E) : T →ₗ[ℝ] ℝ :=
  p.1^2 • s +
    (∑ a, ∑ j, ∑ k, (p.2.2.val a j * p.2.2.val a k) • Y j k) +
    ∑ r, ((2*p.2.1 r) • ((V r).flip p.2.2) + (p.2.1 r)^2 • s)

theorem cwBoardL_apply (s : T →ₗ[ℝ] ℝ) (Y : J → J → T →ₗ[ℝ] ℝ)
    (V : R → T →ₗ[ℝ] W →ₗ[ℝ] ℝ) (p : E) (t : T) :
    cwBoardL W s Y V p t =
      s t * p.1^2 + (∑ a, glueQ (fun j k => Y j k t) (p.2.2.val a)) +
        ∑ r, (2 * p.2.1 r * V r t p.2.2 + s t * (p.2.1 r)^2) := by
  simp only [cwBoardL, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, smul_eq_mul, glueQ, mul_assoc, mul_comm, mul_left_comm]

theorem cwBoard_spectrahedral (s : T →ₗ[ℝ] ℝ) (Y : J → J → T →ₗ[ℝ] ℝ)
    (V : R → T →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    IsSpectrahedral {t : T | 0 ≤ s t ∧ ∀ (w : W) (z : R → ℝ),
      0 ≤ (∑ a, glueQ (fun j k => Y j k t) (w.val a)) +
        ∑ r, (2*z r*V r t w + s t*(z r)^2)} := by
  classical
  have h := cwLinearDiag_spectrahedral (cwBoardL W s Y V)
    (fun t => ⟨cwBoardBilin W (s t) (fun j k => Y j k t) (fun r => V r t),
      fun p => (cwBoardBilin_diag W _ _ _ p).trans (cwBoardL_apply W s Y V p t).symm⟩)
  convert h using 1
  ext t
  change (_ ∧ _) ↔ ∀ p : E, 0 ≤ cwBoardL W s Y V p t
  simp only [cwBoardL_apply]
  constructor
  · rintro ⟨hs,hp⟩ p
    have hh := hp p.2.2 p.2.1
    rw [add_assoc]
    exact add_nonneg (mul_nonneg hs (sq_nonneg _)) hh
  · intro hp
    refine ⟨?_, fun w z => ?_⟩
    · simpa [glueQ] using hp (1, 0, 0)
    · simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] using hp (0, z, w)

end Board
end
end FibreSum
```
