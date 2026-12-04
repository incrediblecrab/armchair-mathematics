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
    simp only [Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (t i * ·) (hc i (b k) (b j)))
  have hn : 0 < Module.finrank ℝ E := by exact?
  refine ⟨n, hn, A, ha, Set.ext (fun t => ?_)⟩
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

def cwPair {J : Type} [Fintype J] (Y : Matrix J J ℝ) (v w : J → ℝ) : ℝ :=
  ∑ j, v j * ∑ k, Y j k * w k

def cwPacked {D J U : Type} [Fintype U] [Fintype J] (F : U → D → J → ℝ)
    (Y : Matrix J J ℝ) : Matrix D D ℝ :=
  ∑ a, (fun i k => cwPair Y (F a i) (F a k) : Matrix D D ℝ)

theorem cwPacked_symm {D J U : Type} [Fintype J] [Fintype U]
    (F : U → D → J → ℝ) (Y : Matrix J J ℝ) (hs : Y.IsSymm) :
    (cwPacked F Y).IsSymm := by
  apply Matrix.ext
  intro i k
  change (∑ a, (fun (i k : D) => cwPair Y (F a i) (F a k))) k i =
    (∑ a, (fun (i k : D) => cwPair Y (F a i) (F a k))) i k
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [cwPair, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  have he : Y l j = Y j l := congrFun (congrFun hs j) l
  rw [he]
  ring

end
end FibreSum
```
