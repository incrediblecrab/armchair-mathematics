```lean
namespace FibreSum

noncomputable section
open scoped BigOperators
open Set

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

def cwPull {X E F : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (v : X →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : F →ₗ[ℝ] E) : X →ₗ[ℝ] F →ₗ[ℝ] ℝ where
  toFun x := (v x).comp g
  map_add' x y := by ext w; simp
  map_smul' c x := by ext w; simp

def CWWitness.ofEmbedding {X E U J R : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E] [Fintype U] [Fintype J] [Fintype R]
    {Q : X → Matrix J J ℝ}
    (K : E →ₗ[ℝ] (U → J → ℝ)) (hi : Function.Injective K)
    (V : R → X →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hb : ∀ x w, (∑ r, (V r x w)^2) ≤ cwForm (Q x) (K w))
    (ha : ∀ x (y : J → ℝ), (∑ j, y j^2) = 1 →
      ∃ (u : U → ℝ) (v : E), K v = cwTensor u y ∧
        (∑ i, u i^2) = 1 ∧ (∑ r, (V r x v)^2) = glueQ (Q x) y) :
    CWWitness (U := U) (R := R) Q := by
  let L : E ≃ₗ[ℝ] K.range := LinearEquiv.ofInjective K hi
  let B := fun r => cwPull (V r) L.symm.toLinearMap
  have hK (w : K.range) : K (L.symm w) = w.val :=
    congrArg Subtype.val (L.apply_symm_apply w)
  have he (x : X) (w : K.range) : cwEnergy B x w = ∑ r, (V r x (L.symm w))^2 := rfl
  refine ⟨K.range, B, ?_, ?_⟩
  · intro x w
    simpa only [he, hK] using hb x (L.symm w)
  · intro x y hy
    obtain ⟨u, v, hv, hu, hE⟩ := ha x y hy
    have hm : cwTensor u y ∈ K.range := ⟨v, hv⟩
    have hw : (⟨cwTensor u y, hm⟩ : K.range) = L v := Subtype.ext hv.symm
    exact ⟨u, hm, hu, by simpa only [he, hw, LinearEquiv.symm_apply_apply] using hE⟩

def CWWitness.scale {X U J R : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype U] [Fintype J] [Fintype R] {Q : X → Matrix J J ℝ}
    (h : CWWitness (U := U) (R := R) Q) (c : ℝ) (hc : 0 ≤ c) :
    CWWitness (U := U) (R := R) (fun x => c • Q x) := by
  let V := fun r => Real.sqrt c • h.V r
  have he (x : X) (w : h.W) : cwEnergy V x w = c * cwEnergy h.V x w := by
    simp only [cwEnergy, V, LinearMap.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt hc, Finset.mul_sum]
  have hf (x : X) (w : h.W) : cwForm (c • Q x) w.val = c * cwForm (Q x) w.val := by
    simp only [cwForm, glueQ_smul, Finset.mul_sum]
  refine ⟨h.W, V, ?_, ?_⟩
  · intro x w
    rw [he, hf]
    exact mul_le_mul_of_nonneg_left (h.bound x w) hc
  · intro x y hy
    obtain ⟨u, hm, hu, huE⟩ := h.attain x y hy
    exact ⟨u, hm, hu, by rw [he, huE, glueQ_smul]⟩

theorem cwTraceBase_extend {E : Type} [AddCommGroup E] [Module ℝ E]
    (K S : Set E) (τ : E →ₗ[ℝ] ℝ)
    (hK : ∀ (c : ℝ), 0 < c → ∀ x ∈ K, c • x ∈ K)
    (hτ : ∀ x ∈ K, x ≠ 0 → 0 < τ x)
    (h0 : (0 : E) ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hsmul : ∀ (c : ℝ), 0 ≤ c → ∀ x ∈ S, c • x ∈ S)
    (hgen : {x ∈ K | τ x = 1} ⊆
      convexHull ℝ (({x ∈ K | τ x = 1} : Set E).extremePoints ℝ))
    (hext : ({x ∈ K | τ x = 1} : Set E).extremePoints ℝ ⊆ S) :
    K ⊆ S := by
  have hc : Convex ℝ S := by
    intro x hx y hy a b ha hb _
    exact hadd _ (hsmul a ha x hx) _ (hsmul b hb y hy)
  have hbase := hgen.trans (convexHull_min hext hc)
  intro x hx
  by_cases hz : x = 0
  · simpa only [hz] using h0
  have hp := hτ x hx hz
  have hn : (τ x)⁻¹ • x ∈ S := by
    apply hbase
    exact ⟨hK _ (inv_pos.mpr hp) x hx, by simp [hp.ne']⟩
  simpa only [smul_smul, mul_inv_cancel₀ hp.ne', one_smul] using hsmul _ hp.le _ hn

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Set E) (hS : IsCompact S) (hc : Convex ℝ S) :
    convexHull ℝ (S.extremePoints ℝ) = S := by
  exact?

end
end FibreSum
```
