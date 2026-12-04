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
    simpa [glueQ, ite_mul, mul_ite] using hh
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
    refine cwScalar_vanish _ ?_ (hp x) ?_
    · intro a b
      exact congrArg (fun M : Matrix I I ℝ => glueQ M x)
        (funext fun i => funext fun j => hsJ i j a b)
    · intro a
      change glueQ (fun i j => H i j a a) x = 0
      simp [glueQ, haa]
  funext i j a b
  refine cwScalar_vanish (fun k l => H k l a b) (fun k l => hsI k l a b) ?_ ?_ i j
  · intro x
    exact (hzero x a b).ge
  · intro k
    have hh := hzero (fun l => if l=k then 1 else 0) a b
    change glueQ (fun p q => H p q a b) (fun l => if l=k then 1 else 0) = 0 at hh
    simpa [glueQ, ite_mul, mul_ite] using hh

theorem cwCoeffCone_closed (I J : Type) [Fintype I] [Fintype J] :
    IsClosed (cwCoeffCone I J) := by
  have hI : IsClosed {H : cwCoeff I J | ∀ i j a b, H i j a b = H j i a b} := by
    repeat' apply isClosed_setOf_forall
    apply isClosed_eq <;> fun_prop
  have hJ : IsClosed {H : cwCoeff I J | ∀ i j a b, H i j a b = H i j b a} := by
    repeat' apply isClosed_setOf_forall
    apply isClosed_eq <;> fun_prop
  have hQ : IsClosed {H : cwCoeff I J | ∀ x y, 0 ≤ glueQ (cwEval H x) y} := by
    apply isClosed_setOf_forall
    intro x
    apply isClosed_setOf_forall
    intro y
    apply isClosed_le continuous_const
    change Continuous (fun H : cwCoeff I J =>
      ∑ a, ∑ b, y a * (∑ i, ∑ j, x i * H i j a b * x j) * y b)
    fun_prop
  exact hI.inter (hJ.inter hQ)

theorem cwCoeffCone_add {I J : Type} [Fintype I] [Fintype J]
    {H G : cwCoeff I J} (h : H ∈ cwCoeffCone I J) (g : G ∈ cwCoeffCone I J) :
    H + G ∈ cwCoeffCone I J := by
  refine ⟨fun i j a b => congrArg₂ (· + ·) (h.1 i j a b) (g.1 i j a b),
    fun i j a b => congrArg₂ (· + ·) (h.2.1 i j a b) (g.2.1 i j a b), ?_⟩
  intro x y
  rw [map_add]
  change 0 ≤ glueQ (cwEval H x + cwEval G x) y
  rw [glueQ_add]
  exact add_nonneg (h.2.2 x y) (g.2.2 x y)

theorem cwCoeffCone_scale {I J : Type} [Fintype I] [Fintype J]
    (c : ℝ) (hc : 0 ≤ c) {H : cwCoeff I J} (h : H ∈ cwCoeffCone I J) :
    c • H ∈ cwCoeffCone I J := by
  refine ⟨fun i j a b => congrArg (c * ·) (h.1 i j a b),
    fun i j a b => congrArg (c * ·) (h.2.1 i j a b), ?_⟩
  intro x y
  rw [map_smul]
  change 0 ≤ glueQ (c • cwEval H x) y
  rw [glueQ_smul]
  exact mul_nonneg hc (h.2.2 x y)

theorem cwCoeffCone_convex (I J : Type) [Fintype I] [Fintype J] :
    Convex ℝ (cwCoeffCone I J) := by
  intro _ h _ g a b ha hb _
  exact cwCoeffCone_add (cwCoeffCone_scale a ha h) (cwCoeffCone_scale b hb g)

theorem cwBase_extreme_iff {E : Type} [AddCommGroup E] [Module ℝ E]
    (K : Set E) (τ : E →ₗ[ℝ] ℝ)
    (hscale : ∀ (c : ℝ), 0 < c → ∀ u ∈ K, c • u ∈ K)
    (hpos : ∀ u ∈ K, u ≠ 0 → 0 < τ u) {x : E} (hx : x ∈ K) (hn : τ x = 1) :
    x ∈ ({v ∈ K | τ v = 1} : Set E).extremePoints ℝ ↔
      ∀ u ∈ K, ∀ v ∈ K, u + v = x → ∃ c : ℝ, 0 ≤ c ∧ u = c • x := by
  constructor
  · intro he u hu v hv huv
    by_cases h0 : u = 0
    · exact ⟨0, le_rfl, by simpa using h0⟩
    by_cases h1 : v = 0
    · exact ⟨1, zero_le_one, by simpa [h1] using huv⟩
    have htu := hpos u hu h0
    have htv := hpos v hv h1
    have hsum : τ u + τ v = 1 := by rw [← map_add, huv, hn]
    have normmem (w : E) (hw : w ∈ K) (ht : 0 < τ w) :
        (τ w)⁻¹ • w ∈ ({z ∈ K | τ z = 1} : Set E) :=
      ⟨hscale _ (inv_pos.mpr ht) w hw, by simp [ht.ne']⟩
    have heq : (τ u)⁻¹ • u = x := he.2 (normmem u hu htu) (normmem v hv htv)
      ⟨τ u, τ v, htu, htv, hsum, by simpa [smul_smul, htu.ne', htv.ne'] using huv⟩
    exact ⟨τ u, htu.le, by rw [← heq, smul_smul, mul_inv_cancel₀ htu.ne', one_smul]⟩
  · intro h
    refine ⟨⟨hx, hn⟩, ?_⟩
    rintro u hu v hv ⟨a,b,ha,hb,_,he⟩
    obtain ⟨c, _, hc⟩ := h _ (hscale a ha u hu.1) _ (hscale b hb v hv.1) he
    have hac : a = c := by simpa [hu.2, hn] using congrArg τ hc
    rw [← hac] at hc
    simpa [smul_smul, ha.ne'] using congrArg (fun w : E => a⁻¹ • w) hc

end
end FibreSum
```
