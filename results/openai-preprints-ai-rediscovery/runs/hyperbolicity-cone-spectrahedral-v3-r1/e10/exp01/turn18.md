```lean
namespace FibreSum

noncomputable section
open scoped BigOperators

def cwTensor {U J : Type} (u : U → ℝ) (y : J → ℝ) : U → J → ℝ :=
  fun a j => u a * y j

def cwForm {U J : Type} [Fintype U] [Fintype J]
    (Y : Matrix J J ℝ) (w : U → J → ℝ) : ℝ := ∑ a, glueQ Y (w a)

def cwEnergy {X U J R : Type} [AddCommGroup X] [Module ℝ X] [Fintype R]
    {W : Submodule ℝ (U → J → ℝ)}
    (V : R → X →ₗ[ℝ] W →ₗ[ℝ] ℝ) (x : X) (w : W) : ℝ := ∑ r, (V r x w)^2

structure CWWitness {X U J R : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype U] [Fintype J] [Fintype R] (Q : X → Matrix J J ℝ) where
  W : Submodule ℝ (U → J → ℝ)
  V : R → X →ₗ[ℝ] W →ₗ[ℝ] ℝ
  bound : ∀ x (w : W), cwEnergy V x w ≤ cwForm (Q x) w.val
  attain : ∀ x (y : J → ℝ), (∑ j, y j ^ 2) = 1 →
    ∃ (u : U → ℝ) (hm : cwTensor u y ∈ W),
      (∑ a, u a ^ 2) = 1 ∧ cwEnergy V x ⟨cwTensor u y, hm⟩ = glueQ (Q x) y

theorem cwQ_scale {J : Type} [Fintype J] (M : Matrix J J ℝ) (c : ℝ) (y : J → ℝ) :
    glueQ M (c • y) = c ^ 2 * glueQ M y := by
  simp only [glueQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cwForm_tensor {U J : Type} [Fintype U] [Fintype J]
    (Y : Matrix J J ℝ) (u : U → ℝ) (y : J → ℝ) :
    cwForm Y (cwTensor u y) = (∑ a, u a^2) * glueQ Y y := by
  change (∑ a, glueQ Y (u a • y)) = _
  simp only [cwQ_scale, Finset.sum_mul]

theorem cwQ_test_unit {J : Type} [Fintype J] (M N : Matrix J J ℝ) (a b : ℝ)
    (h : ∀ y : J → ℝ, (∑ j, y j ^ 2) = 1 → a * glueQ M y ≤ b * glueQ N y) :
    ∀ y : J → ℝ, a * glueQ M y ≤ b * glueQ N y := by
  classical
  intro y
  let d := ∑ j, y j ^ 2
  have hd : 0 ≤ d := Finset.sum_nonneg (fun j _ => sq_nonneg (y j))
  by_cases hd0 : d = 0
  · have hy : y = 0 := by
      funext j
      have hj := Finset.single_le_sum (s := Finset.univ) (f := fun k => y k ^ 2)
        (fun k _ => sq_nonneg (y k)) (Finset.mem_univ j)
      change y j ^ 2 ≤ d at hj
      change y j = 0
      nlinarith only [hj, hd0, sq_nonneg (y j)]
    simp [hy, glueQ]
  · let c := (Real.sqrt d)⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 (lt_of_le_of_ne hd (Ne.symm hd0)))
    have hy : (∑ j, ((c • y) j)^2) = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      change (Real.sqrt d)⁻¹ ^ 2 * d = 1
      rw [inv_pow, Real.sq_sqrt hd, inv_mul_cancel₀ hd0]
    have hh := h (c • y) hy
    simp only [cwQ_scale] at hh
    by_contra! hbad
    nlinarith only [hh, mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hbad)]

theorem CWWitness.scaled_test {X U J R : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype U] [Fintype J] [Fintype R] {Q : X → Matrix J J ℝ}
    (h : CWWitness (U := U) (R := R) Q) (x : X) (Y : Matrix J J ℝ)
    (a b : ℝ) (ha : 0 ≤ a) :
    (∀ w : h.W, a * cwEnergy h.V x w ≤ b * cwForm Y w.val) ↔
      ∀ y : J → ℝ, a * glueQ (Q x) y ≤ b * glueQ Y y := by
  constructor
  · intro hw
    apply cwQ_test_unit
    intro y hy
    obtain ⟨u, hm, hu, he⟩ := h.attain x y hy
    have hh := hw ⟨cwTensor u y, hm⟩
    change a * cwEnergy h.V x ⟨cwTensor u y, hm⟩ ≤ b * cwForm Y (cwTensor u y) at hh
    simpa only [he, cwForm_tensor, hu, one_mul] using hh
  · intro hy w
    calc
      a * cwEnergy h.V x w ≤ a * cwForm (Q x) w.val :=
        mul_le_mul_of_nonneg_left (h.bound x w) ha
      _ ≤ b * cwForm Y w.val := by
        simpa only [cwForm, Finset.mul_sum] using
          (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hy (w.val i)))

theorem cwSchur_square {R : Type} [Fintype R] (s b : ℝ) (v z : R → ℝ) :
    s * (b + ∑ r, (2 * z r * v r + s * (z r)^2)) =
      s*b - ∑ r, (v r)^2 + ∑ r, (s * z r + v r)^2 := by
  rw [mul_add, Finset.mul_sum]
  have h : (∑ r, s * (2 * z r * v r + s * (z r)^2)) =
      (∑ r, (s * z r + v r)^2) - ∑ r, (v r)^2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [h]
  ring

theorem cwSchur_scalar {R : Type} [Fintype R] (s b : ℝ)
    (hs : 0 ≤ s) (v : R → ℝ) :
    (∀ z : R → ℝ, 0 ≤ b + ∑ r, (2 * z r * v r + s * (z r)^2)) ↔
      0 ≤ b ∧ (∑ r, (v r)^2) ≤ s*b := by
  classical
  constructor
  · intro hp
    refine ⟨by simpa using hp (fun _ => 0), ?_⟩
    by_cases h0 : s = 0
    · subst s
      let E := ∑ r, (v r)^2
      by_contra! hbad
      have hE : 0 < E := by simpa [E] using hbad
      let c := -(b+1)/(2*E)
      have hc : (2*c)*E = -(b+1) := by
        dsimp [c]
        field_simp [hE.ne']
      have hh := hp (fun r => c * v r)
      have he (r : R) : 2 * (c * v r) * v r = (2*c) * (v r)^2 := by ring
      simp only [zero_mul, add_zero, he, ← Finset.mul_sum] at hh
      change 0 ≤ b + (2*c)*E at hh
      rw [hc] at hh
      linarith
    · let z := fun r => -(v r) / s
      have he (r : R) : s * z r + v r = 0 := by
        dsimp [z]
        field_simp [h0]
        ring
      have hh := mul_nonneg hs (hp z)
      rw [cwSchur_square] at hh
      simpa only [he, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero,
        sub_nonneg] using hh
  · rintro ⟨hb, hE⟩ z
    by_cases h0 : s = 0
    · subst s
      have hz (r : R) : v r = 0 := by
        have hh := Finset.single_le_sum (s := Finset.univ) (f := fun i => (v i)^2)
          (fun i _ => sq_nonneg (v i)) (Finset.mem_univ r)
        nlinarith only [hh, hE, sq_nonneg (v r)]
      simpa [hz] using hb
    · apply nonneg_of_mul_nonneg_right (a := s) _ (lt_of_le_of_ne hs (Ne.symm h0))
      rw [cwSchur_square]
      exact add_nonneg (sub_nonneg.mpr hE) (Finset.sum_nonneg fun r _ => sq_nonneg _)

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

theorem CWWitness.schur_spectrahedral {ι X U J R : Type} [Fintype ι] [AddCommGroup X]
    [Module ℝ X] [Fintype U] [Fintype J] [Fintype R] {Q : X → Matrix J J ℝ}
    (h : CWWitness (U := U) (R := R) Q)
    (s : (ι → ℝ) →ₗ[ℝ] ℝ) (Y : J → J → (ι → ℝ) →ₗ[ℝ] ℝ)
    (input : (ι → ℝ) →ₗ[ℝ] X) :
    IsSpectrahedral {t : ι → ℝ | 0 ≤ s t ∧
      (∀ y, 0 ≤ glueQ (fun j k => Y j k t) y) ∧
      ∀ y, glueQ (Q (input t)) y ≤ s t * glueQ (fun j k => Y j k t) y} := by
  let V := fun r => (h.V r).comp input
  convert cwBoard_spectrahedral h.W s Y V using 1
  ext t
  let M : Matrix J J ℝ := fun j k => Y j k t
  change (0 ≤ s t ∧ (∀ y, 0 ≤ glueQ M y) ∧
    ∀ y, glueQ (Q (input t)) y ≤ s t * glueQ M y) ↔
    (0 ≤ s t ∧ ∀ (w : h.W) (z : R → ℝ),
      0 ≤ cwForm M w.val + ∑ r, (2*z r*h.V r (input t) w + s t*(z r)^2))
  apply and_congr_right
  intro hs
  have hY := h.scaled_test (input t) M 0 1 le_rfl
  have hQ := h.scaled_test (input t) M 1 (s t) zero_le_one
  simp only [zero_mul, one_mul] at hY hQ
  rw [← hY, ← hQ]
  constructor
  · rintro ⟨hy,hq⟩ w
    exact (cwSchur_scalar (s t) (cwForm M w.val) hs (fun r => h.V r (input t) w)).2
      ⟨hy w, hq w⟩
  · intro hp
    have hh (w : h.W) :=
      (cwSchur_scalar (s t) (cwForm M w.val) hs (fun r => h.V r (input t) w)).1 (hp w)
    exact ⟨fun w => (hh w).1, fun w => (hh w).2⟩

end
end FibreSum
```
