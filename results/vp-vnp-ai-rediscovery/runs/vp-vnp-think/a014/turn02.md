```lean
open scoped Pointwise

namespace ProductGrowth

private theorem overlap_bound {K A : Type} [Field K] [AddCommGroup A] [Module K A]
    (P Q D : Submodule K A) [FiniteDimensional K P] [FiniteDimensional K Q]
    (μ : A →ₗ[K] A) (hDQ : D ≤ Q) (hDP : ∀ x ∈ D, μ x ∈ P) :
    FiniteDimensional K ↥(P ⊔ Q.map μ) ∧
      Module.finrank K ↥(P ⊔ Q.map μ) + Module.finrank K D ≤
        Module.finrank K P + Module.finrank K Q := by
  let g : P × Q →ₗ[K] A :=
    P.subtype.comp (LinearMap.fst K P Q) +
      μ.comp (Q.subtype.comp (LinearMap.snd K P Q))
  have hr : LinearMap.range g = P ⊔ Q.map μ := by
    ext x
    constructor
    · rintro ⟨⟨u, v⟩, rfl⟩
      exact Submodule.mem_sup.mpr ⟨_, u.property, _, ⟨_, v.property, rfl⟩, rfl⟩
    · intro hx
      obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  let f : D →ₗ[K] P :=
    (μ.comp D.subtype).codRestrict P (fun x => hDP x x.property)
  let j : D →ₗ[K] P × Q := (-f).prod (Submodule.inclusion hDQ)
  let i : D →ₗ[K] LinearMap.ker g := j.codRestrict _ (fun x => by
    change -μ (x : A) + μ (x : A) = 0
    simp)
  have hi : Function.Injective i := by
    intro x y h
    exact Subtype.ext (congrArg (fun t : LinearMap.ker g => (t.val.2 : A)) h)
  refine ⟨by rw [← hr]; infer_instance, ?_⟩
  have hd := LinearMap.finrank_le_finrank_of_injective i hi
  have he := g.finrank_range_add_finrank_ker
  have hprod : Module.finrank K (P × Q) = Module.finrank K P + Module.finrank K Q := by
    first | exact Module.finrank_prod K P Q | exact? 
  rw [hr, hprod] at he
  omega

private def hull {K A : Type} [Field K] [AddCommGroup A] [Module K A]
    (H : ℕ → Submodule K A) (μ : A →ₗ[K] A) : ℕ → Submodule K A
  | 0 => H 0
  | n + 1 => H (n + 1) ⊔ (hull H μ n).map μ

private theorem le_hull {K A : Type} [Field K] [AddCommGroup A] [Module K A]
    (H : ℕ → Submodule K A) (μ : A →ₗ[K] A) (n : ℕ) : H n ≤ hull H μ n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_sup_left

private theorem hull_succ_dim {K A : Type} [Field K] [AddCommGroup A] [Module K A]
    (H : ℕ → Submodule K A) (μ : A →ₗ[K] A)
    (hfin : ∀ n, FiniteDimensional K (H n)) (hmono : ∀ n, H n ≤ H (n + 1))
    (hμ : ∀ n, ∀ x ∈ H n, μ x ∈ H (n + 2)) (n : ℕ) :
    FiniteDimensional K (hull H μ (n + 1)) ∧
      Module.finrank K (hull H μ (n + 1)) ≤
        Module.finrank K (H (n + 1)) + Module.finrank K (H n) := by
  induction n with
  | zero =>
    letI := hfin 0
    letI := hfin 1
    obtain ⟨hf, hd⟩ := overlap_bound (H 1) (H 0) ⊥ μ bot_le (by
      intro x hx
      have hx' : x = 0 := by simpa using hx
      simp [hx'])
    exact ⟨hf, by simpa only [Submodule.finrank_bot, add_zero] using hd⟩
  | succ n ih =>
    obtain ⟨hf, hd⟩ := ih
    letI := hf
    letI := hfin (n + 2)
    obtain ⟨hf', hd'⟩ := overlap_bound (H (n + 2)) (hull H μ (n + 1)) (H n) μ
      ((hmono n).trans (le_hull H μ _)) (hμ n)
    change Module.finrank K (hull H μ (n + 2)) + Module.finrank K (H n) ≤
      Module.finrank K (H (n + 2)) + Module.finrank K (hull H μ (n + 1)) at hd'
    exact ⟨hf', by omega⟩

/-- Adjoining a single product at most doubles the dimension of every power
of the available linear space. This counts arbitrary linear combinations,
with no restriction on cancellation or on the characteristic. -/
theorem one_product_hilbert_bound {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (W : Submodule K A) (hone : (1 : A) ∈ W) (a b : A) (ha : a ∈ W) (hb : b ∈ W)
    (hfin : ∀ n : ℕ, FiniteDimensional K ↥(W ^ n)) (n : ℕ) :
    FiniteDimensional K ↥((W ⊔ Submodule.span K ({a * b} : Set A)) ^ n) ∧
      Module.finrank K ↥((W ⊔ Submodule.span K ({a * b} : Set A)) ^ n) ≤
        2 * Module.finrank K ↥(W ^ n) := by
  let H (k : ℕ) : Submodule K A := W ^ k
  let U := W ⊔ Submodule.span K ({a * b} : Set A)
  let μ : A →ₗ[K] A :=
    { toFun := fun x => (a * b) * x
      map_add' := mul_add _
      map_smul' := fun c x => by simp [Algebra.smul_def, mul_left_comm] }
  have hμ (x : A) : μ x = (a * b) * x := rfl
  let E := hull H μ
  have hWE (k : ℕ) : W ^ k ≤ E k := le_hull H μ k
  have shift (k : ℕ) {x : A} (hx : x ∈ E k) : μ x ∈ E (k + 1) :=
    (show (E k).map μ ≤ E (k + 1) from le_sup_right) ⟨_, hx, rfl⟩
  have hm (k : ℕ) : H k ≤ H (k + 1) := by
    intro x hx
    change x ∈ W ^ (k + 1)
    rw [pow_succ]
    simpa only [mul_one] using Submodule.mul_mem_mul hx hone
  have hmμ (k : ℕ) (x : A) (hx : x ∈ H k) : μ x ∈ H (k + 2) := by
    change (a * b) * x ∈ W ^ (k + 2)
    rw [pow_succ, pow_succ]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      Submodule.mul_mem_mul (Submodule.mul_mem_mul hx ha) hb
  have rightW : ∀ k : ℕ, ∀ {x y : A}, x ∈ E k → y ∈ W → x * y ∈ E (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro x y hx hy
      apply hWE 1
      rw [show (1 : ℕ) = 0 + 1 by rfl, pow_succ]
      exact Submodule.mul_mem_mul (show x ∈ W ^ 0 from hx) hy
    | succ k ih =>
      intro x y hx hy
      change x ∈ H (k + 1) ⊔ (E k).map μ at hx
      obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      rw [add_mul]
      apply (E _).add_mem
      · apply hWE
        rw [pow_succ]
        exact Submodule.mul_mem_mul hu hy
      · simpa only [hμ, mul_assoc] using shift (k + 1) (ih hv hy)
  have cover : ∀ k : ℕ, U ^ k ≤ E k := by
    intro k
    induction k with
    | zero => simp [E, hull, H]
    | succ k ih =>
      rw [pow_succ]
      apply Submodule.mul_le.mpr
      intro x hx y hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [mul_add]
      apply (E _).add_mem (rightW k (ih hx) hu)
      simpa only [hμ, Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm] using
        (E (k + 1)).smul_mem c (shift k (ih hx))
  have dims (k : ℕ) : FiniteDimensional K (E k) ∧
      Module.finrank K (E k) ≤ 2 * Module.finrank K (H k) := by
    cases k with
    | zero => exact ⟨hfin 0, by change Module.finrank K (H 0) ≤ _; omega⟩
    | succ k =>
      obtain ⟨hf, hd⟩ := hull_succ_dim H μ hfin hm hmμ k
      letI := hfin (k + 1)
      have hi : Function.Injective (Submodule.inclusion (hm k)) := by
        intro x y h
        exact Subtype.ext (congrArg Subtype.val h)
      have hle := LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion (hm k)) hi
      exact ⟨hf, by change Module.finrank K (hull H μ (k + 1)) ≤ _; omega⟩
  obtain ⟨hf, hd⟩ := dims n
  letI := hf
  let i := Submodule.inclusion (cover n)
  have hi : Function.Injective i := by
    intro x y h
    exact Subtype.ext (congrArg Subtype.val h)
  exact ⟨FiniteDimensional.of_injective i hi,
    (LinearMap.finrank_le_finrank_of_injective i hi).trans hd⟩

end ProductGrowth
```
