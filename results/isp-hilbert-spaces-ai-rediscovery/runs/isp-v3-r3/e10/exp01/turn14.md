```lean
theorem krylov_compression_invariant_divisor
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (S : V →ₗ[ℂ] V) (F : Polynomial ℂ →ₗ[ℂ] V)
    (honto : Function.Surjective F)
    (hX : ∀ p, F (Polynomial.X * p) = S (F p))
    (pN : Polynomial ℂ) (hpN : F pN = 0) (M : Submodule ℂ V) :
    (∀ x ∈ M, S x ∈ M) ↔
      ∃ g : Polynomial ℂ, g ∣ pN ∧
        ∀ x : V, x ∈ M ↔ ∃ q : Polynomial ℂ, F (g * q) = x := by
  constructor
  · intro hinv
    have hmul (p : Polynomial ℂ) (hp : F p ∈ M) (q : Polynomial ℂ) :
        F (q * p) ∈ M := by
      have hpow (j : ℕ) : F (Polynomial.X ^ j * p) ∈ M := by
        induction j with
        | zero => simpa using hp
        | succ j ih =>
          rw [pow_succ', mul_assoc, hX]
          exact hinv _ ih
      induction q using Polynomial.induction_on' with
      | add r s hr hs =>
        rw [add_mul, map_add]
        exact M.add_mem hr hs
      | monomial j a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
        have he (r : Polynomial ℂ) : Polynomial.C a * r = a • r :=
          (Algebra.smul_def a r).symm
        rw [he, map_smul]
        exact M.smul_mem a (hpow j)
    let I : Ideal (Polynomial ℂ) :=
      { carrier := {p | F p ∈ M}
        zero_mem' := by change F 0 ∈ M; rw [map_zero]; exact M.zero_mem
        add_mem' := by
          intro p q hp hq
          change F (p + q) ∈ M
          rw [map_add]
          exact M.add_mem hp hq
        smul_mem' := by
          intro q p hp
          exact hmul p hp q }
    have hpr : I.IsPrincipal := inferInstance
    obtain ⟨g, hg⟩ := hpr.principal
    have test (p : Polynomial ℂ) : F p ∈ M ↔ g ∣ p := by
      change p ∈ I ↔ _
      first
      | rw [hg, Ideal.mem_span_singleton]
      | rw [← hg, Ideal.mem_span_singleton]
    refine ⟨g, (test pN).mp (hpN ▸ M.zero_mem), fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨p, rfl⟩ := honto x
      obtain ⟨q, hq⟩ := (test p).mp hx
      exact ⟨q, by rw [← hq]⟩
    · rintro ⟨q, rfl⟩
      exact (test _).mpr ⟨q, rfl⟩
  · rintro ⟨g, _, hM⟩ x hx
    obtain ⟨q, rfl⟩ := (hM x).mp hx
    apply (hM _).mpr
    refine ⟨Polynomial.X * q, ?_⟩
    rw [← hX, mul_left_comm]
```
