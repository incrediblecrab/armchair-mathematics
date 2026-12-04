```lean
open scoped Polynomial
open MvPolynomial

theorem mate_linear_descent {K L ι σ : Type*} [Field K] [Field L] [Algebra K L]
    (s : Finset ι) (P : ι → MvPolynomial σ K) (f : MvPolynomial σ K)
    (c : ι → L)
    (h : ∑ i ∈ s, C (c i) * MvPolynomial.map (algebraMap K L) (P i) =
      MvPolynomial.map (algebraMap K L) f) :
    ∃ b : ι → K, ∑ i ∈ s, C (b i) * P i = f := by
  classical
  let j := algebraMap K L
  let l := Algebra.linearMap K L
  have hl : Function.Injective l := j.injective
  obtain ⟨π, hπ⟩ : ∃ π : L →ₗ[K] K, ∀ x : K, π (j x) = x := by
    have H : ∃ g : L →ₗ[K] K, g.comp l = LinearMap.id := by
      first
      | exact l.exists_leftInverse_of_injective hl
      | exact LinearMap.exists_leftInverse_of_injective l hl
      | obtain ⟨g, hg⟩ := l.exists_leftInverse_of_injective hl
        exact ⟨g, LinearMap.ext (fun x => hg x)⟩
      | exact?
    obtain ⟨g, hg⟩ := H
    exact ⟨g, fun x => DFunLike.congr_fun hg x⟩
  have pull (a : L) (b : K) : π (a * j b) = π a * b := calc
    π (a * j b) = π (b • a) := by rw [Algebra.smul_def, mul_comm]
    _ = b • π a := π.map_smul b a
    _ = π a * b := mul_comm _ _
  refine ⟨fun i => π (c i), ?_⟩
  apply MvPolynomial.ext
  intro m
  have he := congrArg (fun q : MvPolynomial σ L => q.coeff m) h
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at he ⊢
  change (∑ i ∈ s, c i * j ((P i).coeff m)) = j (f.coeff m) at he
  simpa only [map_sum, pull, hπ] using congrArg π he

theorem mate_linear_witness_descends {K L ι σ τ : Type*} [Field K] [Field L] [Algebra K L]
    (T : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (U : MvPolynomial σ L →ₗ[L] MvPolynomial τ L)
    (hnat : ∀ p : MvPolynomial σ K,
      U (MvPolynomial.map (algebraMap K L) p) = MvPolynomial.map (algebraMap K L) (T p))
    (f : MvPolynomial τ K) (v : MvPolynomial σ L)
    (hv : U v = MvPolynomial.map (algebraMap K L) f) :
    ∃ p : MvPolynomial σ K, T p = f := by
  classical
  let j := algebraMap K L
  let M (m : σ →₀ ℕ) : MvPolynomial σ K := monomial m 1
  have expand (m : σ →₀ ℕ) : monomial m (v.coeff m) =
      (v.coeff m) • MvPolynomial.map j (M m) := by
    simp only [M, MvPolynomial.map_monomial, map_one, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]
    change monomial m (v.coeff m) = monomial 0 (v.coeff m) * monomial m (1 : L)
    rw [MvPolynomial.monomial_mul_monomial, zero_add, mul_one]
  have e := congrArg U v.as_sum
  change U v = U (∑ m ∈ v.support, monomial m (v.coeff m)) at e
  rw [map_sum] at e
  simp_rw [expand, map_smul, hnat] at e
  have he : ∑ m ∈ v.support, C (v.coeff m) * MvPolynomial.map j (T (M m)) =
      MvPolynomial.map j f := e.symm.trans hv
  obtain ⟨b, hb⟩ := mate_linear_descent v.support (fun m => T (M m)) f v.coeff he
  refine ⟨∑ m ∈ v.support, b m • M m, ?_⟩
  rw [map_sum]
  simpa only [map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq] using
    (show (∑ m ∈ v.support, b m • T (M m)) = f from hb)

theorem mate_affine_of_scalar_derivative {K : Type*} [Field K] [CharZero K]
    (p : (K[X])[X]) (c : K)
    (h : p.derivative = Polynomial.C (Polynomial.C c)) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (Polynomial.C c) * Polynomial.X := by
  let q := p - Polynomial.C (Polynomial.C c) * Polynomial.X
  have hd : q.derivative = 0 := by
    simp [q, Polynomial.derivative_sub, Polynomial.derivative_mul, h]
  have hc : q = Polynomial.C (q.coeff 0) := by
    apply Polynomial.ext
    intro n
    cases n with
    | zero => simp
    | succ n =>
      have he := congrArg (fun g : (K[X])[X] => g.coeff n) hd
      have hn : (n : K[X]) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simpa [Polynomial.coeff_derivative, hn, mul_eq_zero] using he
  have h0 : q.coeff 0 = p.coeff 0 := by simp [q]
  rw [h0] at hc
  exact sub_eq_iff_eq_add.mp hc
```
