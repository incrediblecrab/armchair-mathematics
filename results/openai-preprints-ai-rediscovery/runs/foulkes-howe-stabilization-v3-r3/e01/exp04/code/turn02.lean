import Mathlib

universe u

namespace Problem

noncomputable def symMonomialRaw (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymmetricAlgebra ℂ V :=
  ∏ i : Fin n, SymmetricAlgebra.ι ℂ V (v i)

noncomputable def symPowSubmodule (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (SymmetricAlgebra ℂ V) :=
  Submodule.span ℂ (Set.range (symMonomialRaw n V))

abbrev SymPow (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :=
  ↥(symPowSubmodule n V)

noncomputable def symMonomial (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymPow n V :=
  ⟨symMonomialRaw n V v, Submodule.subset_span (Set.mem_range_self v)⟩

noncomputable def canonicalFormula (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin b → Fin a → V) : SymPow a (SymPow b V) := by
  classical
  exact
    ((a.factorial : ℂ) ^ b)⁻¹ •
      ∑ σ : Fin b → Equiv.Perm (Fin a),
        symMonomial a (SymPow b V)
          (fun i => symMonomial b V (fun j => v j ((σ j) i)))

def IsCanonicalMap (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) : Prop :=
  ∀ v : Fin b → Fin a → V,
    μ (symMonomial b (SymPow a V) (fun j => symMonomial a V (v j))) =
      canonicalFormula a b V v

def P : Prop :=
  ∃ k : ℕ, ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a b : ℕ),
    2 ≤ a → a ^ k + k ≤ b →
      ∃ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
        IsCanonicalMap a b V μ ∧ Function.Surjective μ ∧
          ∀ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
            IsCanonicalMap a b V ν → ν = μ


open scoped BigOperators

private def normSpan {W R : Type*} [CommRing R] [Algebra ℂ R]
    (N : W → R) (n : ℕ) : Submodule ℂ R :=
  Submodule.span ℂ (Set.range (fun w : Fin n → W => ∏ i, N (w i)))

private theorem normSpan_one {W R : Type*} [CommRing R] [Algebra ℂ R]
    (N : W → R) : 1 ∈ normSpan N 0 := by
  have h : (∏ i : Fin 0, N (Fin.elim0 i)) ∈ normSpan N 0 :=
    Submodule.subset_span (Set.mem_range_self (Fin.elim0 : Fin 0 → W))
  simpa using h

private theorem normSpan_gen {W R : Type*} [CommRing R] [Algebra ℂ R]
    (N : W → R) (w : W) : N w ∈ normSpan N 1 := by
  have h : (∏ i : Fin 1, N ((fun _ : Fin 1 => w) i)) ∈ normSpan N 1 :=
    Submodule.subset_span (Set.mem_range_self (fun _ : Fin 1 => w))
  simpa using h

private theorem normSpan_mul {W R : Type*} [CommRing R] [Algebra ℂ R]
    (N : W → R) {p q : ℕ} {x y : R}
    (hx : x ∈ normSpan N p) (hy : y ∈ normSpan N q) :
    x * y ∈ normSpan N (p + q) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      have h : (∏ i : Fin (p + q), N (Fin.append f g i)) ∈ normSpan N (p + q) :=
        Submodule.subset_span (Set.mem_range_self (Fin.append f g))
      simpa [Fin.prod_univ_add] using h
    | zero => simp
    | add x y _ _ hx hy => simpa [mul_add] using Submodule.add_mem _ hx hy
    | smul c x _ hx => simpa [mul_smul_comm] using Submodule.smul_mem _ c hx
  | zero => simp
  | add x y _ _ hx hy => simpa [add_mul] using Submodule.add_mem _ hx hy
  | smul c x _ hx => simpa [smul_mul_assoc] using Submodule.smul_mem _ c hx

private theorem signMul_mem {R : Type*} [CommRing R] [Algebra ℂ R]
    (S : Submodule ℂ R) {x : R} (hx : x ∈ S) (n : ℕ) : (-1 : R)^n * x ∈ S := by
  simpa [Algebra.smul_def] using S.smul_mem ((-1 : ℂ)^n) hx

private theorem normSpan_psum {W R I : Type*} [CommRing R] [Algebra ℂ R] [Fintype I]
    (N : W → R) (A : I → R)
    (he : ∀ n : ℕ, MvPolynomial.aeval A (MvPolynomial.esymm I ℂ n) ∈ normSpan N n)
    (m : ℕ) : MvPolynomial.aeval A (MvPolynomial.psum I ℂ m) ∈ normSpan N m := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa [MvPolynomial.psum, Algebra.smul_def] using
        (normSpan N 0).smul_mem (Fintype.card I : ℂ) (normSpan_one N)
    rw [MvPolynomial.psum_eq_mul_esymm_sub_sum I ℂ m hm]
    simp only [map_sub, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast]
    apply Submodule.sub_mem
    · rw [mul_assoc]
      apply signMul_mem
      simpa [Algebra.smul_def] using (normSpan N m).smul_mem (m : ℂ) (he m)
    · apply Submodule.sum_mem
      intro q hq
      obtain ⟨hqsum, hqpos, hqlt⟩ := Finset.mem_filter.mp hq
      have hs : q.1 + q.2 = m := Finset.mem_antidiagonal.mp hqsum
      have hlt : q.2 < m := by omega
      rw [mul_assoc]
      apply signMul_mem
      simpa only [hs] using normSpan_mul N (he q.1) (ih q.2 hlt)

private theorem extractScalarCoeff {R : Type*} [AddCommGroup R] [Module ℂ R]
    (S : Submodule ℂ R) (s : Finset ℕ) (f : ℕ → R)
    (h : ∀ t : ℂ, ∑ k ∈ s, t^k • f k ∈ S) {n : ℕ} (hn : n ∈ s) :
    f n ∈ S := by
  classical
  by_contra hnot
  have hne : S.mkQ (f n) ≠ 0 := by simpa using hnot
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ (R ⧸ S), φ (S.mkQ (f n)) = 1 := by
    exact?
  let g := φ.comp S.mkQ
  let p : Polynomial ℂ := ∑ k ∈ s, Polynomial.monomial k (g (f k))
  have hp : p = 0 := by
    apply Polynomial.funext
    intro t
    have hz : S.mkQ (∑ k ∈ s, t^k • f k) = 0 := by simpa using h t
    have hh := congrArg φ hz
    simpa [p, g, Polynomial.eval_finset_sum, Polynomial.eval_monomial, mul_comm] using hh
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff n) hp
  have hzero : g (f n) = 0 := by
    simpa [p, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, hn] using hc
  change φ (S.mkQ (f n)) = 0 at hzero
  simp [hφ] at hzero

#check MvPolynomial.esymm
#check MvPolynomial.mul_esymm_eq_sum
#check MvPolynomial.mul_esymm_eq_psum_add_sum
#check MvPolynomial.aeval_X
#check Finset.sum_fiberwise_of_maps_to
#check Finset.sum_fiberwise_eq_sum_filter
#check Finset.prod_sdiff
#check Finset.prod_sdiff_eq_div
#check Finset.prod_erase_mul
#check Finset.prod_attach
#check Finset.prod_pow
#check Polynomial.funext
#check exists_dual_vector
#check MultilinearMap.ext_of_diag
#check Submodule.Quotient.mk_eq_zero



end Problem
