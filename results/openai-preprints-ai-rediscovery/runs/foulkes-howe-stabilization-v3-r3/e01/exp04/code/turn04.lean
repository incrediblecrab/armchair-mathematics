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

private theorem normSpan_pow {W R : Type*} [CommRing R] [Algebra ℂ R]
    (N : W → R) (z : W) (n : ℕ) : N z ^ n ∈ normSpan N n := by
  have h : (∏ i : Fin n, N ((fun _ : Fin n => z) i)) ∈ normSpan N n :=
    Submodule.subset_span (Set.mem_range_self (fun _ : Fin n => z))
  simpa using h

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
      have hs : q.1 + q.2 = m := by simpa using hqsum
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
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hne
  let g := φ.comp S.mkQ
  let p : Polynomial ℂ := ∑ k ∈ s, Polynomial.monomial k (g (f k))
  have hp : p = 0 := by
    apply Polynomial.funext
    intro t
    have hz : S.mkQ (∑ k ∈ s, t^k • f k) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).2 (h t)
    have hh := congrArg φ hz
    simpa [p, g, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm] using hh
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff n) hp
  have hzero : g (f n) = 0 := by
    simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn] using hc
  exact one_ne_zero (hφ.symm.trans hzero)

private theorem normSpan_coeff {I W R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    [Algebra ℂ R] (N : W → R) (Y Z : I → R)
    (h : ∀ t : ℂ, (∏ i, (t • Y i + Z i)) ∈ normSpan N 1) (k : ℕ) :
    (∑ s ∈ (Finset.univ : Finset I).powersetCard k,
      (∏ i ∈ s, Y i) * ∏ i ∈ Finset.univ \ s, Z i) ∈ normSpan N 1 := by
  classical
  let U := (Finset.univ : Finset I)
  let F (s : Finset I) := (∏ i ∈ s, Y i) * ∏ i ∈ U \ s, Z i
  change (∑ s ∈ U.powersetCard k, F s) ∈ _
  by_cases hk : k ≤ U.card
  · apply extractScalarCoeff _ (Finset.range (U.card + 1))
        (fun n => ∑ s ∈ U.powersetCard n, F s) _ (by simpa using hk)
    intro t
    convert h t using 1
    rw [Finset.prod_add]
    let G (s : Finset I) := t ^ s.card • F s
    calc
      _ = ∑ n ∈ Finset.range (U.card + 1), ∑ s ∈ U.powerset with s.card = n, G s := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.smul_sum]
        have he : U.powersetCard n = U.powerset.filter (fun s => s.card = n) := by
          ext s
          simp
        rw [he]
        apply Finset.sum_congr rfl
        intro s hs
        simp only [G, (Finset.mem_filter.mp hs).2]
      _ = ∑ s ∈ U.powerset, G s := Finset.sum_fiberwise_of_maps_to
          (fun s hs => Finset.mem_range.mpr (Nat.lt_succ_of_le
            (Finset.card_le_card (Finset.mem_powerset.mp hs)))) G
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s hs
        simp [G, F, Algebra.smul_def, Finset.prod_mul_distrib, mul_assoc]
  · have he : U.powersetCard k = ∅ := by
      exact Finset.powersetCard_eq_empty.mpr (by omega)
    simp [he]

private theorem normSpan_esymm {I W R : Type*} [Fintype I] [CommRing R] [IsDomain R]
    [Algebra ℂ R] (N : W → R) (z : W) (Y Z A : I → R)
    (hnz : N z ≠ 0) (hz : ∏ i, Z i = N z)
    (hA : ∀ i, A i * Z i = Y i * N z)
    (h : ∀ t : ℂ, (∏ i, (t • Y i + Z i)) ∈ normSpan N 1) (k : ℕ) :
    MvPolynomial.aeval A (MvPolynomial.esymm I ℂ k) ∈ normSpan N k := by
  classical
  cases k with
  | zero => simpa [MvPolynomial.esymm] using normSpan_one N
  | succ k =>
    have hh := normSpan_mul N (normSpan_pow N z k) (normSpan_coeff N Y Z h (k+1))
    convert hh using 1
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hc := (Finset.mem_powersetCard.mp hs).2
    have hd := Finset.prod_sdiff (f := Z) (Finset.subset_univ s)
    rw [hz] at hd
    apply mul_right_cancel₀ hnz
    calc
      (∏ i ∈ s, A i) * N z =
          ((∏ i ∈ s, A i) * ∏ i ∈ s, Z i) * ∏ i ∈ Finset.univ \ s, Z i := by
            rw [← hd]; ring
      _ = ((∏ i ∈ s, Y i) * (N z) ^ (k+1)) * ∏ i ∈ Finset.univ \ s, Z i := by
            rw [← Finset.prod_mul_distrib]
            simp [hA, Finset.prod_mul_distrib, hc]
      _ = _ := by rw [pow_succ]; ring

private theorem unscaleNat {R : Type*} [CommRing R] [Algebra ℂ R] (S : Submodule ℂ R)
    (k : ℕ) (hk : k ≠ 0) {x : R} (h : (k : R) * x ∈ S) : x ∈ S := by
  have h' : (k : ℂ) • x ∈ S := by simpa [Algebra.smul_def] using h
  have hc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  simpa [smul_smul, hc] using S.smul_mem (k : ℂ)⁻¹ h'

private theorem polarizeStep {I R : Type*} [Fintype I] [CommRing R] [Algebra ℂ R]
    (S : Submodule ℂ R) (Y Z B : I → R) (n : ℕ)
    (h : ∀ t : ℂ, (∑ i, (t • Y i + Z i)^(n+1) * B i) ∈ S) :
    (∑ i, Z i ^ n * (Y i * B i)) ∈ S := by
  classical
  let f (k : ℕ) := ∑ i, Y i^k * Z i^(n+1-k) * ((n+1).choose k : R) * B i
  have he (t : ℂ) : (∑ k ∈ Finset.range (n+2), t^k • f k) =
        ∑ i, (t • Y i + Z i)^(n+1) * B i := by
    simp only [f, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    simp [Algebra.smul_def, mul_pow, mul_assoc]
  have hc := extractScalarCoeff S (Finset.range (n+2)) f
    (fun t => (he t) ▸ h t) (n := 1) (by simp)
  apply unscaleNat S (n+1) (by omega)
  rw [Finset.mul_sum]
  convert hc using 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_comm, mul_left_comm, f]

private theorem mixedPsum {I R W : Type*} [Fintype I] [CommRing R] [Algebra ℂ R]
    [AddCommGroup W] [Module ℂ W] (N : W → R) (A : I → W →ₗ[ℂ] R)
    (hp : ∀ (m : ℕ) (w : W), (∑ i, (A i w)^m) ∈ normSpan N m)
    (k n : ℕ) (y : Fin k → W) (z : W) :
    (∑ i, (A i z)^n * ∏ j, A i (y j)) ∈ normSpan N (n+k) := by
  classical
  induction k generalizing n z with
  | zero => simpa using hp n z
  | succ k ih =>
    simp only [Fin.prod_univ_succ]
    apply polarizeStep
    intro t
    simpa [map_add, map_smul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (n+1) (fun j => y j.succ) (t • y 0 + z)

#check Finset.powersetCard_eq_empty
#check Finset.powersetCard_self
#check Finset.powersetCard_card
#check Equiv.prod_comp
#check finProdFinEquiv
#check Finset.sum_attach
#check Finset.sum_filter
#check Finset.sum_powerset
#check Finset.sum_subset
#check Finite.surjective_iff_bijective
#check Fintype.bijective_iff_surjective_and_card
#check Fintype.prod_prod_type



end Problem
