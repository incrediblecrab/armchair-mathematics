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


private theorem ds_sum_count {ι : Type*} [Fintype ι] [DecidableEq ι] (l : List ι) :
    ∑ i : ι, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    calc
      ∑ i : ι, (x :: l).count i = ∑ i : ι, (l.count i + if i = x then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = x
        · subst i
          simp [List.count_cons, Nat.add_comm]
        · simp [List.count_cons, h, Ne.symm h]
      _ = (x :: l).length := by simp [Finset.sum_add_distrib, ih]

private theorem ds_extract {ι R : Type*} [DecidableEq ι] [CommMonoid R]
    (F : ι → R) (s : ι) (l : List ι) (p : ℕ) (hp : p ≤ l.count s) :
    ∃ t : List ι, t.length + p = l.length ∧
      (l.map F).prod = (t.map F).prod * F s ^ p := by
  induction l generalizing p with
  | nil =>
    have : p = 0 := by simpa using hp
    subst p
    exact ⟨[], by simp, by simp⟩
  | cons x l ih =>
    cases p with
    | zero => exact ⟨x :: l, by simp, by simp⟩
    | succ p =>
      by_cases h : x = s
      · subst x
        have hq : p ≤ l.count s := by
          simp [List.count_cons] at hp
          omega
        obtain ⟨t, ht, he⟩ := ih p hq
        refine ⟨t, by simp only [List.length_cons]; omega, ?_⟩
        simp only [List.map_cons, List.prod_cons, he, pow_succ]
        ac_rfl
      · have hq : p + 1 ≤ l.count s := by
          simpa [List.count_cons, h, Ne.symm h] using hp
        obtain ⟨t, ht, he⟩ := ih (p+1) hq
        refine ⟨x :: t, by simp only [List.length_cons]; omega, ?_⟩
        simp only [List.map_cons, List.prod_cons, he, mul_assoc]

private def dsNormSpan {W R : Type*} [CommSemiring R] [Algebra ℂ R]
    (N : W → R) (d : ℕ) : Submodule ℂ R :=
  Submodule.span ℂ (Set.range (fun f : Fin d → W => ∏ i, N (f i)))

private theorem ds_norm_mul {W R : Type*} [CommSemiring R] [Algebra ℂ R]
    (N : W → R) (w : W) {d : ℕ} {x : R} (hx : x ∈ dsNormSpan N d) :
    N w * x ∈ dsNormSpan N (d+1) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    apply Submodule.subset_span
    exact ⟨Fin.cons w f, by simp [Fin.prod_univ_succ]⟩
  | zero => simp
  | add y z _ _ hy hz =>
    simpa only [mul_add] using (dsNormSpan N (d+1)).add_mem hy hz
  | smul c y _ hy =>
    simpa only [mul_smul_comm] using (dsNormSpan N (d+1)).smul_mem c hy

private theorem ds_list_mul {W R : Type*} [CommSemiring R] [Algebra ℂ R]
    (N : W → R) (l : List W) {d : ℕ} {x : R} (hx : x ∈ dsNormSpan N d) :
    (l.map N).prod * x ∈ dsNormSpan N (l.length + d) := by
  induction l with
  | nil => simpa using hx
  | cons w l ih => simpa [Nat.succ_add, mul_assoc] using ds_norm_mul N w ih



end Problem
