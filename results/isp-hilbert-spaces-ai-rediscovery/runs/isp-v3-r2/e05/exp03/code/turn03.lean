import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


-- from e01/library/l00
open Filter Topology

theorem compact_polynomial_gap {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (e : H) (S : Set H) (hS : IsCompact S) (c : ℝ)
    (h : ∀ n : ℕ, ∃ x ∈ S, ∀ p : Polynomial ℂ, p.natDegree ≤ n →
      c ≤ ‖e - (Polynomial.aeval T p) x‖) :
    ∃ x ∈ S, ∀ p : Polynomial ℂ, c ≤ ‖e - (Polynomial.aeval T p) x‖ := by
  choose v hv hgap using h
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hS.tendsto_subseq hv
  refine ⟨x, hx, fun p => ?_⟩
  have hc : IsClosed {z : H | c ≤ ‖e - (Polynomial.aeval T p) z‖} :=
    isClosed_le continuous_const (continuous_const.sub (Polynomial.aeval T p).continuous).norm
  apply hc.mem_of_tendsto hlim
  filter_upwards [eventually_ge_atTop p.natDegree] with k hk
  exact hgap (φ k) p (hk.trans (hφ.id_le k))

open Filter Topology

theorem powers_mod_invariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (M : Submodule ℂ H) (hM : ∀ x ∈ M, T x ∈ M)
    (a : ℂ) (x : H) (hx : T x - a • x ∈ M) (n : ℕ) :
    (T ^ n) x - a ^ n • x ∈ M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := M.add_mem (hM _ ih) (M.smul_mem (a ^ n) hx)
    rw [map_sub, map_smul, smul_sub, smul_smul, sub_add_sub_cancel] at h
    simpa only [pow_succ' T, mul_apply_eq_comp, pow_succ a] using h

theorem strip_linear_factor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (M : Submodule ℂ H)
    (hc : IsClosed (M : Set H)) (hinv : ∀ x ∈ M, T x ∈ M)
    (n : ℕ → ℕ) (s : ℕ → ℂ)
    (hw : ∀ x y : H, Tendsto (fun k => inner ℂ y (s k • (T ^ n k) x))
      atTop (𝓝 (inner ℂ y x)))
    (a : ℂ) (ha : ¬ Tendsto (fun k => s k * a ^ n k) atTop (𝓝 1))
    (x : H) (hx : T x - a • x ∈ M) : x ∈ M := by
  apply M.topologicalClosure_minimal (t := M) le_rfl hc
  rw [← M.orthogonal_orthogonal_eq_closure]
  apply Submodule.mem_orthogonal.mpr
  intro y hy
  by_contra hne
  apply ha
  have heq (k : ℕ) : inner ℂ y ((T ^ n k) x) = a ^ n k * inner ℂ y x := by
    have h := Submodule.mem_orthogonal'.mp hy _
      (powers_mod_invariant T M hinv a x hx (n k))
    simpa only [inner_sub_right, inner_smul_right, sub_eq_zero] using h
  simpa only [inner_smul_right, heq, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    using (hw x y).mul_const (inner ℂ y x)⁻¹

theorem strip_polynomial_factors {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (M : Submodule ℂ H)
    (hlin : ∀ (a : ℂ) (x : H), T x - a • x ∈ M → x ∈ M) :
    ∀ (p : Polynomial ℂ), p ≠ 0 → ∀ x : H, (Polynomial.aeval T p) x ∈ M → x ∈ M := by
  suffices h : ∀ d : ℕ, ∀ p : Polynomial ℂ, p.natDegree = d → p ≠ 0 →
      ∀ x : H, (Polynomial.aeval T p) x ∈ M → x ∈ M by
    exact fun p => h _ p rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hd hp x hx
    by_cases h0 : p.natDegree = 0
    · have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hn : p.coeff 0 ≠ 0 := by
        intro hz
        exact hp (by simpa [hz] using hC)
      rw [hC, Polynomial.aeval_C, ContinuousLinearMap.algebraMap_apply] at hx
      simpa [smul_smul, hn] using M.smul_mem (p.coeff 0)⁻¹ hx
    · have hdeg : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp]
        exact_mod_cast h0
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hdeg
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
      have hn : q ≠ 0 := by
        rintro rfl
        exact hp (by simpa using hq)
      have hlt : q.natDegree < d := by
        rw [← hd, hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hn,
          Polynomial.natDegree_X_sub_C]
        omega
      apply ih _ hlt q rfl hn x
      apply hlin a
      simpa only [hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        mul_apply_eq_comp, ContinuousLinearMap.sub_apply, ContinuousLinearMap.algebraMap_apply]
        using hx



end Problem
