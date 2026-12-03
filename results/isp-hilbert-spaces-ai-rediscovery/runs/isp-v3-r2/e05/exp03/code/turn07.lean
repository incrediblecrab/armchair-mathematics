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

theorem dyadic_no_scalar_limit (n : ℕ → ℕ) (s d : ℕ → ℂ)
    (hn : ∀ k, n (k + 1) = n k + n k)
    (hs : ∀ k, s k ^ 2 = d k * s (k + 1))
    (hd : Tendsto d atTop (𝓝 0)) (a : ℂ) :
    ¬ Tendsto (fun k => s k * a ^ n k) atTop (𝓝 1) := by
  intro h
  have hnext : Tendsto (fun k => s (k + 1) * a ^ n (k + 1)) atTop (𝓝 1) :=
    h.comp (tendsto_atTop_mono (fun k : ℕ => Nat.le_succ k) tendsto_id)
  have heq : (fun k => (s k * a ^ n k) ^ 2) =
      fun k => d k * (s (k + 1) * a ^ n (k + 1)) := by
    funext k
    rw [mul_pow, hs k, hn k, pow_add, pow_two]
    ring
  have h0 : Tendsto (fun k => (s k * a ^ n k) ^ 2) atTop (𝓝 0) := by
    rw [heq]
    simpa using hd.mul hnext
  have h1 : Tendsto (fun k => (s k * a ^ n k) ^ 2) atTop (𝓝 1) := by
    simpa using h.pow 2
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

theorem powers_mod_invariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (M : Submodule ℂ H) (hinv : ∀ x ∈ M, T x ∈ M)
    (a : ℂ) (x : H) (hx : T x - a • x ∈ M) (n : ℕ) :
    (T ^ n) x - a ^ n • x ∈ M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := M.add_mem (hinv _ ih) (M.smul_mem (a ^ n) hx)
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
  apply (Submodule.mem_orthogonal Mᗮ x).mpr
  intro y hy
  by_contra hne
  apply ha
  have heq (k : ℕ) : inner ℂ y ((T ^ n k) x) = a ^ n k * inner ℂ y x := by
    have h := (Submodule.mem_orthogonal' M y).mp hy _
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
        mul_apply_eq_comp, sub_apply, ContinuousLinearMap.algebraMap_apply] using hx

theorem dyadic_strip_polynomial {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (M : Submodule ℂ H)
    (hc : IsClosed (M : Set H)) (hinv : ∀ x ∈ M, T x ∈ M)
    (n : ℕ → ℕ) (s d : ℕ → ℂ)
    (hn : ∀ k, n (k + 1) = n k + n k)
    (hs : ∀ k, s k ^ 2 = d k * s (k + 1))
    (hd : Tendsto d atTop (𝓝 0))
    (hw : ∀ x y : H, Tendsto (fun k => inner ℂ y (s k • (T ^ n k) x))
      atTop (𝓝 (inner ℂ y x))) :
    ∀ (p : Polynomial ℂ), p ≠ 0 → ∀ x : H, (Polynomial.aeval T p) x ∈ M → x ∈ M :=
  strip_polynomial_factors T M fun a =>
    strip_linear_factor T M hc hinv n s hw a (dyadic_no_scalar_limit n s d hn hs hd a)

local notation "BH" => ↥(lp (fun _ : ℕ => ℂ) 2)

theorem reset_slice_limit (x : BH) (i : ℕ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (u : ℕ → BH)
    (hv : ∀ k, u k 0 = x i)
    (hcut : ∀ k m, m ≠ 0 → m < N k → u k m = 0)
    (hrow : ∀ k m, m ≠ 0 → ‖u k m‖ ≤ ‖x (m + i)‖) :
    Tendsto u atTop (𝓝 (lp.single 2 0 (x i))) := by
  let w (k : ℕ) := u k - lp.single 2 0 (x i)
  have hw0 (k : ℕ) : w k 0 = 0 := by
    change u k 0 - (lp.single 2 0 (x i) : BH) 0 = 0
    simp [lp.single_apply, hv]
  have hw (k m : ℕ) (hm : m ≠ 0) : w k m = u k m := by
    change u k m - (lp.single 2 0 (x i) : BH) m = u k m
    simp [lp.single_apply, hm]
  have hhead (k m : ℕ) (hm : m < N k) : w k m = 0 := by
    by_cases hz : m = 0
    · simpa [hz] using hw0 k
    · rw [hw k m hz, hcut k m hz hm]
  have hdom (k m : ℕ) : ‖w k m‖ ≤ ‖x (m + i)‖ := by
    by_cases hz : m = 0
    · simp [hz, hw0]
    · rw [hw k m hz]
      exact hrow k m hz
  have hsum (y : BH) : HasSum (fun m => ‖y m‖ ^ 2) (‖y‖ ^ 2) := by
    convert lp.hasSum_norm (p := 2) (by norm_num) y using 1 <;> norm_num
  let f (m : ℕ) : ℝ := ‖x (m + i)‖ ^ 2
  have hf : Summable f := (summable_nat_add_iff i).2 (hsum x).summable
  have hbound (k : ℕ) : ‖w k‖ ^ 2 ≤ ∑' m, f (m + N k) := by
    have hz : ∑ m ∈ Finset.range (N k), ‖w k m‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      simp [hhead k m (Finset.mem_range.mp hm)]
    have he := (hsum (w k)).summable.sum_add_tsum_nat_add (N k)
    rw [hz, zero_add] at he
    rw [← (hsum (w k)).tsum_eq, ← he]
    apply Summable.tsum_le_tsum_of_inj id Function.injective_id
    · intro m _
      exact sq_nonneg _
    · intro m
      exact pow_le_pow_left₀ (norm_nonneg _) (hdom k (m + N k)) 2
    · exact (summable_nat_add_iff (N k)).2 (hsum (w k)).summable
    · exact (summable_nat_add_iff (N k)).2 hf
  have hs : Tendsto (fun k => ‖w k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k => sq_nonneg _) hbound ((tendsto_sum_nat_add f).comp hN)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, w] using hs.sqrt

theorem reset_slice_forces_top (x : BH) (i : ℕ) (hi : x i ≠ 0)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (u : ℕ → BH)
    (hv : ∀ k, u k 0 = x i)
    (hcut : ∀ k m, m ≠ 0 → m < N k → u k m = 0)
    (hrow : ∀ k m, m ≠ 0 → ‖u k m‖ ≤ ‖x (m + i)‖)
    (M : Submodule ℂ BH) (hc : IsClosed (M : Set BH))
    (hu : ∀ k, u k ∈ M) (hcyc : (lp.single 2 0 (1 : ℂ) : BH) ∈ M → M = ⊤) :
    M = ⊤ := by
  have h : (lp.single 2 0 (x i) : BH) ∈ M :=
    hc.mem_of_tendsto (reset_slice_limit x i N hN u hv hcut hrow)
      (Filter.Eventually.of_forall hu)
  apply hcyc
  have he : (x i)⁻¹ • (lp.single 2 0 (x i) : BH) = (lp.single 2 0 (1 : ℂ) : BH) := by
    apply Subtype.ext
    funext m
    change (x i)⁻¹ * (lp.single 2 0 (x i) : BH) m = (lp.single 2 0 (1 : ℂ) : BH) m
    by_cases hm : m = 0 <;> simp [lp.single_apply, hm, hi]
  rw [← he]
  exact M.smul_mem _ h

theorem dyadic_factorizing_cuts_force_top (T : BH →L[ℂ] BH)
    (n : ℕ → ℕ) (s d : ℕ → ℂ)
    (hn : ∀ k, n (k + 1) = n k + n k)
    (hs : ∀ k, s k ^ 2 = d k * s (k + 1))
    (hd : Tendsto d atTop (𝓝 0))
    (hw : ∀ x y : BH, Tendsto (fun k => inner ℂ y (s k • (T ^ n k) x))
      atTop (𝓝 (inner ℂ y x)))
    (x : BH) (i : ℕ) (hi : x i ≠ 0) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hcuts : ∀ k, ∃ (u : BH) (p : Polynomial ℂ),
      (∀ m : ℕ, u m = if N k ∣ m then x (m + i) else 0) ∧ (Polynomial.aeval T p) u = x)
    (M : Submodule ℂ BH) (hc : IsClosed (M : Set BH)) (hinv : ∀ z ∈ M, T z ∈ M)
    (hx : x ∈ M) (hcyc : (lp.single 2 0 (1 : ℂ) : BH) ∈ M → M = ⊤) :
    M = ⊤ := by
  choose u p hrow hpoly using hcuts
  refine reset_slice_forces_top x i hi N hN u ?_ ?_ ?_ M hc ?_ hcyc
  · intro k
    simp [hrow]
  · intro k m hm hlt
    have hnd : ¬ N k ∣ m :=
      fun h => (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h)
    simp [hrow, hnd]
  · intro k m _
    by_cases h : N k ∣ m <;> simp [hrow, h]
  · intro k
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hi rfl
    have hp : p k ≠ 0 := by
      intro hz
      apply hx0
      simpa [hz] using (hpoly k).symm
    apply dyadic_strip_polynomial T M hc hinv n s d hn hs hd hw (p k) hp (u k)
    simpa only [hpoly k] using hx



end Problem
