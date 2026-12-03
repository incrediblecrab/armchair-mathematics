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
open scoped BigOperators

theorem finite_space_projection_lower_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q : ℕ → H →L[ℂ] H)
    (hlim : ∀ x : H, Tendsto (fun n => Q n x) atTop (𝓝 x))
    (hmono : ∀ x : H, Monotone fun n => ‖Q n x‖)
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] {r : ℝ} (hr : r < 1) :
    ∃ n : ℕ, ∀ x ∈ V, r * ‖x‖ ≤ ‖Q n x‖ := by
  classical
  let U (n : ℕ) : Set V := {v | r < ‖Q n (v : H)‖}
  have hopen (n : ℕ) : IsOpen (U n) :=
    isOpen_lt continuous_const (((Q n).continuous.comp continuous_subtype_val).norm)
  have cover : Metric.sphere (0 : V) 1 ⊆ ⋃ n, U n := by
    intro v hv
    have hv1 : ‖(v : H)‖ = 1 := by
      calc
        ‖(v : H)‖ = ‖v‖ := by first | rfl | simp
        _ = 1 := by
          change dist v 0 = 1 at hv
          simpa only [dist_zero_right] using hv
    have hrv : r < ‖(v : H)‖ := by rwa [hv1]
    have he : ∀ᶠ n in atTop, r < ‖Q n (v : H)‖ :=
      ((hlim (v : H)).norm).eventually (lt_mem_nhds hrv)
    obtain ⟨n, hn⟩ := he.exists
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : V) 1).elim_finite_subcover U hopen cover
  refine ⟨s.sup id, fun x hx => ?_⟩
  by_cases hz : x = 0
  · simp [hz]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hz
  let t : ℂ := ↑(‖x‖⁻¹)
  have ht : ‖t‖ = ‖x‖⁻¹ := by simp [t, Complex.norm_real]
  let v : V := t • (⟨x, hx⟩ : V)
  have hv : v ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    simp [v, norm_smul, ht, hpos.ne']
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hv)
  obtain ⟨his, hvi⟩ := Set.mem_iUnion.mp hi
  have hlt : r < ‖Q i (v : H)‖ := hvi
  have hle := hlt.le.trans (hmono (v : H) (Finset.le_sup (f := id) his))
  change r ≤ ‖Q (s.sup id) (t • x)‖ at hle
  rw [map_smul, norm_smul, ht, ← div_eq_inv_mul] at hle
  exact (le_div_iff₀ hpos).mp hle

theorem finite_columns_projected_gap
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q : ℕ → H →L[ℂ] H)
    (hlim : ∀ x : H, Tendsto (fun n => Q n x) atTop (𝓝 x))
    (hmono : ∀ x : H, Monotone fun n => ‖Q n x‖)
    {n : ℕ} (a : H) (v : Fin n → H) {d r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1)
    (hgap : ∀ z : Fin n → ℂ, d ≤ ‖a - ∑ i, z i • v i‖) :
    ∃ m : ℕ, ∀ z : Fin n → ℂ, r * d ≤ ‖Q m a - ∑ i, z i • Q m (v i)‖ := by
  classical
  let V := Submodule.span ℂ (insert a (Set.range v))
  have : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range v).insert a)
  have ha : a ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  have hv (i : Fin n) : v i ∈ V :=
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  obtain ⟨m, hm⟩ := finite_space_projection_lower_bound Q hlim hmono V hr
  refine ⟨m, fun z => ?_⟩
  calc
    r * d ≤ r * ‖a - ∑ i, z i • v i‖ := mul_le_mul_of_nonneg_left (hgap z) hr₀
    _ ≤ ‖Q m (a - ∑ i, z i • v i)‖ :=
      hm _ (V.sub_mem ha (V.sum_mem fun i _ => V.smul_mem _ (hv i)))
    _ = _ := by simp

theorem projected_schedule_of_invariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (Q : ℕ → H →L[ℂ] H)
    (hlim : ∀ x : H, Tendsto (fun n => Q n x) atTop (𝓝 x))
    (hmono : ∀ x : H, Monotone fun n => ‖Q n x‖)
    (M : Submodule ℂ H) (hclosed : IsClosed (M : Set H))
    (hinv : ∀ x ∈ M, T x ∈ M) (a e : H) (ha : a ∉ Mᗮ) (he : e ∉ M) :
    ∃ (y : H) (c δ : ℝ) (m : ℕ → ℕ),
      ‖y‖ ≤ 1 ∧ 0 < δ ∧ δ ≤ ‖inner ℂ y e‖ ∧ 0 < c ∧
      ∀ (j : ℕ) (z : Fin (j + 1) → ℂ),
        c ≤ ‖Q (m j) a - ∑ k, z k • Q (m j)
          (((ContinuousLinearMap.adjoint T) ^ (k : ℕ)) y)‖ := by
  classical
  have he' : e ∉ (Mᗮ)ᗮ := by
    rw [M.orthogonal_orthogonal_eq_closure]
    change e ∉ closure (M : Set H)
    rwa [hclosed.closure_eq]
  rw [M.mem_orthogonal a] at ha
  rw [(Mᗮ).mem_orthogonal e] at he'
  push_neg at ha he'
  obtain ⟨x, hx, hxa⟩ := ha
  obtain ⟨v, hv, hve⟩ := he'
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr (by rintro rfl; simpa using hve)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; simpa using hxa)
  let t : ℂ := ↑(‖v‖⁻¹)
  have ht : ‖t‖ = ‖v‖⁻¹ := by simp [t, Complex.norm_real]
  have ht0 : t ≠ 0 := norm_pos_iff.mp (ht ▸ inv_pos.mpr hvpos)
  let y := t • v
  have hy : y ∈ Mᗮ := (Mᗮ).smul_mem t hv
  have hunit : ‖y‖ ≤ 1 := by simp [y, norm_smul, ht, hvpos.ne']
  have hpin : inner ℂ y e ≠ 0 := by
    change inner ℂ (t • v) e ≠ 0
    rw [inner_smul_left]
    exact mul_ne_zero (by simpa using ht0) hve
  let A := ContinuousLinearMap.adjoint T
  have hA (w : H) (hw : w ∈ Mᗮ) : A w ∈ Mᗮ := by
    apply (M.mem_orthogonal _).mpr
    intro u hu
    exact (ContinuousLinearMap.adjoint_inner_right T u w).trans
      ((M.mem_orthogonal w).mp hw (T u) (hinv u hu))
  have hpow (k : ℕ) : (A ^ k) y ∈ Mᗮ := by
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact hA _ ih
  let d := ‖inner ℂ x a‖ / ‖x‖
  have hd : 0 < d := div_pos (norm_pos_iff.mpr hxa) hxpos
  have hg (j : ℕ) (z : Fin (j + 1) → ℂ) :
      d ≤ ‖a - ∑ k, z k • (A ^ (k : ℕ)) y‖ := by
    let w := ∑ k, z k • (A ^ (k : ℕ)) y
    have hw : w ∈ Mᗮ := (Mᗮ).sum_mem fun k _ => (Mᗮ).smul_mem _ (hpow k)
    have hz := (M.mem_orthogonal w).mp hw x hx
    change ‖inner ℂ x a‖ / ‖x‖ ≤ ‖a - w‖
    apply (div_le_iff₀ hxpos).mpr
    calc
      ‖inner ℂ x a‖ = ‖inner ℂ x (a - w)‖ := by rw [inner_sub_right, hz, sub_zero]
      _ ≤ ‖x‖ * ‖a - w‖ := by
        first | exact norm_inner_le_norm x (a - w) | exact norm_inner_le_norm ℂ x (a - w)
      _ = ‖a - w‖ * ‖x‖ := mul_comm _ _
  have hf (j : ℕ) := finite_columns_projected_gap Q hlim hmono a
    (fun k : Fin (j+1) => (A ^ (k : ℕ)) y)
    (r := (1/2 : ℝ)) (by norm_num) (by norm_num) (hg j)
  choose m hm using hf
  exact ⟨y, (1/2) * d, ‖inner ℂ y e‖, m, hunit, norm_pos_iff.mpr hpin,
    le_rfl, mul_pos (by norm_num) hd, hm⟩

theorem adjoint_polynomial_gap_gives_invariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (a y : H) (hy : y ≠ 0) {c : ℝ} (hc : 0 < c)
    (hg : ∀ p : Polynomial ℂ, c ≤ ‖a - (Polynomial.aeval (ContinuousLinearMap.adjoint T) p) y‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  let A := ContinuousLinearMap.adjoint T
  let v (p : Polynomial ℂ) : H := (Polynomial.aeval A p) y
  let S : Submodule ℂ H :=
    { carrier := Set.range v
      zero_mem' := ⟨0, by simp [v]⟩
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, by simp [v]⟩
      smul_mem' := by
        rintro z _ ⟨p, rfl⟩
        exact ⟨z • p, by simp [v]⟩ }
  have hS : (S : Set H) ⊆ {w : H | c ≤ ‖a - w‖} := by
    rintro _ ⟨p, rfl⟩
    exact hg p
  have hcl := closure_minimal hS
    (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
  have hyS : y ∈ S := ⟨1, by simp [v]⟩
  refine ⟨Sᗮ, S.isClosed_orthogonal, ?_, ?_, ?_⟩
  · intro hb
    have ht : S.topologicalClosure = ⊤ := by
      rw [← S.orthogonal_orthogonal_eq_closure, hb]
      simp
    have ha : a ∈ S.topologicalClosure := by simp [ht]
    have hca : c ≤ ‖a - a‖ := hcl ha
    exact hc.not_ge (by simpa using hca)
  · intro ht
    have hyo : y ∈ Sᗮ := by simp [ht]
    exact hy (by simpa using (S.mem_orthogonal y).mp hyo y hyS)
  · intro x hx
    apply (S.mem_orthogonal _).mpr
    rintro _ ⟨p, rfl⟩
    have hA : A (v p) ∈ S := ⟨Polynomial.X * p, by simp [v]⟩
    exact (ContinuousLinearMap.adjoint_inner_left T x (v p)) ▸
      (S.mem_orthogonal x).mp hx (A (v p)) hA



end Problem
