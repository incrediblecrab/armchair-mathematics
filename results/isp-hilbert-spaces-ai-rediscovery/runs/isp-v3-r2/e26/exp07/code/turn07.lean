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

-- from e05/library/l00
open Filter Topology
open scoped BigOperators

theorem fixed_schedule_compact_gap
    {Y V : Type*} [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {K : Set Y} (hK : IsCompact K) (b : ℕ → V)
    (col : (j : ℕ) → Fin (j + 1) → Y → V)
    (hcol : ∀ j k, Continuous (col j k)) (c : ℝ)
    (h : ∀ J : ℕ, ∃ y ∈ K, ∀ j ≤ J, ∀ z : Fin (j + 1) → ℂ,
      c ≤ ‖b j - ∑ k, z k • col j k y‖) :
    ∃ y ∈ K, ∀ j : ℕ, ∀ z : Fin (j + 1) → ℂ,
      c ≤ ‖b j - ∑ k, z k • col j k y‖ := by
  classical
  let F (j : ℕ) : Set Y := ⋂ z : Fin (j + 1) → ℂ,
    {y : Y | c ≤ ‖b j - ∑ k, z k • col j k y‖}
  have hF (j : ℕ) : IsClosed (F j) := by
    apply isClosed_iInter
    intro z
    apply isClosed_le continuous_const
    fun_prop
  by_contra hn
  have cover : K ⊆ ⋃ j, (F j)ᶜ := by
    intro y hy
    by_contra hout
    apply hn
    refine ⟨y, hy, fun j => ?_⟩
    have hj : y ∈ F j := by
      by_contra hmiss
      exact hout (Set.mem_iUnion.mpr ⟨j, hmiss⟩)
    simpa only [F, Set.mem_iInter, Set.mem_setOf_eq] using hj
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover _ (fun j => (hF j).isOpen_compl) cover
  obtain ⟨y, hy, hall⟩ := h (s.sup id)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨hjs, hbad⟩ := Set.mem_iUnion.mp hj
  apply hbad
  simpa only [F, Set.mem_iInter, Set.mem_setOf_eq] using
    hall j (Finset.le_sup (f := id) hjs)

-- from e05/library/l01
open Filter Topology
open scoped BigOperators

noncomputable def weakRieszVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : WeakDual ℂ H) : H :=
  (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual f)

theorem weakRieszVec_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : WeakDual ℂ H) (v : H) :
    inner ℂ (weakRieszVec f) v = f v := by
  rw [← InnerProductSpace.toDual_apply_apply]
  simp [weakRieszVec]

theorem continuous_weakRieszVec_coord {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) (u : H) :
    Continuous fun f : WeakDual ℂ H => inner ℂ u (B (weakRieszVec f)) := by
  have h (f : WeakDual ℂ H) :
      inner ℂ u (B (weakRieszVec f)) = star (f (ContinuousLinearMap.adjoint B u)) := by
    calc
      _ = inner ℂ (ContinuousLinearMap.adjoint B u) (weakRieszVec f) :=
        (ContinuousLinearMap.adjoint_inner_left B _ _).symm
      _ = (starRingEnd ℂ) (inner ℂ (weakRieszVec f) (ContinuousLinearMap.adjoint B u)) :=
        (inner_conj_symm _ _).symm
      _ = _ := by rw [weakRieszVec_inner]; rfl
  simp_rw [h]
  exact (WeakDual.eval_continuous (ContinuousLinearMap.adjoint B u)).star

theorem weak_projected_schedule_gap
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : Polynomial ℂ → H →L[ℂ] H) (a e : H) (u : ℕ → H) (hu : Orthonormal ℂ u)
    (m : ℕ → ℕ) {c δ : ℝ} (hδ : 0 < δ)
    (h : ∀ J : ℕ, ∃ y : H, ‖y‖ ≤ 1 ∧ δ ≤ ‖inner ℂ y e‖ ∧
      ∀ j ≤ J, ∀ p : Polynomial ℂ, p.natDegree ≤ j →
        c^2 ≤ ∑ i ∈ Finset.range (m j), ‖inner ℂ (u i) (a - B p y)‖^2) :
    ∃ y : H, y ≠ 0 ∧ ∀ p : Polynomial ℂ, c ≤ ‖a - B p y‖ := by
  classical
  let K : Set (WeakDual ℂ H) :=
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1) ∩ {f | δ ≤ ‖f e‖}
  have hK : IsCompact K := (WeakDual.isCompact_closedBall (0 : StrongDual ℂ H) 1).inter_right
    (isClosed_le continuous_const (WeakDual.eval_continuous e).norm)
  let F (j : ℕ) : Set (WeakDual ℂ H) :=
    ⋂ (p : Polynomial ℂ) (_ : p.natDegree ≤ j),
      {f | c^2 ≤ ∑ i ∈ Finset.range (m j), ‖inner ℂ (u i) (a - B p (weakRieszVec f))‖^2}
  have hF (j : ℕ) : IsClosed (F j) := by
    apply isClosed_iInter
    intro p
    apply isClosed_iInter
    intro _
    apply isClosed_le continuous_const
    have hcoord (i : ℕ) : Continuous fun f : WeakDual ℂ H =>
        inner ℂ (u i) (a - B p (weakRieszVec f)) := by
      simp_rw [inner_sub_right]
      exact continuous_const.sub (continuous_weakRieszVec_coord (B p) (u i))
    exact continuous_finsetSum _ (fun i _ => (hcoord i).norm.pow 2)
  by_contra hn
  have cover : K ⊆ ⋃ j, (F j)ᶜ := by
    intro f hf
    by_contra hout
    apply hn
    refine ⟨weakRieszVec f, ?_, fun p => ?_⟩
    · intro hz
      have he : δ ≤ ‖f e‖ := hf.2
      rw [← weakRieszVec_inner f e, hz] at he
      exact hδ.not_ge (by simpa using he)
    · have hj : f ∈ F p.natDegree := by
        by_contra hmiss
        exact hout (Set.mem_iUnion.mpr ⟨p.natDegree, hmiss⟩)
      simp only [F, Set.mem_iInter, Set.mem_setOf_eq] at hj
      have hsq := (hj p le_rfl).trans
        (Orthonormal.sum_inner_products_le (a - B p (weakRieszVec f)) hu)
      nlinarith [norm_nonneg (a - B p (weakRieszVec f))]
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover _ (fun j => (hF j).isOpen_compl) cover
  obtain ⟨y, hy, he, hall⟩ := h (s.sup id)
  let f := StrongDual.toWeakDual ((InnerProductSpace.toDual ℂ H) y)
  have hfy : weakRieszVec f = y := (InnerProductSpace.toDual ℂ H).symm_apply_apply y
  have hf : f ∈ K := by
    constructor
    · change dist ((InnerProductSpace.toDual ℂ H) y) 0 ≤ 1
      simpa using hy
    · change δ ≤ ‖f e‖
      rwa [← weakRieszVec_inner f e, hfy]
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hs hf)
  obtain ⟨hjs, hbad⟩ := Set.mem_iUnion.mp hj
  apply hbad
  simpa only [F, Set.mem_iInter, Set.mem_setOf_eq, hfy] using
    hall j (Finset.le_sup (f := id) hjs)

-- from e05/library/l02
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

-- from e05/library/l03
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
        ‖(v : H)‖ = ‖v‖ := by rfl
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
      _ ≤ ‖x‖ * ‖a - w‖ := by exact norm_inner_le_norm x (a - w)
      _ = ‖a - w‖ * ‖x‖ := mul_comm _ _
  have hf (j : ℕ) := finite_columns_projected_gap Q hlim hmono a
    (fun k : Fin (j+1) => (A ^ (k : ℕ)) y)
    (r := (1/2 : ℝ)) (by norm_num) (by norm_num) (hg j)
  choose m hm using hf
  exact ⟨y, (1/2) * d, ‖inner ℂ y e‖, m, hunit, norm_pos_iff.mpr hpin,
    le_rfl, mul_pos (by norm_num) hd, hm⟩

-- from e05/library/l04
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

-- from e05/library/l05
open Filter Topology

theorem reset_slice_limit (x : lp (fun _ : ℕ => ℂ) 2) (i : ℕ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (u : ℕ → lp (fun _ : ℕ => ℂ) 2)
    (hv : ∀ k, u k 0 = x i)
    (hcut : ∀ k m, m ≠ 0 → m < N k → u k m = 0)
    (hrow : ∀ k m, m ≠ 0 → ‖u k m‖ ≤ ‖x (m + i)‖) :
    Tendsto u atTop (𝓝 (lp.single 2 0 (x i))) := by
  let w (k : ℕ) := u k - lp.single 2 0 (x i)
  have hw0 (k : ℕ) : w k 0 = 0 := by
    change u k 0 - (lp.single 2 0 (x i) : lp (fun _ : ℕ => ℂ) 2) 0 = 0
    simp [lp.single_apply, hv]
  have hw (k m : ℕ) (hm : m ≠ 0) : w k m = u k m := by
    change u k m - (lp.single 2 0 (x i) : lp (fun _ : ℕ => ℂ) 2) m = u k m
    simp [lp.single_apply, Pi.single_apply, hm, Ne.symm hm]
  have hhead (k m : ℕ) (hm : m < N k) : w k m = 0 := by
    by_cases hz : m = 0
    · simpa [hz] using hw0 k
    · rw [hw k m hz, hcut k m hz hm]
  have hdom (k m : ℕ) : ‖w k m‖ ≤ ‖x (m + i)‖ := by
    by_cases hz : m = 0
    · simpa [hz, hw0] using norm_nonneg (x (0 + i))
    · rw [hw k m hz]
      exact hrow k m hz
  have hsum (y : lp (fun _ : ℕ => ℂ) 2) :
      HasSum (fun m => ‖y m‖ ^ 2) (‖y‖ ^ 2) := by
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

-- from e05/library/l06
open Filter Topology

theorem bounded_prefix_inverses_force_zero_gap
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (e x : H) (v : ℕ → H) (S : ℕ → H →L[ℂ] H)
    (C : ℝ) (hv : Tendsto v atTop (𝓝 x))
    (hbound : ∀ n, ‖S n‖ ≤ C) (hinv : ∀ n, S n (v n) = e)
    (halg : ∀ n, S n ∈ closure (Set.range (fun p : Polynomial ℂ => Polynomial.aeval T p))) :
    e ∈ closure (Set.range (fun p : Polynomial ℂ => (Polynomial.aeval T p) x)) := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hbound 0)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hsmall : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hv) _ hsmall
  have hvN := hN N le_rfl
  rw [dist_eq_norm] at hvN
  have h₁ : ‖S N (v N - x)‖ < ε / 2 := by
    calc
      ‖S N (v N - x)‖ ≤ ‖S N‖ * ‖v N - x‖ := (S N).le_opNorm _
      _ ≤ (C + 1) * ‖v N - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith [hbound N]) (norm_nonneg _)
      _ < ε / 2 := by
        have h := (lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hvN
        nlinarith
  obtain ⟨A, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp (halg N)
    (ε / (2 * (‖x‖ + 1))) (by positivity)
  rw [dist_eq_norm] at hp
  have h₂ : ‖(S N - Polynomial.aeval T p) x‖ < ε / 2 := by
    calc
      _ ≤ ‖S N - Polynomial.aeval T p‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖S N - Polynomial.aeval T p‖ * (‖x‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < ε / 2 := by
        have h := (lt_div_iff₀ (by positivity : 0 < 2 * (‖x‖ + 1))).mp hp
        nlinarith
  refine ⟨(Polynomial.aeval T p) x, ⟨p, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← hinv N]
  calc
    _ = ‖S N (v N - x) + (S N - Polynomial.aeval T p) x‖ := by
      simp only [map_sub, ContinuousLinearMap.sub_apply, sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

theorem commuting_coercivity_bound
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (N A : H →L[ℂ] H) (hcomm : Commute A N)
    (hstep : ∀ y : H, ‖y‖ ≤ ‖N y‖ + ‖A y‖)
    (k : ℕ) (hk : ‖N ^ k‖ ≤ 1 / 2) (x : H) :
    ‖x‖ ≤ (2 * ∑ i ∈ Finset.range k, ‖N ^ i‖) * ‖A x‖ := by
  have iter (n : ℕ) :
      ‖x‖ ≤ ‖(N ^ n) x‖ + (∑ i ∈ Finset.range n, ‖N ^ i‖) * ‖A x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : A ((N ^ n) x) = (N ^ n) (A x) :=
        congrArg (fun L : H →L[ℂ] H => L x) (hcomm.pow_right n).eq
      have hp : N ((N ^ n) x) = (N ^ (n + 1)) x := by rw [pow_succ']; rfl
      have hs := hstep ((N ^ n) x)
      rw [he, hp] at hs
      have hb := (N ^ n).le_opNorm (A x)
      rw [Finset.sum_range_succ, add_mul]
      linarith
  have ht := ((N ^ k).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg x))
  have hi := iter k
  linarith

-- from e05/library/l07
open scoped InnerProductSpace

theorem fresh_gram_defect_identity
    {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : U →L[ℝ] V) (e : V) (t : ℝ) (ht : 0 ≤ t) (v u : U) :
    let F := fun y : U => ‖A y - e‖ ^ 2 + t * ‖y‖ ^ 2
    let g := A.adjoint (A v - e) + t • v
    t * (F u - F v) + ‖g‖ ^ 2 =
      t * ‖A (u - v)‖ ^ 2 + ‖g + t • (u - v)‖ ^ 2 := by
  let w := u - v
  let r := A v - e
  let g := A.adjoint r + t • v
  change t * ((‖A u - e‖ ^ 2 + t * ‖u‖ ^ 2) -
    (‖r‖ ^ 2 + t * ‖v‖ ^ 2)) + ‖g‖ ^ 2 =
      t * ‖A w‖ ^ 2 + ‖g + t • w‖ ^ 2
  have hu : v + w = u := by dsimp [w]; abel
  have hr : r + A w = A u - e := by dsimp [r, w]; rw [map_sub]; abel
  have hadj : ⟪A.adjoint r, w⟫_ℝ = ⟪r, A w⟫_ℝ := by exact?
  have hg : ⟪g, w⟫_ℝ = ⟪r, A w⟫_ℝ + t * ⟪v, w⟫_ℝ := by
    rw [show g = A.adjoint r + t • v from rfl, inner_add_left, hadj,
      real_inner_smul_left]
  have he : ‖A u - e‖ ^ 2 = ‖r‖ ^ 2 + 2 * ⟪r, A w⟫_ℝ + ‖A w‖ ^ 2 := by
    rw [← hr, norm_add_sq_real]
  have hx : ‖u‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, w⟫_ℝ + ‖w‖ ^ 2 := by
    rw [← hu, norm_add_sq_real]
  rw [he, hx, norm_add_sq_real g (t • w), real_inner_smul_right, hg,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  ring

open scoped BigOperators

private theorem coherent_affine_pow_deriv (a b : ℂ) (n : ℕ) :
    HasDerivAt (fun z : ℂ => (a + z * b) ^ (n + 1))
      (((n + 1 : ℕ) : ℂ) * a ^ n * b) 0 := by
  simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const b).const_add a).fun_pow (n + 1))

private theorem coherent_lower_first_power
    {ι : Type*} [Fintype ι] (n : ℕ) (w A B : ι → ℂ) (h a b : ℂ)
    (H : ∀ s : ℂ, (∑ i, w i * (A i + s * B i) ^ (n + 1)) =
      h * (a + s * b) ^ (n + 1)) :
    (∑ i, w i * (A i ^ n * B i)) = h * (a ^ n * b) := by
  classical
  have hL : HasDerivAt (fun s : ℂ => ∑ i, w i * (A i + s * B i) ^ (n + 1))
      (∑ i, w i * (((n + 1 : ℕ) : ℂ) * A i ^ n * B i)) 0 :=
    HasDerivAt.fun_sum fun i _ =>
      (coherent_affine_pow_deriv (A i) (B i) n).const_mul (w i)
  have hR := (coherent_affine_pow_deriv a b n).const_mul h
  rw [show (fun s : ℂ => ∑ i, w i * (A i + s * B i) ^ (n + 1)) =
      (fun s : ℂ => h * (a + s * b) ^ (n + 1)) from funext H] at hL
  have hd := hL.unique hR
  apply mul_left_cancel₀ (show ((n + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
  rw [Finset.mul_sum]
  calc
    _ = ∑ i, w i * (((n + 1 : ℕ) : ℂ) * A i ^ n * B i) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := hd
    _ = _ := by ring

theorem coherent_design_mixed_rounding_entry
    {ι : Type*} [Fintype ι] (n : ℕ) (w A B C D : ι → ℂ) (h a b c d : ℂ)
    (H : ∀ s t : ℂ, (∑ i, w i * ((A i + s * B i) * (C i + t * D i)) ^ (n + 1 + 1)) =
      h * ((a + t * c) + s * (b + t * d)) ^ (n + 1 + 1)) :
    ((n + 1 + 1 : ℕ) : ℂ) *
        (∑ i, (w i * (A i ^ (n + 1) * B i)) * (C i ^ (n + 1) * D i)) =
      h * (((n + 1 : ℕ) : ℂ) * a ^ n * c * b + a ^ (n + 1) * d) := by
  classical
  have hfirst (t : ℂ) :
      (∑ i, (w i * (A i ^ (n + 1) * B i)) * (C i + t * D i) ^ (n + 1 + 1)) =
        h * ((a + t * c) ^ (n + 1) * (b + t * d)) := by
    have H' := coherent_lower_first_power (n + 1)
      (fun i => w i * (C i + t * D i) ^ (n + 1 + 1)) A B h (a + t * c) (b + t * d)
      (fun s => by simpa only [mul_pow, mul_assoc, mul_comm, mul_left_comm] using H s t)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using H'
  have hg : HasDerivAt (fun t : ℂ => b + t * d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const d).const_add b)
  have hL : HasDerivAt
      (fun t : ℂ => ∑ i, (w i * (A i ^ (n + 1) * B i)) * (C i + t * D i) ^ (n + 1 + 1))
      (∑ i, (w i * (A i ^ (n + 1) * B i)) * (((n + 1 + 1 : ℕ) : ℂ) * C i ^ (n + 1) * D i)) 0 :=
    HasDerivAt.fun_sum fun i _ =>
      (coherent_affine_pow_deriv (C i) (D i) (n + 1)).const_mul _
  rw [funext hfirst] at hL
  have hd := hL.unique (((coherent_affine_pow_deriv a c n).mul hg).const_mul h)
  calc
    _ = ∑ i, (w i * (A i ^ (n + 1) * B i)) *
        (((n + 1 + 1 : ℕ) : ℂ) * C i ^ (n + 1) * D i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simpa only [zero_mul, mul_zero, add_zero, zero_add, add_comm, mul_assoc, mul_comm,
        mul_left_comm] using hd

theorem coherent_rounding_on_power_dyads
    {ι Y : Type*} [Fintype ι] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (n d : ℕ) (w : ι → ℂ) (z : ι → Y)
    (hdesign : ∀ x y : Y,
      (∑ i, w i * (inner ℂ x (z i) * inner ℂ (z i) y) ^ (n + 1 + 1)) =
      (((n + 1 + 1 : ℕ) : ℂ) / ((n + 1 + d : ℕ) : ℂ)) * inner ℂ x y ^ (n + 1 + 1))
    (x y p q : Y) :
    ((n + 1 + d : ℕ) : ℂ) *
        (∑ i, (w i * (inner ℂ x (z i) ^ (n + 1) * inner ℂ p (z i))) *
          (inner ℂ (z i) y ^ (n + 1) * inner ℂ (z i) q)) =
      ((n + 1 : ℕ) : ℂ) * inner ℂ x y ^ n * inner ℂ x q * inner ℂ p y +
        inner ℂ x y ^ (n + 1) * inner ℂ p q := by
  let R : ℂ := ((n + 1 + 1 : ℕ) : ℂ)
  let Z : ℂ := ((n + 1 + d : ℕ) : ℂ)
  have hR : R ≠ 0 := by
    dsimp only [R]
    exact_mod_cast (show n + 1 + 1 ≠ 0 by omega)
  have hZ : Z ≠ 0 := by
    dsimp only [Z]
    exact_mod_cast (show n + 1 + d ≠ 0 by omega)
  have hleft (s : ℂ) (u : Y) :
      inner ℂ (x + star s • p) u = inner ℂ x u + s * inner ℂ p u := by
    rw [inner_add_left, inner_smul_left]
    change inner ℂ x u + star (star s) * inner ℂ p u = _
    rw [star_star]
  have hright (t : ℂ) (u : Y) :
      inner ℂ u (y + t • q) = inner ℂ u y + t * inner ℂ u q := by
    rw [inner_add_right, inner_smul_right]
  have he := coherent_design_mixed_rounding_entry n w
    (fun i => inner ℂ x (z i)) (fun i => inner ℂ p (z i))
    (fun i => inner ℂ (z i) y) (fun i => inner ℂ (z i) q)
    (R / Z) (inner ℂ x y) (inner ℂ p y) (inner ℂ x q) (inner ℂ p q)
    (fun s t => by
      have hh := hdesign (x + star s • p) (y + t • q)
      simp_rw [hleft, hright] at hh
      exact hh)
  let L := ∑ i, (w i * (inner ℂ x (z i) ^ (n + 1) * inner ℂ p (z i))) *
    (inner ℂ (z i) y ^ (n + 1) * inner ℂ (z i) q)
  let V := ((n + 1 : ℕ) : ℂ) * inner ℂ x y ^ n * inner ℂ x q * inner ℂ p y +
    inner ℂ x y ^ (n + 1) * inner ℂ p q
  change R * L = (R / Z) * V at he
  change Z * L = V
  apply mul_left_cancel₀ hR
  calc
    R * (Z * L) = Z * (R * L) := by ring
    _ = Z * ((R / Z) * V) := by rw [he]
    _ = R * V := by field_simp [hZ] <;> ring

theorem coherent_contraction_moment_bound
    {ι X Y : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (B : X →L[ℂ] Y) (hB : ‖B‖ ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (u : ι → X) (hu : ∀ i, ‖u i‖ ≤ 1)
    (r d : ℕ) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) :
    ((r : ℝ) * q + ∑ i, w i * ‖B (u i)‖ ^ 2) / ((r : ℝ) + d) ≤
      q + 1 / ((r : ℝ) + d) := by
  have hnoise : (∑ i, w i * ‖B (u i)‖ ^ 2) ≤ 1 := calc
    _ ≤ ∑ i, w i * 1 := by
      apply Finset.sum_le_sum
      intro i _
      have h := ((B.le_opNorm (u i)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hB)).trans (hu i)
      exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (B (u i))]) (hw i)
    _ = _ := by simpa using hs
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hZ : 0 < (r : ℝ) + d := add_pos_of_pos_of_nonneg (by exact_mod_cast hr) hd
  calc
    _ ≤ (((r : ℝ) + d) * q + 1) / ((r : ℝ) + d) :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hd hq]) hZ.le
    _ = _ := by field_simp [hZ.ne'] <;> ring



end Problem
