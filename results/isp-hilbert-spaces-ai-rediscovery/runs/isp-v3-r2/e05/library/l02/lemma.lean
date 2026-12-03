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
