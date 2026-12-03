import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


section OrbitGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def gramOrbitSpan (T : H →L[ℂ] H) (x : H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun k : ℕ => T^[k] x)

theorem gramOrbit_weighted (T : H →L[ℂ] H) (x : H) (w : ℕ → ℂ)
    (hw : ∀ k, w k ≠ 0) :
    Submodule.span ℂ (Set.range fun k : ℕ => w k • T^[k] x) = gramOrbitSpan T x := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    have hm : w k • T^[k] x ∈
        Submodule.span ℂ (Set.range fun j : ℕ => w j • T^[j] x) :=
      Submodule.subset_span ⟨k, rfl⟩
    simpa [smul_smul, hw] using Submodule.smul_mem _ (w k)⁻¹ hm

theorem gramOrbit_le {T : H →L[ℂ] H} {x : H} {M : Submodule ℂ H}
    (hx : x ∈ M) (hinv : ∀ y ∈ M, T y ∈ M) : gramOrbitSpan T x ≤ M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  induction k with
  | zero => exact hx
  | succ k ih =>
    change T^[k + 1] x ∈ M
    rw [Function.iterate_succ_apply']
    exact hinv _ ih

theorem gramOrbit_closed_le {T : H →L[ℂ] H} {x : H} {M : Submodule ℂ H}
    (hc : IsClosed (M : Set H)) (hx : x ∈ M) (hinv : ∀ y ∈ M, T y ∈ M) :
    (gramOrbitSpan T x).topologicalClosure ≤ M := by
  exact closure_minimal
    (show (gramOrbitSpan T x : Set H) ⊆ (M : Set H) from gramOrbit_le hx hinv) hc

theorem gramOrbit_invariant (T : H →L[ℂ] H) (x : H) :
    ∀ y ∈ (gramOrbitSpan T x).topologicalClosure,
      T y ∈ (gramOrbitSpan T x).topologicalClosure := by
  let V := gramOrbitSpan T x
  let M := V.topologicalClosure
  have h : V ≤ M.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change T (T^[k] x) ∈ closure (V : Set H)
    apply subset_closure
    apply Submodule.subset_span
    exact ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩
  have hc : IsClosed (M : Set H) := isClosed_closure
  have hc' : IsClosed (M.comap T.toLinearMap : Set H) := hc.preimage T.continuous
  exact fun y hy => closure_minimal (show (V : Set H) ⊆ (M.comap T.toLinearMap : Set H)
    from h) hc' hy

theorem gram_infDist_pos (e : H) (V : Submodule ℂ H) :
    0 < Metric.infDist e (V : Set H) ↔ e ∉ V.topologicalClosure := by
  change _ ↔ e ∉ closure (V : Set H)
  rw [Metric.mem_closure_iff]
  constructor
  · intro h he
    obtain ⟨y, hy, hdy⟩ := he _ h
    exact (not_lt_of_ge (Metric.infDist_le_dist_of_mem hy)) hdy
  · intro h
    by_contra! hle
    apply h
    intro r hr
    exact (Metric.infDist_lt_iff (s := (V : Set H)) ⟨0, V.zero_mem⟩).mp (hle.trans_lt hr)

theorem gramOrbit_gap_iff (T : H →L[ℂ] H) (e : H)
    (he : (gramOrbitSpan T e).topologicalClosure = ⊤) :
    (∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ y ∈ M, T y ∈ M) ↔
    ∃ x : H, ‖x‖ = 1 ∧ 0 < Metric.infDist e (gramOrbitSpan T x : Set H) := by
  constructor
  · rintro ⟨M, hc, hbot, htop, hinv⟩
    have hne : e ∉ M := by
      intro hem
      have h := gramOrbit_closed_le hc hem hinv
      rw [he] at h
      exact htop (top_unique h)
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ M, y ≠ (0 : H) := by
      by_contra! hn
      apply hbot
      apply le_antisymm _ bot_le
      intro y hy
      simpa using hn y hy
    let x := (‖y‖ : ℂ)⁻¹ • y
    have hx : x ∈ M := M.smul_mem _ hy
    have hny : ‖y‖ ≠ 0 := (norm_pos_iff.mpr hy0).ne'
    refine ⟨x, ?_, (gram_infDist_pos e _).2 (fun hm => hne (gramOrbit_closed_le hc hx hinv hm))⟩
    simp [x, norm_smul, hny]
  · rintro ⟨x, hx, hgap⟩
    let V := gramOrbitSpan T x
    have hxm : x ∈ V := Submodule.subset_span ⟨0, rfl⟩
    have hxc : x ∈ V.topologicalClosure := subset_closure (s := (V : Set H)) hxm
    refine ⟨V.topologicalClosure, isClosed_closure, ?_, ?_, gramOrbit_invariant T x⟩
    · intro heq
      rw [heq] at hxc
      have hx0 : x = 0 := by simpa using hxc
      simp [hx0] at hx
    · intro heq
      apply (gram_infDist_pos e _).1 hgap
      change e ∈ V.topologicalClosure
      rw [heq]
      exact Submodule.mem_top

end OrbitGap



end Problem
