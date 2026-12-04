```lean
open scoped BigOperators

noncomputable def cutOrbit {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) : Submodule ℂ H :=
  (Submodule.span ℂ (Set.range (fun n : ℕ => (T ^ n) x))).topologicalClosure

theorem cutOrbit_power_mem {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) (k : ℕ) : (T ^ k) x ∈ cutOrbit T x :=
  (Submodule.span ℂ _).le_topologicalClosure (Submodule.subset_span ⟨k, rfl⟩)

theorem cutOrbit_le_closed {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) (M : Submodule ℂ H) (hc : IsClosed (M : Set H))
    (h : ∀ k : ℕ, (T ^ k) x ∈ M) : cutOrbit T x ≤ M := by
  apply Submodule.topologicalClosure_minimal _ _ hc
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact h k

theorem cutOrbit_closed {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) : IsClosed (cutOrbit T x : Set H) :=
  Submodule.isClosed_topologicalClosure _

theorem cutOrbit_invariant {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) : ∀ y ∈ cutOrbit T x, T y ∈ cutOrbit T x := by
  have h := cutOrbit_le_closed T x ((cutOrbit T x).comap T.toLinearMap)
    ((cutOrbit_closed T x).preimage T.continuous) (fun k => by
      change T ((T ^ k) x) ∈ cutOrbit T x
      simpa only [pow_succ' T, mul_apply_eq_comp] using cutOrbit_power_mem T x (k+1))
  exact fun _ hy => h hy

-- Exact finite-cut formula for the zeroth head vector. The scalar in the
-- ternary application is β_m^k b_j; no uniform lower bound on it is needed.
theorem cutOrbit_axis_iff
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (d : ℕ) (T : H →L[ℂ] H) (A : V →L[ℂ] V)
    (E : Fin (d+1) → V →L[ℂ] H) (F : Fin (d+1) → H →L[ℂ] V)
    (hFE : ∀ i j z, F i (E j z) = if i = j then z else 0)
    (hsum : ∀ y : H, ∑ i, E i (F i y) = y)
    (v : V) (b : ℕ → Fin (d+1) → ℂ) (hb : ∀ k j, b k j ≠ 0)
    (hp : ∀ k (j : Fin (d+1)), (T ^ ((d+1)*k + (j : ℕ))) (E 0 v) =
      b k j • E j ((A ^ k) v))
    (y : H) : y ∈ cutOrbit T (E 0 v) ↔ ∀ i, F i y ∈ cutOrbit A v := by
  constructor
  · intro hy i
    apply (cutOrbit_le_closed T (E 0 v) ((cutOrbit A v).comap (F i).toLinearMap)
      ((cutOrbit_closed A v).preimage (F i).continuous) ?_) hy
    intro n
    let j : Fin (d+1) := ⟨n % (d+1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
    let k := n / (d+1)
    have hn : (d+1)*k + (j : ℕ) = n := by
      dsimp [k, j]
      rw [Nat.add_comm, Nat.mod_add_div]
    change F i ((T ^ n) (E 0 v)) ∈ cutOrbit A v
    rw [← hn, hp, map_smul, hFE]
    apply (cutOrbit A v).smul_mem
    split
    · exact cutOrbit_power_mem A v k
    · exact (cutOrbit A v).zero_mem
  · intro hy
    rw [← hsum y]
    apply (cutOrbit T (E 0 v)).sum_mem
    intro i _
    apply (cutOrbit_le_closed A v ((cutOrbit T (E 0 v)).comap (E i).toLinearMap)
      ((cutOrbit_closed T (E 0 v)).preimage (E i).continuous) ?_) (hy i)
    intro k
    change E i ((A ^ k) v) ∈ cutOrbit T (E 0 v)
    have h := cutOrbit_power_mem T (E 0 v) ((d+1)*k + (i : ℕ))
    rw [hp] at h
    simpa [smul_smul, hb k i] using
      (cutOrbit T (E 0 v)).smul_mem (b k i)⁻¹ h
```
