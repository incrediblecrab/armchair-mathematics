```lean
open Filter Topology in
theorem invariant_of_power_dominated_subsequence
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T K : H →L[ℂ] H) (hK : K ≠ 0) (hTK : ∀ x : H, T (K x) = K (T x))
    (u : H) (r : ℝ) (hr : 0 < r)
    (hfast : ∀ c : ℝ, 0 < c → ∃ n : ℕ,
      c ^ n * ‖((K : H → H)^[n]) u‖ < ‖u‖ - r)
    (hloc : ∀ z : ℕ → H, (∀ j, ‖z j - u‖ < r) →
      ∃ (s : ℕ → ℕ) (y : ℕ → H) (v : H),
        StrictMono s ∧ v ≠ 0 ∧ Tendsto y atTop (𝓝 v) ∧
        ∀ j n : ℕ, ‖((K : H → H)^[n]) (y j)‖ ≤
          ‖((K : H → H)^[n]) (z (s j))‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  classical
  by_contra hnone
  have hall := (no_invariant_iff_all_nonzero_cyclic T).mp hnone
  have hnz (v : H) (hv : v ≠ 0) : K v ≠ 0 := by
    intro hz
    have hi (x : H) (hx : x ∈ LinearMap.ker K.toLinearMap) :
        T x ∈ LinearMap.ker K.toLinearMap := by
      change K x = 0 at hx
      change K (T x) = 0
      rw [← hTK x, hx, map_zero]
    have hle := orbitClosure_le_of_invariant T v (LinearMap.ker K.toLinearMap)
      K.isClosed_ker hi (show v ∈ LinearMap.ker K.toLinearMap from hz)
    rw [hall v hv] at hle
    apply hK
    ext x
    exact hle (show x ∈ (⊤ : Submodule ℂ H) from trivial)

  let comm (A : H →L[ℂ] H) : Prop := ∀ z : H, A (K z) = K (A z)
  have decode (v : H) (hv : v ≠ 0) :
      ∃ A : H →L[ℂ] H, comm A ∧ ‖A v - u‖ < r := by
    let D : Submodule ℂ H :=
      { carrier := {y | ∃ A : H →L[ℂ] H, comm A ∧ A v = y}
        zero_mem' := ⟨0, fun z => by simp, rfl⟩
        add_mem' := by
          rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
          refine ⟨A + B, fun z => ?_, rfl⟩
          change A (K z) + B (K z) = K (A z + B z)
          rw [hA z, hB z, map_add]
        smul_mem' := by
          rintro c _ ⟨A, hA, rfl⟩
          refine ⟨c • A, fun z => ?_, rfl⟩
          change c • A (K z) = K (c • A z)
          rw [hA z, map_smul] }
    have hit (n : ℕ) : ((T : H → H)^[n]) v ∈ D := by
      induction n with
      | zero => exact ⟨ContinuousLinearMap.id ℂ H, fun _ => rfl, rfl⟩
      | succ n ih =>
        obtain ⟨A, hA, he⟩ : ∃ A : H →L[ℂ] H, comm A ∧
            A v = ((T : H → H)^[n]) v := ih
        refine ⟨T.comp A, fun z => (congrArg T (hA z)).trans (hTK (A z)), ?_⟩
        change T (A v) = _
        rw [he, Function.iterate_succ_apply' (T : H → H) n v]
    have hle : orbitClosure T v ≤ D.topologicalClosure :=
      orbitClosure_le_of_iterates_mem T v _ isClosed_closure
        (fun n => subset_closure (show ((T : H → H)^[n]) v ∈ (D : Set H) from hit n))
    rw [hall v hv] at hle
    have hcl : u ∈ closure (D : Set H) :=
      hle (show u ∈ (⊤ : Submodule ℂ H) from trivial)
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hcl r hr
    obtain ⟨A, hA, he⟩ : ∃ A : H →L[ℂ] H, comm A ∧ A v = y := hy
    refine ⟨A, hA, ?_⟩
    rw [he]
    simpa only [dist_eq_norm, norm_sub_rev] using hd

  have powers (A : H →L[ℂ] H) (hA : comm A) (n : ℕ) (x : H) :
      ((K : H → H)^[n]) (A x) = A (((K : H → H)^[n]) x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' (K : H → H) n (A x),
        Function.iterate_succ_apply' (K : H → H) n x, ih]
      exact (hA _).symm

  let good (c : ℝ) (z : H) : Prop :=
    ∃ w : H, ‖w - u‖ < r ∧ ∀ n : ℕ,
      ‖((K : H → H)^[n]) w‖ ≤ c * ‖((K : H → H)^[n + 1]) z‖
  have hbound : ∃ m : ℕ, ∀ z : H, ‖z - u‖ < r → good m z := by
    by_contra h
    have bad (m : ℕ) : ∃ z : H, ‖z - u‖ < r ∧ ¬ good m z := by
      by_contra hh
      exact h ⟨m, fun z hz => Classical.byContradiction (fun hn => hh ⟨z, hz, hn⟩)⟩
    choose z hz hbad using bad
    obtain ⟨s, y, v, hs, hv, hy, hdom⟩ := hloc z hz
    obtain ⟨A, hA, hhit⟩ := decode (K v) (hnz v hv)
    have hconv : Tendsto (fun j => A (K (y j))) atTop (𝓝 (A (K v))) :=
      (A.continuous.tendsto _).comp ((K.continuous.tendsto _).comp hy)
    have hopen : IsOpen {w : H | ‖w - u‖ < r} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hnear : ∀ᶠ j in atTop, ‖A (K (y j)) - u‖ < r :=
      hconv.eventually (hopen.mem_nhds hhit)
    obtain ⟨m, hm⟩ := exists_nat_ge ‖A‖
    have hlarge : ∀ᶠ j : ℕ in atTop, m ≤ s j :=
      hs.tendsto_atTop.eventually (eventually_ge_atTop m)
    obtain ⟨j, hj, hmj⟩ := (hnear.and hlarge).exists
    have hc : ‖A‖ ≤ (s j : ℝ) := hm.trans (by exact_mod_cast hmj)
    apply hbad (s j)
    refine ⟨A (K (y j)), hj, fun n => ?_⟩
    rw [powers A hA n (K (y j)), ← Function.iterate_succ_apply (K : H → H) n (y j)]
    exact (A.le_opNorm _).trans
      (mul_le_mul hc (hdom j (n + 1)) (norm_nonneg _) (by positivity))

  obtain ⟨m, hm⟩ := hbound
  let c : ℝ := (m : ℝ) + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hmc : (m : ℝ) ≤ c := by dsimp [c]; linarith
  have run (k : ℕ) : ∃ w : H, ‖w - u‖ < r ∧ ∀ n : ℕ,
      ‖((K : H → H)^[n]) w‖ ≤ c ^ k * ‖((K : H → H)^[n + k]) u‖ := by
    induction k with
    | zero => exact ⟨u, by simpa using hr, fun n => by simp⟩
    | succ k ih =>
      obtain ⟨w, hw, hb⟩ := ih
      obtain ⟨w', hw', hb'⟩ := hm w hw
      refine ⟨w', hw', fun n => ?_⟩
      calc
        ‖((K : H → H)^[n]) w'‖
            ≤ (m : ℝ) * ‖((K : H → H)^[n + 1]) w‖ := hb' n
        _ ≤ c * (c ^ k * ‖((K : H → H)^[(n + 1) + k]) u‖) :=
          mul_le_mul hmc (hb (n + 1)) (norm_nonneg _) hc.le
        _ = c ^ (k + 1) * ‖((K : H → H)^[n + (k + 1)]) u‖ := by
          simp only [show (n + 1) + k = n + (k + 1) by omega, pow_succ', mul_assoc]
  obtain ⟨n, hn⟩ := hfast c hc
  obtain ⟨w, hw, hb⟩ := run n
  have hwsmall : ‖w‖ ≤ c ^ n * ‖((K : H → H)^[n]) u‖ := by simpa using hb 0
  have htri := norm_add_le (u - w) w
  rw [sub_add_cancel, norm_sub_rev u w] at htri
  linarith
```
