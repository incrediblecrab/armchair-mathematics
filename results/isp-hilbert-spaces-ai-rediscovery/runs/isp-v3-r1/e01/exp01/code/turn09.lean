import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


namespace MovingGram

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

noncomputable def probeMap (U : ℕ → H →L[ℂ] H) (x : H) (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] H :=
  ∑ i : Fin n, (EuclideanSpace.proj i).smulRight (U (i : ℕ) x)

private theorem probeMap_apply (U : ℕ → H →L[ℂ] H) (x : H) (n : ℕ)
    (a : EuclideanSpace ℂ (Fin n)) :
    probeMap U x n a = ∑ i : Fin n, a i • U (i : ℕ) x := by
  simp [probeMap, ContinuousLinearMap.smulRight_apply]

private theorem cost (B : K →L[ℂ] H) (ε : ℝ) (hε : 0 ≤ ε) (e z : H)
    (hz : e = B (ContinuousLinearMap.adjoint B z) + (ε : ℂ) • z) (h : K) :
    ‖e - B (ContinuousLinearMap.adjoint B z + h)‖ ^ 2 +
        ε * ‖ContinuousLinearMap.adjoint B z + h‖ ^ 2 =
      ε * (inner ℂ z e).re + ‖B h‖ ^ 2 + ε * ‖h‖ ^ 2 := by
  let b := ContinuousLinearMap.adjoint B z
  have hz' : e = B b + (ε : ℂ) • z := hz
  have hzb (k : K) : inner ℂ z (B k) = inner ℂ b k :=
    (ContinuousLinearMap.adjoint_inner_left B k z).symm
  have hres : e - B (b + h) = (ε : ℂ) • z - B h := by
    rw [hz', map_add]
    abel
  change ‖e - B (b + h)‖ ^ 2 + ε * ‖b + h‖ ^ 2 =
    ε * (inner ℂ z e).re + ‖B h‖ ^ 2 + ε * ‖h‖ ^ 2
  rw [hres, norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), hz',
    inner_add_right, inner_smul_right, inner_smul_left, hzb h, hzb b,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_smul]
  simp [pow_two, Complex.mul_re, Real.norm_eq_abs, abs_of_nonneg hε]
  ring

private theorem fit_bound (B : K →L[ℂ] H) (ε : ℝ) (hε : 0 ≤ ε) (e z : H)
    (hz : e = B (ContinuousLinearMap.adjoint B z) + (ε : ℂ) • z) (a : K) :
    ε * (inner ℂ z e).re ≤ ‖e - B a‖ ^ 2 + ε * ‖a‖ ^ 2 := by
  let b := ContinuousLinearMap.adjoint B z
  have ha := cost B ε hε e z hz (a - b)
  change ‖e - B (b + (a - b))‖ ^ 2 + ε * ‖b + (a - b)‖ ^ 2 =
    ε * (inner ℂ z e).re + ‖B (a - b)‖ ^ 2 + ε * ‖a - b‖ ^ 2 at ha
  rw [show b + (a - b) = a by abel] at ha
  linarith [sq_nonneg ‖B (a - b)‖, mul_nonneg hε (sq_nonneg ‖a - b‖)]

private theorem sum_prefix {G : Type*} [AddCommMonoid G] (c : ℕ →₀ ℂ)
    (f : ℕ → ℂ → G) (hf : ∀ i, f i 0 = 0) {n : ℕ}
    (hn : c.support ⊆ Finset.range n) :
    (∑ i : Fin n, f (i : ℕ) (c (i : ℕ))) = c.sum f := by
  classical
  calc
    _ = ∑ i ∈ Finset.range n, f i (c i) := Fin.sum_univ_eq_sum_range _ _
    _ = ∑ i ∈ c.support, f i (c i) := by
      symm
      apply Finset.sum_subset hn
      intro i _ hnot
      have hci : c i = 0 := by simpa using hnot
      rw [hci, hf]
    _ = _ := rfl

/-- A positive finite-prefix readout can survive moving probes if the probes
have a norm limit. The limit then has a genuine gap of at least `r`. -/
theorem moving_probe_gap (U : ℕ → H →L[ℂ] H) (e x : H) (xs : ℕ → H)
    (hx : Filter.Tendsto xs Filter.atTop (nhds x)) (N : ℕ → ℕ)
    (hN : Filter.Tendsto N Filter.atTop Filter.atTop) (eps : ℕ → ℝ)
    (hpos : ∀ n, 0 ≤ eps n) (heps : Filter.Tendsto eps Filter.atTop (nhds 0))
    (z : ℕ → H)
    (hz : ∀ n, e = probeMap U (xs n) (N n)
      (ContinuousLinearMap.adjoint (probeMap U (xs n) (N n)) (z n)) +
      (eps n : ℂ) • z n)
    (r : ℝ) (hfreq : ∃ᶠ n in Filter.atTop, r ^ 2 ≤ eps n * (inner ℂ (z n) e).re) :
    r ≤ Metric.infDist e (Submodule.span ℂ (Set.range fun k => U k x) : Set H) := by
  classical
  by_contra! h
  let V := Submodule.span ℂ (Set.range fun k => U k x)
  obtain ⟨y, hy, hdy⟩ := (Metric.infDist_lt_iff (s := (V : Set H)) ⟨0, V.zero_mem⟩).mp h
  have hm : y ∈ (Finsupp.linearCombination ℂ (fun k => U k x)).range := by
    rw [Finsupp.range_linearCombination]
    exact hy
  obtain ⟨c, hc⟩ := hm
  rw [Finsupp.linearCombination_apply] at hc
  let Q : H →L[ℂ] H := c.sum (fun k a => a • U k)
  have hQ (w : H) : Q w = c.sum (fun k a => a • U k w) := by
    simp [Q, Finsupp.sum]
  have hQx : Q x = y := (hQ x).trans hc
  have hres : ‖e - y‖ ^ 2 < r ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (dist_nonneg.trans hdy.le)).2
      (by simpa only [dist_eq_norm] using hdy)
  let p : ℝ := c.sum (fun _ a => ‖a‖ ^ 2)
  have ht : Filter.Tendsto (fun n => ‖e - Q (xs n)‖ ^ 2 + eps n * p)
      Filter.atTop (nhds (‖e - Q x‖ ^ 2 + 0 * p)) :=
    ((tendsto_const_nhds.sub ((Q.continuous.tendsto x).comp hx)).norm.pow 2).add
      (heps.mul tendsto_const_nhds)
  have hlt := (tendsto_order.1 ht).2 (r ^ 2) (by simpa only [hQx, zero_mul, add_zero] using hres)
  have hnlarge : ∀ᶠ n in Filter.atTop, c.support.sup id + 1 ≤ N n :=
    hN.eventually (Filter.eventually_ge_atTop _)
  apply hfreq
  filter_upwards [hnlarge, hlt] with n hn hcost
  have hsub : c.support ⊆ Finset.range (N n) := by
    intro i hi
    have hi' : i ≤ c.support.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_range.mpr (by omega)
  let t : EuclideanSpace ℂ (Fin (N n)) := WithLp.toLp 2 fun i : Fin (N n) => c (i : ℕ)
  have h1 : probeMap U (xs n) (N n) t = Q (xs n) := by
    rw [probeMap_apply, hQ]
    exact sum_prefix c (fun i a => a • U i (xs n)) (fun _ => zero_smul _ _) hsub
  have h2 : ‖t‖ ^ 2 = p := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_prefix c (fun _ a => ‖a‖ ^ 2) (by simp) hsub
  have hu := fit_bound _ _ (hpos n) _ _ (hz n) t
  rw [h1, h2] at hu
  exact not_le.mpr (hu.trans_lt hcost)

end MovingGram



end Problem
