import Mathlib

namespace Problem

abbrev RealL2 := lp (fun _ : ℕ => ℝ) 2

def DoublingAtMost (S : Set RealL2) (bound : ℕ) : Prop :=
  ∀ x : S, ∀ r : ℝ, 0 < r →
    ∃ centers : Finset S, centers.card ≤ bound ∧
      ∀ y : S, dist y x < r → ∃ c ∈ centers, dist y c < r / 2

def IsDoubling (S : Set RealL2) : Prop :=
  ∃ bound : ℕ, DoublingAtMost S bound

def AdmitsBiLipschitzEmbedding (S : Set RealL2) (k : ℕ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k),
    ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ, 1 ≤ D ∧
      ∀ x y : S, a * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ D * a * dist x y

def P : Prop :=
  ∀ S : Set RealL2, IsDoubling S → ∃ k : ℕ, AdmitsBiLipschitzEmbedding S k


-- from e01/library/l01
theorem loop_tail_budget (a b : ℕ → ℝ) (n : ℕ) :
    (∀ i < n, 2 * a i + b (i + 1) ≤ b i) →
    2 * (∑ i ∈ Finset.range n, a i) + b n ≤ b 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    have prev := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have last := h n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    linarith

-- from e01/library/l02
theorem loop_first_split_budget (h u v t s z w : ℝ)
    (split : u + h ≤ v ∨ (u = v ∧
      ((t - u) + (s - u) ≤ |w - z| ∨
       (u + h - t) + (u + h - s) ≤ |w - z|))) :
    min (t - u) (u + h - t) + min (s - v) (v + h - s) ≤
      max |s - t| |w - z| := by
  rcases split with gap | ⟨huv, hs⟩
  · calc
      _ ≤ (u + h - t) + (s - v) :=
        add_le_add (min_le_right _ _) (min_le_left _ _)
      _ ≤ s - t := by linarith
      _ ≤ |s - t| := le_abs_self _
      _ ≤ _ := le_max_left _ _
  · subst v
    refine le_trans ?_ (le_max_right _ _)
    rcases hs with hs | hs
    · exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans hs
    · exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans hs

-- from e01/library/l03
theorem loop_planar_comparison {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (v e : E) (w z : F) (hv : ‖w‖ = ‖v‖)
    (horth : ‖v + e‖ ^ 2 = ‖v‖ ^ 2 + ‖e‖ ^ 2)
    (he : 2 * ‖e‖ ≤ ‖v‖) (hz : 2 * ‖z‖ ≤ ‖w‖) :
    ‖v + e‖ ^ 2 ≤ 5 * ‖w + z‖ ^ 2 ∧
      4 * ‖w + z‖ ^ 2 ≤ 9 * ‖v + e‖ ^ 2 := by
  have lower : ‖w‖ ≤ ‖w + z‖ + ‖z‖ := by
    simpa using norm_sub_le (w + z) z
  have upper := norm_add_le w z
  have hlow : ‖v‖ ≤ 2 * ‖w + z‖ := by linarith only [hv, hz, lower]
  have hupp : 2 * ‖w + z‖ ≤ 3 * ‖v‖ := by linarith only [hv, hz, upper]
  have he2 := mul_self_le_mul_self (by positivity : 0 ≤ 2 * ‖e‖) he
  have hl2 := mul_self_le_mul_self (norm_nonneg v) hlow
  have hu2 := mul_self_le_mul_self (by positivity : 0 ≤ 2 * ‖w + z‖) hupp
  constructor
  · nlinarith only [horth, he2, hl2]
  · nlinarith only [horth, hu2, sq_nonneg ‖e‖]

namespace ClusterGluing

open Filter Topology

theorem finite_away_geometric_clusters (C : ℕ → Set RealL2) (a : ℕ → RealL2)
    (hfin : ∀ i, (C i).Finite)
    (hrad : ∀ i, dist (a i) 0 = ((16 : ℝ) ^ i)⁻¹)
    (hsmall : ∀ i z, z ∈ C i → dist z (a i) ≤ ((16 : ℝ) ^ i)⁻¹ / 16)
    (r : ℝ) (hr : 0 < r) :
    ((({0} : Set RealL2) ∪ ⋃ i, C i) \ Metric.ball 0 r).Finite := by
  classical
  have hlim : Tendsto (fun i : ℕ => ((16 : ℝ) ^ i)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (16 : ℝ)⁻¹ by norm_num) (by norm_num))
  have he : ∀ᶠ i : ℕ in atTop, ((16 : ℝ) ^ i)⁻¹ < r / 2 :=
    hlim.eventually (gt_mem_nhds (half_pos hr))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  apply ((Finset.range N).finite_toSet.biUnion (fun i _ => hfin i)).subset
  rintro z ⟨hz, hout⟩
  rcases hz with hzero | hu
  · have hz0 : z = 0 := hzero
    subst z
    exact (hout (Metric.mem_ball_self hr)).elim
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    have hiN : i < N := by
      by_contra! h
      apply hout
      change dist z 0 < r
      have htri := dist_triangle z (a i) 0
      rw [hrad i] at htri
      linarith [hsmall i z hi, hN i h]
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hiN, hi⟩

theorem compact_of_finite_away (S : Set RealL2) (h0 : 0 ∈ S)
    (hfin : ∀ r : ℝ, 0 < r → (S \ Metric.ball 0 r).Finite) : IsCompact S := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U hopen hcover
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover h0)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hopen j) 0 hj
  have hrest : S \ Metric.ball 0 r ⊆ ⋃ i, U i := fun _ hz => hcover hz.1
  obtain ⟨I, hI⟩ := (hfin r hr).isCompact.elim_finite_subcover U hopen hrest
  refine ⟨insert j I, ?_⟩
  intro z hz
  by_cases hb : z ∈ Metric.ball 0 r
  · exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_insert_self _ _, hball hb⟩
  · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hI ⟨hz, hb⟩)
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hzi⟩

end ClusterGluing



end Problem
