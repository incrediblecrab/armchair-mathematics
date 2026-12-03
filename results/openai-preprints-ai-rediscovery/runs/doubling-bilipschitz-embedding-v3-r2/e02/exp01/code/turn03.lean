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

def AtDistortion (F : Set RealL2) (n : ℕ) (D : ℝ) : Prop :=
  ∃ f : F → EuclideanSpace ℝ (Fin n), ∀ x y : F,
    dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * dist x y

theorem euclidean_pad {k n : ℕ} (h : k ≤ n) :
    ∃ p : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n), Isometry p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  let p (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + m)) :=
    WithLp.toLp 2 (Fin.addCases (fun i : Fin k => x i) (fun _ : Fin m => (0 : ℝ)))
  refine ⟨p, Isometry.of_dist_eq (fun x y => ?_)⟩
  simp only [EuclideanSpace.dist_eq]
  rw [Fin.sum_univ_add]
  simp [p]

theorem normalized_restriction {F S : Set RealL2} {k n : ℕ} (hkn : k ≤ n)
    (g : F → S) {s : ℝ} (hs : 0 < s) (hg : ∀ x y, dist (g x) (g y) = s * dist x y)
    (f : S → EuclideanSpace ℝ (Fin k)) {a D E : ℝ} (ha : 0 < a) (hDE : D ≤ E)
    (hf : ∀ x y, a * dist x y ≤ dist (f x) (f y) ∧
                  dist (f x) (f y) ≤ D * a * dist x y) :
    AtDistortion F n E := by
  obtain ⟨p, hp⟩ := euclidean_pad hkn
  let c := (a * s)⁻¹
  have hpos := mul_pos ha hs
  have hc : 0 < c := inv_pos.mpr hpos
  refine ⟨fun x => c • p (f (g x)), ?_⟩
  intro x y
  have scale (u v : EuclideanSpace ℝ (Fin n)) :
      dist (c • u) (c • v) = c * dist u v := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  rw [scale, hp.dist_eq]
  obtain ⟨hlo, hup⟩ := hf (g x) (g y)
  rw [hg] at hlo hup
  dsimp only [c]
  rw [← div_eq_inv_mul]
  constructor
  · apply (le_div_iff₀ hpos).mpr
    linarith only [hlo]
  · apply (div_le_iff₀ hpos).mpr
    calc
      _ ≤ D * dist x y * (a * s) := by linarith only [hup]
      _ ≤ E * dist x y * (a * s) := by gcongr

end ClusterGluing



end Problem
