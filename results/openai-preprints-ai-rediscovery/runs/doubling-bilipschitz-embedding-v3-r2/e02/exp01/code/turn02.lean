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

theorem doubling_of_surjective_similarity (F C : Set RealL2) (b : ℕ)
    (g : F → C) (hg : Function.Surjective g) (s : ℝ) (hs : 0 < s)
    (hscale : ∀ x y, dist (g x) (g y) = s * dist x y)
    (hF : DoublingAtMost F b) : DoublingAtMost C b := by
  classical
  intro x r hr
  obtain ⟨u, rfl⟩ := hg x
  obtain ⟨A, hcard, hcover⟩ := hF u (r / s) (div_pos hr hs)
  refine ⟨A.image g, Finset.card_image_le.trans hcard, ?_⟩
  intro y hy
  obtain ⟨v, rfl⟩ := hg y
  rw [hscale] at hy
  have hv : dist v u < r / s := (lt_div_iff₀ hs).mpr (by linarith only [hy])
  obtain ⟨c, hc, hvc⟩ := hcover v hv
  refine ⟨g c, Finset.mem_image_of_mem _ hc, ?_⟩
  rw [hscale]
  have h := mul_lt_mul_of_pos_left hvc hs
  calc
    s * dist v c < s * (r / s / 2) := h
    _ = r / 2 := by field_simp [ne_of_gt hs]

theorem fit_cluster (F : Set RealL2) (hfin : F.Finite) (hne : F.Nonempty)
    (a : RealL2) (t : ℝ) (ht : 0 < t) :
    ∃ (C : Set RealL2) (s : ℝ) (g : F → C),
      C.Finite ∧ 0 < s ∧ Function.Surjective g ∧
      (∀ x y, dist (g x) (g y) = s * dist x y) ∧
      a ∈ C ∧ ∀ z ∈ C, dist z a ≤ t / 16 := by
  classical
  obtain ⟨p, hp⟩ := hne
  obtain ⟨R, hR⟩ := hfin.isBounded.exists_norm_le
  let B := max R 0 + ‖p‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hdiam (x : RealL2) (hx : x ∈ F) : dist x p ≤ B := by
    rw [dist_eq_norm]
    have h := norm_sub_le x p
    dsimp [B]
    linarith [hR x hx, le_max_left R 0]
  let s := (t / 16) / B
  have hs : 0 < s := div_pos (by linarith) hB
  let φ (x : RealL2) := a + s • (x - p)
  have hbase : φ p = a := by simp [φ]
  have hφ (x y : RealL2) : dist (φ x) (φ y) = s * dist x y := by
    have heq : φ x - φ y = s • (x - y) := by
      dsimp [φ]
      rw [add_sub_add_left_eq_sub, ← smul_sub]
      congr 1 <;> abel
    simp only [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  let C := φ '' F
  let g (x : F) : C := ⟨φ x.val, ⟨x.val, x.property, rfl⟩⟩
  refine ⟨C, s, g, hfin.image φ, hs, ?_, ?_, ⟨p, hp, hbase⟩, ?_⟩
  · intro z
    obtain ⟨x, hx, h⟩ := z.property
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  · intro x y
    exact hφ x.val y.val
  · rintro z ⟨x, hx, rfl⟩
    calc
      dist (φ x) a = s * dist x p := by rw [← hbase, hφ]
      _ ≤ s * B := mul_le_mul_of_nonneg_left (hdiam x hx) hs.le
      _ = t / 16 := div_mul_cancel₀ _ (ne_of_gt hB)

end ClusterGluing



end Problem
