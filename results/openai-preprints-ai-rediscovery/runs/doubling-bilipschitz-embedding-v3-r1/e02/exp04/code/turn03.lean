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


-- from e01/library/l00
theorem fork_gram_certificate (a b c u v w : ℝ)
    (ha : 32 ≤ a) (ha' : a ≤ (101 / 100 : ℝ)^2 * 32)
    (hb : 32 ≤ b) (hb' : b ≤ (101 / 100 : ℝ)^2 * 32)
    (hc : 9 ≤ c) (hc' : c ≤ (101 / 100 : ℝ)^2 * 9)
    (hu : 64 ≤ a + b - 2*u) (hu' : a + b - 2*u ≤ (101 / 100 : ℝ)^2 * 64)
    (hv : 9 ≤ a + c - 2*v) (hv' : a + c - 2*v ≤ (101 / 100 : ℝ)^2 * 9)
    (hw : 41 ≤ b + c - 2*w) (hw' : b + c - 2*w ≤ (101 / 100 : ℝ)^2 * 41) :
    |u| < 1 ∧ |w| < 1 ∧ |v| < 33/2 ∧
      623/4 ≤ a*b*c + 2*u*v*w - a*w^2 - b*v^2 - c*u^2 := by
  have U : |u| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have V : |v| < 33/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have W : |w| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨U, W, V, ?_⟩
  have term {x q s t : ℝ} (hx : x ≤ s) (hs : 0 ≤ s) (hq : |q| ≤ t) :
      x*q^2 ≤ s*t^2 := by
    apply mul_le_mul hx _ (sq_nonneg q) hs
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg q) hq 2
  have A := term (show a ≤ 33 by linarith) (by norm_num) W.le
  have B := term (show b ≤ 33 by linarith) (by norm_num) V.le
  have C := term (show c ≤ 10 by linarith) (by norm_num) U.le
  have M : |u*v*w| ≤ 1*(33/2)*1 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul U.le V.le (abs_nonneg v) (by norm_num))
      W.le (abs_nonneg w) (by norm_num)
  have L : (32:ℝ)*32*9 ≤ a*b*c :=
    mul_le_mul (mul_le_mul ha hb (by norm_num) (by linarith)) hc
      (by norm_num) (mul_nonneg (by linarith) (by linarith))
  nlinarith only [A, B, C, M, L, neg_abs_le (u*v*w)]

-- from e01/library/l01
def forkAmp (q : Fin 4) (h s : ℝ) : ℝ :=
  if q.val = 1 then s else if q.val = 2 then h - s else 0

theorem fork_margin_contract (q : Fin 4) (h s : ℝ) (hs : 0 ≤ s) (ht : s ≤ h) :
    2 * forkAmp q h s + min s (h - s) ≤
      min ((q.val : ℝ) * h + s) ((4 - (q.val : ℝ)) * h - s) := by
  have aux (m : ℝ) (L : m ≤ s) (R : m ≤ h - s) :
      2 * forkAmp q h s + m ≤
        min ((q.val : ℝ) * h + s) ((4 - (q.val : ℝ)) * h - s) := by
    apply le_min <;> fin_cases q <;> norm_num [forkAmp] <;> linarith only [L, R, hs, ht]
  exact aux _ (min_le_left ..) (min_le_right ..)

theorem fork_separate_signs (q : Fin 4) (h s t : ℝ)
    (hq : q.val = 1 ∨ q.val = 2) :
    min s (h-s) + min t (h-t) ≤ forkAmp q h s + forkAmp q h t := by
  rcases hq with hi | hi
  · simpa [forkAmp, hi] using add_le_add (min_le_left s (h-s)) (min_le_left t (h-t))
  · simpa [forkAmp, hi] using add_le_add (min_le_right s (h-s)) (min_le_right t (h-t))

-- from e01/library/l02
theorem fork_tail_telescope (A m : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, 2 * A i + m (i+1) ≤ m i) :
    2 * (∑ i ∈ Finset.range n, A i) + m n ≤ m 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have last := step n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    linarith

-- from e01/library/l03
theorem fork_separate_quarters (i j : Fin 4) (h s t : ℝ) (hh : 0 ≤ h)
    (hij : i.val < j.val) :
    min s (h-s) + min t (h-t) ≤
      ((j.val : ℝ)*h+t) - ((i.val : ℝ)*h+s) := by
  have hidx : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have gap := mul_le_mul_of_nonneg_right hidx hh
  linarith [min_le_right s (h-s), min_le_left t (h-t)]

-- from e01/library/l04
theorem fork_fold_pythagoras (u v r t z : ℝ) (hu : u^2 + v^2 = 1) :
    (r*t*u-z*v)^2 + (r*t*v+z*u)^2 = (r*t)^2+z^2 := by
  linear_combination ((r*t)^2+z^2) * hu

-- from e01/library/l05
theorem fork_perturb_half {X : Type*} [PseudoMetricSpace X] (x y p q : X)
    (ht : dist x p + dist y q ≤ dist p q / 2) :
    dist p q / 2 ≤ dist x y ∧ dist x y ≤ 3 * dist p q / 2 := by
  have a := dist_triangle p x q
  have b := dist_triangle x y q
  have c := dist_triangle x p y
  have d := dist_triangle p q y
  rw [dist_comm p x] at a
  rw [dist_comm q y] at d
  constructor <;> linarith

theorem fork_fold_comparison {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x₁ x₂ p₁ p₂ : X) (y₁ y₂ q₁ q₂ : Y)
    (heq : dist p₁ p₂ = dist q₁ q₂)
    (hx : dist x₁ p₁ + dist x₂ p₂ ≤ dist p₁ p₂ / 2)
    (hy : dist y₁ q₁ + dist y₂ q₂ ≤ dist q₁ q₂ / 2) :
    dist x₁ x₂ / 3 ≤ dist y₁ y₂ ∧ dist y₁ y₂ ≤ 3 * dist x₁ x₂ := by
  obtain ⟨L, U⟩ := fork_perturb_half _ _ _ _ hx
  obtain ⟨L', U'⟩ := fork_perturb_half _ _ _ _ hy
  constructor <;> linarith

theorem inverse_snow_round_path {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E) (v : ℕ → E) (t : ℕ → ℝ) (n : ℕ) (e δ : ℝ)
    (hδ : 0 ≤ δ) (h0 : t 0 = 0) (hn : t n = 1)
    (hclose : ∀ i ≤ n, ‖v i - t i • w‖ ≤ e)
    (hstep : ∀ i < n, ‖v (i+1) - v i‖ ≤ δ)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ i ≤ n, ‖v i - s • w‖ ≤ e + δ / 2 := by
  rcases eq_or_lt_of_le hs with he | hspos
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have H := hclose 0 (Nat.zero_le n)
    rw [h0, he] at H
    linarith
  have bracket (j : ℕ) (hj : s ≤ t j) :
      ∃ i < j, t i < s ∧ s ≤ t (i+1) := by
    induction j with
    | zero => rw [h0] at hj; linarith
    | succ j ih =>
      by_cases h : s ≤ t j
      · obtain ⟨i, hi, hL, hR⟩ := ih h
        exact ⟨i, Nat.lt_succ_of_lt hi, hL, hR⟩
      · exact ⟨j, Nat.lt_succ_self j, lt_of_not_ge h, hj⟩
  obtain ⟨i, hi, hL, hR⟩ := bracket n (by rwa [hn])
  let a := (s - t i) / (t (i+1) - t i)
  have hden : 0 < t (i+1) - t i := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
  have ha' : a ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha'
  have mix : (1-a)*t i + a*t (i+1) = s := calc
    _ = t i + a*(t (i+1) - t i) := by ring
    _ = s := by dsimp [a]; rw [div_mul_cancel₀ _ hden.ne']; ring
  let z := (1-a) • v i + a • v (i+1)
  have hz : ‖z - s • w‖ ≤ e := calc
    _ = ‖(1-a) • (v i - t i • w) + a • (v (i+1) - t (i+1) • w)‖ := by
      rw [← mix]
      congr 1
      dsimp [z]
      module
    _ ≤ (1-a)*e + a*e := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hb, abs_of_nonneg ha]
      exact add_le_add (mul_le_mul_of_nonneg_left (hclose i hi.le) hb)
        (mul_le_mul_of_nonneg_left (hclose (i+1) hi) ha)
    _ = e := by ring
  have reach (k : ℕ) (hk : k ≤ n) (h : ‖v k - z‖ ≤ δ/2) :
      ∃ j ≤ n, ‖v j - s • w‖ ≤ e + δ/2 := by
    refine ⟨k, hk, ?_⟩
    have H := dist_triangle (v k) z (s • w)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at H
    linarith
  by_cases h : a ≤ 1/2
  · apply reach i hi.le
    have iden : v i - z = a • (v i - v (i+1)) := by dsimp [z]; module
    rw [iden, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, norm_sub_rev (v i)]
    linarith only [mul_le_mul h (hstep i hi) (norm_nonneg _) (by norm_num)]
  · apply reach (i+1) hi
    have iden : v (i+1) - z = (1-a) • (v (i+1) - v i) := by dsimp [z]; module
    rw [iden, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    have hb' : 1-a ≤ 1/2 := by linarith
    linarith only [mul_le_mul hb' (hstep i hi) (norm_nonneg _) (by norm_num)]



end Problem
