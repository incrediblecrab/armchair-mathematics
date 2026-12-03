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

noncomputable def annParam (r : ℝ) : ℝ := Real.log r / Real.log 2

def annHat (j t : ℝ) : ℝ := max 0 (1 - |t - j|)

theorem annHat_lip (j s t : ℝ) :
    |annHat j s - annHat j t| ≤ |s - t| := by
  have h₁ := abs_add_le (s - t) (t - j)
  have h₂ := abs_add_le (t - s) (s - j)
  rw [show s - t + (t - j) = s - j by ring] at h₁
  rw [show t - s + (s - j) = t - j by ring, abs_sub_comm t s] at h₂
  unfold annHat
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (s - t)]

theorem annParam_change {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    r * |annParam R - annParam r| ≤ 2 * (R - r) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hi := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at hi
  have hh : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith
  have hR := lt_of_lt_of_le hr hrR
  have hlog := Real.log_le_sub_one_of_pos (div_pos hR hr)
  rw [Real.log_div hR.ne' hr.ne'] at hlog
  have hm := div_le_div_of_nonneg_right (Real.log_le_log hr hrR) hl.le
  unfold annParam
  rw [abs_of_nonneg (sub_nonneg.mpr hm), ← sub_div, ← mul_div_assoc,
      div_le_iff₀ hl]
  calc
    r * (Real.log R - Real.log r) ≤ r * (R / r - 1) :=
      mul_le_mul_of_nonneg_left hlog hr.le
    _ = R - r := by field_simp
    _ ≤ 2 * (R - r) * Real.log 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hrR) (sub_nonneg.mpr hh)]

theorem annWeight_change {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (j : ℝ) :
    r * |annHat j (annParam R) - annHat j (annParam r)| ≤ 2 * (R - r) :=
  (mul_le_mul_of_nonneg_left (annHat_lip j _ _) hr.le).trans (annParam_change hr hrR)

theorem annNetLower {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (ε : ℝ) (x y p q : X)
    (hx : dist x p ≤ ε) (hy : dist y q ≤ ε)
    (hf : ∀ u v, dist (f u) (f v) ≤ dist u v)
    (hpq : dist p q / 2 ≤ dist (f p) (f q)) :
    dist x y / 2 - 3 * ε ≤ dist (f x) (f y) := by
  have h := dist_triangle x p y
  have h' := dist_triangle p q y
  have g := dist_triangle (f p) (f x) (f q)
  have g' := dist_triangle (f x) (f y) (f q)
  rw [dist_comm q y] at h'
  rw [dist_comm (f p) (f x)] at g
  linarith [hf x p, hf y q]

theorem annHat_switch {i j s t : ℝ} (hij : 2 ≤ |i-j|)
    (hs : 0 < annHat i s) (ht : 0 < annHat j t) :
    annHat i s + annHat j t ≤ |s-t| := by
  have a : 0 < 1 - |s-i| := (lt_max_iff.mp hs).resolve_left (lt_irrefl _)
  have b : 0 < 1 - |t-j| := (lt_max_iff.mp ht).resolve_left (lt_irrefl _)
  have h₁ := abs_add_le (i-s) (s-t)
  have h₂ := abs_add_le (i-t) (t-j)
  rw [show i-s+(s-t) = i-t by ring, abs_sub_comm i s] at h₁
  rw [show i-t+(t-j) = i-j by ring] at h₂
  simp only [annHat, max_eq_right a.le, max_eq_right b.le]
  linarith

theorem annWeighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (w z : ℝ) (hw : 0 ≤ w) :
    w * dist u v - |w-z| * ‖v‖ ≤ dist (w • u) (z • v) ∧
    dist (w • u) (z • v) ≤ w * dist u v + |w-z| * ‖v‖ := by
  have h₁ : dist (w • u) (w • v) = w * dist u v := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
  have h₂ : dist (w • v) (z • v) = |w-z| * ‖v‖ := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have lo := dist_triangle (w • u) (z • v) (w • v)
  have hi := dist_triangle (w • u) (w • v) (z • v)
  rw [dist_comm (z • v) (w • v), h₁, h₂] at lo
  rw [h₁, h₂] at hi
  exact ⟨by linarith, hi⟩

theorem annWeightedChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hv : ‖v‖ ≤ r) (j : ℝ) :
    annHat j (annParam R) * dist u v - 2*(R-r) ≤
      dist (annHat j (annParam R) • u) (annHat j (annParam r) • v) ∧
    dist (annHat j (annParam R) • u) (annHat j (annParam r) • v) ≤
      dist u v + 2*(R-r) := by
  have w₀ : 0 ≤ annHat j (annParam R) := le_max_left .. 
  have w₁ : annHat j (annParam R) ≤ 1 :=
    max_le (by norm_num) (by linarith [abs_nonneg (annParam R - j)])
  obtain ⟨h₁,h₂⟩ := annWeighted u v _ (annHat j (annParam r)) w₀
  have err := mul_le_mul_of_nonneg_left hv
    (abs_nonneg (annHat j (annParam R) - annHat j (annParam r)))
  rw [mul_comm _ r] at err
  have h := err.trans (annWeight_change hr hrR j)
  have h' := mul_le_mul_of_nonneg_right w₁ (dist_nonneg (x := u) (y := v))
  constructor <;> linarith

theorem annProtectedBlock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {r R d ε j : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hv : ‖v‖ ≤ r)
    (hδ : R-r ≤ d/100) (hε : ε ≤ d/128)
    (hn : d/2 - 3*ε ≤ dist u v) (hw : 1/2 ≤ annHat j (annParam R)) :
    d/100 ≤ dist (annHat j (annParam R) • u) (annHat j (annParam r) • v) := by
  have h := (annWeightedChart u v hr hrR hv j).1
  have h' := mul_le_mul_of_nonneg_right hw (dist_nonneg (x := u) (y := v))
  linarith



end Problem
