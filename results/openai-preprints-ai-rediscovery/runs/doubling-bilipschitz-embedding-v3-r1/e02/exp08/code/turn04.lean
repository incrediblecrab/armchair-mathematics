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

noncomputable def parallelDisk_scale (n : ℕ) : ℝ := 4 / (2 : ℝ) ^ n

theorem parallelDisk_scale_pos (n : ℕ) : 0 < parallelDisk_scale n := by
  unfold parallelDisk_scale
  positivity

theorem parallelDisk_half (n : ℕ) :
    parallelDisk_scale (n+1) = parallelDisk_scale n / 2 := by
  simp only [parallelDisk_scale, pow_succ, div_div]

theorem parallelDisk_scale_anti : Antitone parallelDisk_scale := by
  apply antitone_nat_of_succ_le
  intro n
  rw [parallelDisk_half]
  linarith [parallelDisk_scale_pos n]

theorem parallelDisk_scale_small (d : ℝ) (hd : 0 < d) :
    ∃ n, parallelDisk_scale n ≤ d := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / d)
  have hp (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [show 0 ≤ (k : ℝ) by positivity]
  refine ⟨n, (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).2 ?_⟩
  have h := (div_lt_iff₀ hd).mp hn
  calc
    4 ≤ (n : ℝ) * d := h.le
    _ ≤ (2 : ℝ)^n * d := mul_le_mul_of_nonneg_right (by linarith [hp n]) hd.le
    _ = _ := mul_comm ..

theorem parallelDisk_nearby {X : Type*} [MetricSpace X]
    (j : X → ℕ)
    (hcov : ∀ n (x : X), ∃ y, j y ≤ n ∧ dist x y < parallelDisk_scale n)
    (t : ℝ) (ht : 0 < t) (ht4 : t ≤ 4) (x : X) :
    ∃ y : X, t / 2 ≤ parallelDisk_scale (j y) ∧ dist y x < t := by
  classical
  have H := parallelDisk_scale_small t ht
  let n := Nat.find H
  have hn : parallelDisk_scale n ≤ t := Nat.find_spec H
  have hlo : t / 2 ≤ parallelDisk_scale n := by
    cases he : n with
    | zero =>
      change t / 2 ≤ 4 / (2 : ℝ)^0
      rw [pow_zero, div_one]
      linarith
    | succ k =>
      have hkn : k < Nat.find H := by change k < n; omega
      have hk : ¬ parallelDisk_scale k ≤ t := Nat.find_min H hkn
      rw [parallelDisk_half]
      linarith [lt_of_not_ge hk]
  obtain ⟨y, hj, hy⟩ := hcov n x
  refine ⟨y, hlo.trans (parallelDisk_scale_anti hj), ?_⟩
  rw [dist_comm]
  exact hy.trans_le hn

theorem parallelDisk_inset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) {R t : ℝ} (ht : 0 < t) (htR : t ≤ R) (hv : ‖v‖ ≤ R) :
    ∃ w : V, dist w v ≤ t ∧ ∀ u : V, dist u w ≤ t → ‖u‖ ≤ R := by
  have hR : 0 < R := lt_of_lt_of_le ht htR
  let s := t / R
  have hs : 0 ≤ s := div_nonneg ht.le hR.le
  have hs1 : s ≤ 1 := (div_le_one hR).2 htR
  have hmul : s * R = t := div_mul_cancel₀ t hR.ne'
  refine ⟨(1-s) • v, ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm]
    have he : v - (1-s) • v = s • v := by rw [sub_smul, one_smul]; abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left hv hs).trans hmul.le
  · intro u hu
    have h := dist_triangle u ((1-s) • v) (0 : V)
    simp only [dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hs1)] at h
    have h' := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hs1)
    nlinarith only [h, hu, h', hmul]

theorem parallelDisk_ball {X V : Type*} [MetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : X → ℕ)
    (hcov : ∀ n (x : X), ∃ y, j y ≤ n ∧ dist x y < parallelDisk_scale n)
    (x : X) (v : V) (hv : ‖v‖ ≤ parallelDisk_scale (j x))
    (r : ℝ) (hr : 0 < r) (hr16 : r ≤ 16) :
    ∃ (y : X) (w : V), ∀ u : V, dist u w ≤ r/8 →
      ‖u‖ ≤ parallelDisk_scale (j y) ∧ dist y x + dist u v < r := by
  by_cases h : r/8 ≤ parallelDisk_scale (j x)
  · obtain ⟨w, hw, hin⟩ := parallelDisk_inset v (by linarith : 0 < r/8) h hv
    refine ⟨x, w, fun u hu => ⟨hin u hu, ?_⟩⟩
    rw [dist_self, zero_add]
    linarith [dist_triangle u w v]
  · obtain ⟨y, hy, hxy⟩ :=
      parallelDisk_nearby j hcov (r/4) (by linarith) (by linarith) x
    refine ⟨y, 0, ?_⟩
    intro u hu
    have hn : ‖u‖ ≤ r/8 := by simpa using hu
    constructor
    · linarith only [hn, hy]
    · have htri := dist_triangle u (0 : V) v
      simp only [dist_zero_right, dist_zero_left] at htri
      linarith



end Problem
