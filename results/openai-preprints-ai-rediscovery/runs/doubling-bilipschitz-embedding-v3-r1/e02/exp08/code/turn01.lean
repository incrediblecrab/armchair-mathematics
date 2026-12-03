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

theorem parallelDisk_pack {S : Set RealL2} {b : ℕ}
    (hd : DoublingAtMost S b) (δ : ℝ) (n : ℕ) :
    ∀ (r : ℝ), 0 < r → 2 * r ≤ (2 : ℝ) ^ n * δ →
    ∀ (x : S) (A : Finset S),
      (∀ u ∈ A, dist u x < r) →
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → δ ≤ dist u v) →
      A.card ≤ b ^ n := by
  classical
  induction n with
  | zero =>
    intro r hr hs x A hball hsep
    simp only [pow_zero, one_mul] at hs
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra hne
    have ht := dist_triangle u x v
    rw [dist_comm x v] at ht
    linarith [hsep u hu v hv hne, hball u hu, hball v hv]
  | succ n ih =>
    intro r hr hs x A hball hsep
    obtain ⟨C, hcard, hcover⟩ := hd x r hr
    let F (c : S) := A.filter (fun u => dist u c < r / 2)
    have hsub : A ⊆ C.biUnion F := by
      intro u hu
      obtain ⟨c, hc, huc⟩ := hcover u (hball u hu)
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hu, huc⟩⟩
    have hs' : 2 * (r / 2) ≤ (2 : ℝ) ^ n * δ := by
      rw [pow_succ] at hs
      nlinarith only [hs]
    have hF (c : S) : (F c).card ≤ b ^ n := by
      apply ih (r / 2) (by linarith) hs' c (F c)
      · intro u hu
        exact (Finset.mem_filter.mp hu).2
      · intro u hu v hv hne
        exact hsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hne
    calc
      A.card ≤ (C.biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ C, (F c).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, b ^ n := Finset.sum_le_sum fun c _ => hF c
      _ = C.card * b ^ n := by simp
      _ ≤ b * b ^ n := Nat.mul_le_mul_right _ hcard
      _ = b ^ (n + 1) := by rw [pow_succ, mul_comm]

theorem parallelDisk_smallMass (b q N : ℕ) (hb : 2 * b ≤ 2 ^ q)
    (r : ℝ) (hr : 0 ≤ r) :
    (∑ i ∈ Finset.range N,
      (b : ℝ) ^ (i + 2) * (r / (2 : ℝ) ^ (i + 1)) ^ q) ≤
      (b : ℝ) * r ^ q := by
  have hb' : (2 : ℝ) * b ≤ (2 : ℝ) ^ q := by exact_mod_cast hb
  have hratio : (b : ℝ) / (2 : ℝ) ^ q ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ q)).2 (by linarith)
  have heq (j : ℕ) :
      (b : ℝ) ^ (j + 1) * (r / (2 : ℝ) ^ j) ^ q =
        ((b : ℝ) * r ^ q) * ((b : ℝ) / (2 : ℝ) ^ q) ^ j := by
    rw [pow_succ, div_pow, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j q]
    ring
  have hg (n : ℕ) :
      (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1)) + (1 / 2 : ℝ) ^ n = 1 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [pow_succ (1 / 2 : ℝ) n]
  have hm : 0 ≤ (b : ℝ) * r ^ q := by positivity
  calc
    _ ≤ ∑ i ∈ Finset.range N, ((b : ℝ) * r ^ q) * (1 / 2 : ℝ) ^ (i + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [heq (i + 1)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hratio (i + 1)) hm
    _ = ((b : ℝ) * r ^ q) * (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1)) := by
      rw [Finset.mul_sum]
    _ ≤ (b : ℝ) * r ^ q := by
      have hle : (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1)) ≤ 1 := by
        linarith [hg N, show 0 ≤ (1 / 2 : ℝ) ^ N by positivity]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hm



end Problem
