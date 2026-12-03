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

theorem transverse_spread {r s D α u v : ℝ}
    (hs : s ≤ 1) (hD : 1 ≤ D) (hα : 0 ≤ α)
    (hr : r^2 ≤ s/(16*D)) (hdef : 1-α^2 ≤ s/(16*D))
    (hu₁ : (u-α)^2 ≤ 1+r^2) (hu₂ : (u+α)^2 ≤ 1+r^2)
    (hv₁ : (v-α)^2 ≤ 1+r^2) (hv₂ : (v+α)^2 ≤ 1+r^2) :
    |u-v| ≤ (r^2+1-α^2)/α ∧ (r^2+1-α^2)/α ≤ s/(4*D) := by
  have hsmall : s/(16*D) ≤ 1/16 := by
    apply (div_le_iff₀ (by positivity : 0 < 16*D)).2
    linarith
  have hhalf : 1/2 ≤ α := by
    by_contra! h
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1/2-α) (by linarith : 0 ≤ 1/2+α)]
  have ha : 0 < α := by linarith
  have htwo : 2*(s/(16*D)) = (1/2)*(s/(4*D)) := by ring
  have hnon : 0 ≤ s/(4*D) := by nlinarith only [htwo, hr, sq_nonneg r]
  constructor
  · apply (le_div_iff₀ ha).2
    rcases le_total v u with huv | huv
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
      nlinarith only [hu₂, hv₁, sq_nonneg u, sq_nonneg v]
    · rw [abs_of_nonpos (sub_nonpos.mpr huv)]
      nlinarith only [hu₁, hv₂, sq_nonneg u, sq_nonneg v]
  · apply (div_le_iff₀ ha).2
    linarith [mul_le_mul_of_nonneg_right hhalf hnon]

theorem transverse_proxy_projection {d D s ε m p q : ℝ}
    (hD : 1 ≤ D) (hs : s ≤ d)
    (he : 0 ≤ ε) (he' : ε ≤ s/(16*D))
    (hproxy : d - 2*ε ≤ D*m)
    (hext : m ≤ p + 2*ε)
    (hproj : p ≤ q + s/(4*D)) :
    d/(2*D) ≤ q := by
  have hpos : 0 < D := by linarith
  have hε := (le_div_iff₀ (by positivity : 0 < 16*D)).1 he'
  have heD : ε ≤ D*ε := by nlinarith [mul_nonneg (sub_nonneg.mpr hD) he]
  have h₁ := mul_le_mul_of_nonneg_left hext hpos.le
  have h₂ := mul_le_mul_of_nonneg_left hproj hpos.le
  have hcancel : D * (s/(4*D)) = s/4 := by field_simp <;> ring
  apply (div_le_iff₀ (by positivity : 0 < 2*D)).2
  nlinarith only [hproxy, hε, heD, h₁, h₂, hcancel, hs]

-- With exact marks one only needs to replace legs, not all cloud-cloud pairs.
-- Normalize the maximum leg stretch to one; a is the global lower scale.
theorem transverse_leg_gain {I : Type*} {r s D α a : ℝ}
    (u : I → ℝ) (d q : I → I → ℝ)
    (hs₀ : 0 ≤ s) (hs : s ≤ 1) (hD : 1 ≤ D) (ha : 1 ≤ D*a)
    (hα : 0 ≤ α) (hr : r^2 ≤ s/(16*D))
    (hleg₁ : ∀ i, (u i-α)^2 ≤ 1+r^2)
    (hleg₂ : ∀ i, (u i+α)^2 ≤ 1+r^2)
    (hdiag : ∀ i, d i i = 0) (hq : ∀ i j, 0 ≤ q i j)
    (hsep : ∀ i j, i ≠ j → s ≤ d i j)
    (hpair : ∀ i j, a*d i j ≤ |u i-u j| + q i j)
    (hbad : ¬ ∀ i j, (3*a/4)*d i j ≤ q i j) :
    s/(16*D) < 1-α^2 := by
  by_contra! hdef
  apply hbad
  intro i j
  by_cases hij : i = j
  · subst j
    simpa [hdiag] using hq i i
  have hdist := hsep i j hij
  have hspread := transverse_spread hs hD hα hr hdef
    (hleg₁ i) (hleg₂ i) (hleg₁ j) (hleg₂ j)
  have hbudget : s/(4*D) ≤ a*d i j/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*D)).2
    nlinarith only [hdist, mul_le_mul_of_nonneg_right ha (hs₀.trans hdist)]
  linarith only [hspread.1.trans hspread.2, hbudget, hpair i j]



end Problem
