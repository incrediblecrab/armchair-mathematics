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

namespace SlackChain

def p (i : ℕ) : ℝ := 16 ^ i
def s (i : ℕ) : ℝ := (p i)^2

def lens (R : ℝ) (i : ℕ) (u v : ℝ) : Prop :=
  u^2 + v^2 ≤ (s i)^2 ∧ ((R - 1) - u)^2 + v^2 ≤ (R - s i)^2

private theorem p_next (i : ℕ) : p (i+1) = 16 * p i := by
  simp [p, pow_succ, mul_comm]

private theorem p_one (i : ℕ) : 1 ≤ p i := by
  induction i with
  | zero => norm_num [p]
  | succ i ih => rw [p_next]; linarith

private theorem axis {a b v : ℝ} (hb : 0 ≤ b) (h : a^2 + v^2 ≤ b^2) :
    a ≤ b := by
  by_contra! hn
  have bad := mul_pos (sub_pos.mpr hn) (show 0 < a+b by linarith)
  nlinarith only [bad, h, sq_nonneg v]

theorem no_simultaneous_half_height :
    ∃ R : ℝ,
      (∀ i ≤ 129, lens R i (s i - 1/2) (p i / 2)) ∧
      ¬ ∃ u v : ℕ → ℝ,
        (∀ i ≤ 129, lens R i (u i) (v i) ∧ p i / 4 ≤ |v i|) ∧
        ∀ i < 129, (u (i+1) - u i)^2 + (v (i+1) - v i)^2 ≤
          (s (i+1) - s i)^2 := by
  let R := 2 * s 129
  have far (i : ℕ) (hi : i ≤ 129) : 2 * s i ≤ R := by
    have hm : p i ≤ p 129 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) hi
    have h := pow_le_pow_left₀ (show 0 ≤ p i by linarith [p_one i]) hm 2
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  refine ⟨R, ?_, ?_⟩
  · intro i hi
    have h := far i hi
    have he : s i = (p i)^2 := rfl
    have h1 : 1 ≤ s i := by nlinarith [p_one i, sq_nonneg (p i - 1)]
    constructor <;> nlinarith only [h, he, h1]
  · rintro ⟨u, v, fit, edges⟩
    have guards (i : ℕ) (hi : i ≤ 129) :
        0 ≤ s i - u i ∧ s i - u i ≤ 1 ∧ |v i| ≤ 2*p i := by
      have hh := (fit i hi).1
      have hp : 0 ≤ p i := le_trans zero_le_one (p_one i)
      have hs : 0 ≤ s i := sq_nonneg _
      have hr : 0 ≤ R - s i := by linarith [far i hi]
      have ha := axis hs hh.1
      have hb := axis hr hh.2
      have lag : s i - u i ≤ 1 := by linarith
      refine ⟨by linarith, lag, ?_⟩
      apply axis (v := 0) (by linarith)
      rw [sq_abs]
      have hh' := mul_nonneg hs (sub_nonneg.mpr lag)
      have he : s i = (p i)^2 := rfl
      nlinarith only [hh.1, hh', sq_nonneg (s i - u i), he, hs]
    have step (i : ℕ) (hi : i < 129) :
        1/128 ≤ (s (i+1) - u (i+1)) - (s i - u i) := by
      have hp : 0 < p i := lt_of_lt_of_le zero_lt_one (p_one i)
      have old := (guards i (by omega)).2.2
      have newH := (fit (i+1) (by omega)).2
      rw [p_next] at newH
      have tri := abs_add_le (v (i+1) - v i) (v i)
      rw [sub_add_cancel] at tri
      have gap : 2*p i ≤ |v (i+1) - v i| := by linarith
      have sq := pow_le_pow_left₀ (show 0 ≤ 2*p i by linarith) gap 2
      rw [sq_abs] at sq
      have ds : s (i+1) - s i = 255*(p i)^2 := by
        simp only [s, p_next]
        ring
      have d := edges i hi
      rw [ds] at d
      have e : 4*(p i)^2 ≤ 2*(255*(p i)^2) *
          (255*(p i)^2 - (u (i+1) - u i)) := by
        nlinarith only [sq, d, sq_nonneg (255*(p i)^2 - (u (i+1) - u i))]
      have reorder : (s (i+1) - u (i+1)) - (s i - u i) =
          (s (i+1) - s i) - (u (i+1) - u i) := by ring
      rw [reorder, ds]
      by_contra! hn
      have bad := mul_pos (show 0 < (p i)^2 by positivity) (sub_pos.mpr hn)
      nlinarith only [bad, e, sq_nonneg (p i)]
    have acc : ∀ i : ℕ, i ≤ 129 → (i : ℝ)/128 ≤ s i - u i := by
      intro i
      induction i with
      | zero =>
        intro _
        simpa using (guards 0 (by decide)).1
      | succ i ih =>
        intro hi
        have prev := ih (by omega)
        have inc := step i (by omega)
        rw [Nat.cast_succ]
        linarith
    have lo := acc 129 (by decide)
    have up := (guards 129 (by decide)).2.1
    norm_num at lo
    linarith

end SlackChain



end Problem
