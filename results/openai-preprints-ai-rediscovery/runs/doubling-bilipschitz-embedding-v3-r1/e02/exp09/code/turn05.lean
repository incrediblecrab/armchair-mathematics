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

theorem ann_norm_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : H) :
    ‖p + q‖^2 = ‖p‖^2 + 2 * inner ℝ p q + ‖q‖^2 := by
  first
  | exact norm_add_sq_real p q
  | rw [norm_add_sq_real]; ring
  | simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_comm q p]; ring

theorem ann_split_chart {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (p q : H) (u v : K) (hpq : inner ℝ p q = 0) (huv : inner ℝ u v = 0)
    (hp : ‖p‖/2 ≤ ‖u‖) (hp' : ‖u‖ ≤ ‖p‖)
    (hq : ‖q‖/2 ≤ ‖v‖) (hq' : ‖v‖ ≤ ‖q‖) :
    ‖p+q‖/2 ≤ ‖u+v‖ ∧ ‖u+v‖ ≤ ‖p+q‖ := by
  have a := ann_norm_sum p q
  have b := ann_norm_sum u v
  rw [hpq] at a
  rw [huv] at b
  have l := pow_le_pow_left₀ (by positivity : 0 ≤ ‖p‖/2) hp 2
  have m := pow_le_pow_left₀ (by positivity : 0 ≤ ‖q‖/2) hq 2
  have l' := pow_le_pow_left₀ (norm_nonneg _) hp' 2
  have m' := pow_le_pow_left₀ (norm_nonneg _) hq' 2
  constructor
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    nlinarith only [a,b,l,m]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [a,b,l',m']

theorem ann_pinned_parent (z w : ℂ)
    (hz : z ∈ ({0, 1, 2 + Complex.I} : Set ℂ))
    (hw : w ∈ ({0, 1, 2 + Complex.I} : Set ℂ)) :
    dist z w / 2 ≤ dist z.re w.re ∧ dist z.re w.re ≤ dist z w := by
  have H : (z.im-w.im)^2 ≤ (z.re-w.re)^2 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hw
    rcases hz with h|h|h <;> subst z <;>
      rcases hw with h|h|h <;> subst w <;> norm_num
  have hn : ‖z-w‖^2 = (z.re-w.re)^2 + (z.im-w.im)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  simp only [dist_eq_norm, Real.norm_eq_abs]
  constructor
  · apply (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp
    rw [div_pow, sq_abs]
    nlinarith only [H,hn]
  · apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs,hn]
    linarith [sq_nonneg (z.im-w.im)]

theorem ann_pinned_blind {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : ℂ →ₗ[ℝ] E) (h : L (2 + Complex.I) = (2 : ℝ) • L 1) (t : ℝ) :
    L (1 + t • Complex.I) = L (1 - t • Complex.I) := by
  have ht : (2 + Complex.I : ℂ) = (2 : ℝ) • (1 : ℂ) + Complex.I := by norm_num
  rw [ht, map_add, map_smul] at h
  have hi : L Complex.I = 0 := add_left_cancel (h.trans (add_zero _).symm)
  simp only [map_add, map_sub, map_smul, hi, smul_zero, add_zero, sub_zero]

theorem ann_symmetric_pair {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e v : H) (t : ℝ)
    (hev : inner ℝ e v = 0) :
    ‖e + t • v‖ = ‖e - t • v‖ ∧
    dist (e + t • v) e = dist (e - t • v) e ∧
    dist (e + t • v) (e - t • v) = 2*|t|*‖v‖ := by
  have h : inner ℝ e (t • v) = 0 := by simp [real_inner_smul_right, hev]
  have hn : inner ℝ e (-(t • v)) = 0 := by simp [h]
  have a := ann_norm_sum e (t • v)
  have b := ann_norm_sum e (-(t • v))
  rw [h] at a
  rw [hn, ← sub_eq_add_neg, norm_neg] at b
  constructor
  · exact le_antisymm
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [a,b]))
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [a,b]))
  constructor
  · simp only [dist_eq_norm, show e + t • v - e = t • v by abel,
      show e - t • v - e = -(t • v) by abel, norm_neg]
  · have he : e + t • v - (e - t • v) = (2 : ℝ) • (t • v) := by
      rw [two_smul]; abel
    simp only [dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]

theorem ann_pinned_recenter {E T : Type*} [AddCommGroup E] [Module ℝ E]
    (L : ℂ →ₗ[ℝ] E) (hL : L (2 + Complex.I) = (2 : ℝ) • L 1)
    (post : ℝ → ℝ → E → T) (t : ℝ) (ht : 0 < t) :
    let x : ℂ := 1 + t • Complex.I
    let y : ℂ := 1 - t • Complex.I
    let f : ℂ → T := fun z => post (dist z 0) (dist z 1) (L z)
    f x = f y ∧ dist x y = 2*t ∧ dist x 1 = t ∧ dist y 1 = t := by
  dsimp only
  have orth : inner ℝ (1 : ℂ) Complex.I = 0 := by
    have a := ann_norm_sum (1 : ℂ) Complex.I
    have hn : ‖(1 : ℂ) + Complex.I‖^2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    rw [hn] at a
    norm_num at a ⊢ <;> linarith
  obtain ⟨h₀,h₁,hd⟩ := ann_symmetric_pair (1 : ℂ) Complex.I t orth
  have hx : dist (1 + t • Complex.I) (1 : ℂ) = t := by
    simp only [dist_eq_norm, show (1 : ℂ) + t • Complex.I - 1 = t • Complex.I by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_I, mul_one]
  refine ⟨?_, ?_, hx, h₁.symm.trans hx⟩
  · simp only [dist_zero_right, h₀, h₁, ann_pinned_blind L hL t]
  · simpa only [abs_of_pos ht, Complex.norm_I, mul_one] using hd



end Problem
