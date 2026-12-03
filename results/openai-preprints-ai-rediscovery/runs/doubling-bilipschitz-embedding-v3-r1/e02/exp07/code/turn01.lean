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

open scoped BigOperators

private theorem gauss_log_ratio (t : ℝ) (ht : 1 ≤ t) :
    2 * (t - 1) ≤ (t + 1) * Real.log t := by
  let f : ℝ → ℝ := fun x => Real.log x - 2 * ((x - 1) / (x + 1))
  have hd (x : ℝ) (hx : 1 ≤ x) :
      HasDerivAt f
        (x⁻¹ - 2 * ((1 * (x + 1) - (x - 1) * 1) / (x + 1)^2)) x := by
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x + 1 ≠ 0 := by linarith
    exact (Real.hasDerivAt_log hx0).sub
      ((((hasDerivAt_id x).sub_const 1).div ((hasDerivAt_id x).add_const 1) hx1).const_mul 2)
  have mono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hd x hx').deriv]
      change 1 ≤ x at hx'
      have hx0 : 0 < x := by linarith
      have hx1 : 0 < x + 1 := by linarith
      have eq : x⁻¹ - 2 * ((1 * (x + 1) - (x - 1) * 1) / (x + 1)^2)
          = (x - 1)^2 / (x * (x + 1)^2) := by
        field_simp
        <;> ring
      rw [eq]
      positivity
  have h := mono (Set.left_mem_Ici : (1:ℝ) ∈ Set.Ici 1) ht ht
  change f 1 ≤ f t at h
  simp [f] at h
  have ht1 : 0 < t + 1 := by linarith
  have h' : (2 * (t - 1)) / (t + 1) ≤ Real.log t := by
    rw [mul_div_assoc]
    linarith
  simpa [mul_comm] using (div_le_iff₀ ht1).mp h'

private theorem gauss_atom_sorted (a b : ℝ) (hb : 0 < b) (hab : b ≤ a) :
    4 * (a-b)^2 ≤ (a^2-b^2) * (Real.log (a^2) - Real.log (b^2)) := by
  have ha := lt_of_lt_of_le hb hab
  have h := gauss_log_ratio (a/b) ((one_le_div hb).2 hab)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have q : 2*(a-b) ≤ (a+b)*(Real.log a - Real.log b) := by
    calc
      2*(a-b) = (2*(a/b-1))*b := by field_simp; ring
      _ ≤ ((a/b+1)*(Real.log a - Real.log b))*b :=
        mul_le_mul_of_nonneg_right h hb.le
      _ = _ := by field_simp; ring
  rw [Real.log_pow, Real.log_pow]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right q (sub_nonneg.mpr hab)]

theorem gauss_entropy_atom {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    4*(Real.sqrt u - Real.sqrt v)^2 ≤ (u-v)*(Real.log u - Real.log v) := by
  rcases le_total (Real.sqrt u) (Real.sqrt v) with h | h
  · have H := gauss_atom_sorted _ _ (Real.sqrt_pos.2 hu) h
    rw [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le] at H
    nlinarith only [H]
  · have H := gauss_atom_sorted _ _ (Real.sqrt_pos.2 hv) h
    simpa only [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le] using H

theorem gauss_color_gap {ι : Type*} [Fintype ι]
    (A : Finset ι) (u v : ι → ℝ)
    (hu : 15/16 ≤ ∑ i ∈ A, (u i)^2) (hv : (∑ i ∈ A, (v i)^2) ≤ 1/16) :
    1/4 ≤ ∑ i, (u i-v i)^2 := by
  have H : (∑ i ∈ A, (u i)^2) ≤
      ∑ i ∈ A, (2*(u i-v i)^2 + 2*(v i)^2) := by
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i-2*v i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at H
  have sub : (∑ i ∈ A, (u i-v i)^2) ≤ ∑ i, (u i-v i)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun i _ _ => sq_nonneg _)
  linarith

theorem gauss_residual_pay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (dx db : E) (α H : ℝ) (hα : 0 ≤ α)
    (hH : 4*H ≤ inner ℝ dx db) (hB : α*‖db‖^2 ≤ inner ℝ dx db) :
    ‖dx - α • db‖^2 + 4*α*H ≤ ‖dx‖^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
  nlinarith only [mul_le_mul_of_nonneg_left hH hα, mul_le_mul_of_nonneg_left hB hα]

#check Finset.sum_mul_sq_le_sq_mul_sq
#check norm_sum_le
#check sum_inner
#check inner_sum
#check real_inner_le_norm
#check Finset.sum_fiberwise



end Problem
