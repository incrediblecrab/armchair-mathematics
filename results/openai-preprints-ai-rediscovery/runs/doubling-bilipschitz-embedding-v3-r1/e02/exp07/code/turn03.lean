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
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 1 ≤ x := interior_subset hx
      rw [(hd x hx').deriv]
      have hx0 : 0 < x := by linarith
      have hx1 : 0 < x + 1 := by linarith
      have eq : x⁻¹ - 2 * ((1 * (x + 1) - (x - 1) * 1) / (x + 1)^2)
          = (x - 1)^2 / (x * (x + 1)^2) := by
        field_simp [hx0.ne', hx1.ne'] <;> ring
      rw [eq]
      positivity
  have h : f 1 ≤ f t := mono (by simp) (Set.mem_Ici.mpr ht) ht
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
      2*(a-b) = (2*(a/b-1))*b := by field_simp
      _ ≤ ((a/b+1)*(Real.log a - Real.log b))*b :=
        mul_le_mul_of_nonneg_right h hb.le
      _ = _ := by field_simp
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

section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

noncomputable def gaussZ (p : ι → E) (x : E) : ℝ :=
  ∑ i, Real.exp (-‖x - p i‖^2 / 2)

noncomputable def gaussWeight (p : ι → E) (x : E) (i : ι) : ℝ :=
  Real.exp (-‖x - p i‖^2 / 2) / gaussZ p x

noncomputable def gaussB (p : ι → E) (x : E) : E :=
  ∑ i, gaussWeight p x i • p i

variable [Nonempty ι]

theorem gaussZ_pos (p : ι → E) (x : E) : 0 < gaussZ p x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem gaussWeight_pos (p : ι → E) (x : E) (i : ι) : 0 < gaussWeight p x i :=
  div_pos (Real.exp_pos _) (gaussZ_pos p x)

theorem gaussWeight_sum (p : ι → E) (x : E) : ∑ i, gaussWeight p x i = 1 := by
  simp only [gaussWeight, ← Finset.sum_div]
  exact div_self (gaussZ_pos p x).ne'

theorem gauss_energy (p : ι → E) (x y : E) :
    4 * ∑ i, (Real.sqrt (gaussWeight p x i) - Real.sqrt (gaussWeight p y i))^2
      ≤ inner ℝ (x-y) (gaussB p x - gaussB p y) := by
  have L (z : E) (i : ι) : Real.log (gaussWeight p z i) =
      inner ℝ z (p i) - ‖p i‖^2/2 - ‖z‖^2/2 - Real.log (gaussZ p z) := by
    rw [gaussWeight, Real.log_div (Real.exp_pos _).ne' (gaussZ_pos p z).ne',
      Real.log_exp, norm_sub_sq_real]
    ring
  let k := ‖y‖^2/2 - ‖x‖^2/2 + Real.log (gaussZ p y) - Real.log (gaussZ p x)
  have dlog (i : ι) : Real.log (gaussWeight p x i) - Real.log (gaussWeight p y i) =
      inner ℝ (x-y) (p i) + k := by
    rw [L x i, L y i, inner_sub_left]
    dsimp [k]
    ring
  have zero : ∑ i, (gaussWeight p x i - gaussWeight p y i) = 0 := by
    rw [Finset.sum_sub_distrib, gaussWeight_sum, gaussWeight_sum, sub_self]
  calc
    _ ≤ ∑ i, (gaussWeight p x i - gaussWeight p y i) *
        (Real.log (gaussWeight p x i) - Real.log (gaussWeight p y i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        gauss_entropy_atom (gaussWeight_pos p x i) (gaussWeight_pos p y i)
    _ = ∑ i, ((gaussWeight p x i - gaussWeight p y i) * inner ℝ (x-y) (p i) +
        (gaussWeight p x i - gaussWeight p y i) * k) :=
      Finset.sum_congr rfl fun i _ => by rw [dlog i, mul_add]
    _ = ∑ i, (gaussWeight p x i - gaussWeight p y i) * inner ℝ (x-y) (p i) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, zero, zero_mul, add_zero]
    _ = _ := by
      simp only [gaussB, inner_sub_right, inner_sum, real_inner_smul_right, sub_mul,
        Finset.sum_sub_distrib]

private theorem gauss_norm_cs (a b : ι → ℝ) (v : ι → E) :
    ‖∑ i, (a i * b i) • v i‖^2 ≤
      (∑ i, (a i)^2) * ∑ i, (b i)^2 * ‖v i‖^2 := by
  calc
    _ ≤ (∑ i, |a i| * (|b i| * ‖v i‖))^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc] using
        norm_sum_le Finset.univ (fun i => (a i * b i) • v i)
    _ ≤ _ := by
      simpa only [mul_pow, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun i => |b i| * ‖v i‖)

private theorem gauss_centered (p : ι → E) (z t : E) :
    (∑ i, gaussWeight p z i • (p i - t)) = gaussB p z - t := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, gaussWeight_sum,
    one_smul, gaussB]

private theorem gauss_offset (p : ι → E) (z : E) :
    ‖gaussB p z - z‖^2 ≤ ∑ i, gaussWeight p z i * ‖p i-z‖^2 := by
  let a := fun i => Real.sqrt (gaussWeight p z i)
  have A (i : ι) : (a i)^2 = gaussWeight p z i := Real.sq_sqrt (gaussWeight_pos p z i).le
  have AA (i : ι) : a i * a i = gaussWeight p z i := by rw [← sq, A]
  simpa only [AA, A, gauss_centered, gaussWeight_sum, one_mul] using
    gauss_norm_cs a a (fun i => p i-z)

theorem gauss_cocoercive (p : ι → E) (x y : E) (M : ℝ) (hM : 1 ≤ M)
    (mx : ∑ i, gaussWeight p x i * ‖p i-x‖^2 ≤ M)
    (my : ∑ i, gaussWeight p y i * ‖p i-y‖^2 ≤ M) :
    ‖gaussB p x - gaussB p y‖^2 ≤ 20*M*inner ℝ (x-y) (gaussB p x - gaussB p y) := by
  let u := fun i => Real.sqrt (gaussWeight p x i)
  let v := fun i => Real.sqrt (gaussWeight p y i)
  have U (i : ι) : (u i)^2 = gaussWeight p x i := Real.sq_sqrt (gaussWeight_pos p x i).le
  have V (i : ι) : (v i)^2 = gaussWeight p y i := Real.sq_sqrt (gaussWeight_pos p y i).le
  let H := ∑ i, (u i - v i)^2
  have H0 : 0 ≤ H := Finset.sum_nonneg fun i _ => sq_nonneg _
  have HE : 4*H ≤ inner ℝ (x-y) (gaussB p x - gaussB p y) := gauss_energy p x y
  have E0 : 0 ≤ inner ℝ (x-y) (gaussB p x - gaussB p y) := by linarith
  by_cases near : ‖x-y‖^2 ≤ 16*M
  · have tr (i : ι) : ‖p i-x‖^2 ≤ 2*‖p i-y‖^2 + 2*‖x-y‖^2 := by
      have t := dist_triangle (p i) y x
      rw [dist_comm y x] at t
      simp only [dist_eq_norm] at t
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) t 2, sq_nonneg (‖p i-y‖-‖x-y‖)]
    have moved : ∑ i, gaussWeight p y i * ‖p i-x‖^2 ≤ 2*M+2*‖x-y‖^2 := by
      calc
        _ ≤ ∑ i, (2*(gaussWeight p y i * ‖p i-y‖^2) + gaussWeight p y i*(2*‖x-y‖^2)) :=
          Finset.sum_le_sum fun i _ => by
            nlinarith only [mul_le_mul_of_nonneg_left (tr i) (gaussWeight_pos p y i).le]
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, gaussWeight_sum]
          linarith
    have second : (∑ i, (u i+v i)^2 * ‖p i-x‖^2) ≤ 70*M := by
      calc
        _ ≤ ∑ i, (2*(gaussWeight p x i*‖p i-x‖^2) + 2*(gaussWeight p y i*‖p i-x‖^2)) :=
          Finset.sum_le_sum fun i _ => by
            have hi : (u i+v i)^2 ≤ 2*gaussWeight p x i + 2*gaussWeight p y i := by
              nlinarith only [sq_nonneg (u i-v i), U i, V i]
            nlinarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg ‖p i-x‖)]
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          linarith
    have split (i : ι) : (u i-v i)*(u i+v i) = gaussWeight p x i - gaussWeight p y i := by
      nlinarith only [U i, V i]
    have eq : (∑ i, ((u i-v i)*(u i+v i)) • (p i-x)) = gaussB p x - gaussB p y := by
      simp only [split, sub_smul, Finset.sum_sub_distrib, gauss_centered]
      abel
    have cs := gauss_norm_cs (fun i => u i-v i) (fun i => u i+v i) (fun i => p i-x)
    rw [eq] at cs
    change _ ≤ H * _ at cs
    have upper := cs.trans (mul_le_mul_of_nonneg_left second H0)
    nlinarith only [upper, mul_le_mul_of_nonneg_left HE (show 0 ≤ M by linarith),
      mul_nonneg H0 (show 0 ≤ M by linarith)]
  · have X := (gauss_offset p x).trans mx
    have Y := (gauss_offset p y).trans my
    have off : ‖(x-y)-(gaussB p x-gaussB p y)‖^2 ≤ 4*M := by
      rw [show (x-y)-(gaussB p x-gaussB p y) = (gaussB p y-y)-(gaussB p x-x) by abel]
      have t := norm_sub_le (gaussB p y-y) (gaussB p x-x)
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) t 2,
        sq_nonneg (‖gaussB p y-y‖-‖gaussB p x-x‖), X, Y]
    rw [norm_sub_sq_real] at off
    nlinarith only [off, lt_of_not_ge near, hM, E0, mul_nonneg (sub_nonneg.mpr hM) E0]

end



end Problem
