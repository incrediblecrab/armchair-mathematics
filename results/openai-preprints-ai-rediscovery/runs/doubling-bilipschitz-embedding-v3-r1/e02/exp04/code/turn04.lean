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

theorem inverse_snow_max_interval (n : ℕ) (R : ℕ → ℕ → ℝ) (hn : 0 < n)
    {K : ℝ} (hK : K ≤ R 0 n) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧ K ≤ R a b ∧
      ∀ u v : ℕ, u < v → v ≤ n → R u v ≤ R a b := by
  let pairs := ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter
    (fun ij : ℕ × ℕ => ij.1 < ij.2)
  have mem (u v : ℕ) : (u,v) ∈ pairs ↔ u < v ∧ v ≤ n := by
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have H := (mem 0 n).mpr ⟨hn, le_rfl⟩
  obtain ⟨⟨a,b⟩, hab, hbest⟩ := Finset.exists_max_image pairs
    (fun ij => R ij.1 ij.2) ⟨(0,n), H⟩
  obtain ⟨hlt, hle⟩ := (mem a b).mp hab
  exact ⟨a, b, hlt, hle, hK.trans (hbest _ H),
    fun u v huv hv => hbest (u,v) ((mem u v).mpr ⟨huv,hv⟩)⟩

theorem inverse_snow_extract {E : Type*} [NormedAddCommGroup E]
    (v : ℕ → E) (c : ℕ → ℝ) (hc : StrictMono c)
    {n : ℕ} (hn : 0 < n) {p K : ℝ} (hp : 0 < p) (hK : 0 < K)
    (hstep : ∀ i < n, ‖v (i+1) - v i‖ ^ p = c (i+1) - c i)
    (hratio : K ≤ ‖v n - v 0‖ / (c n - c 0) ^ (1 / p)) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧ 0 < ‖v b - v a‖ ∧
      ∃ t : ℕ → ℝ, t 0 = 0 ∧ t (b-a) = 1 ∧
        (∀ i ≤ b-a, 0 ≤ t i ∧ t i ≤ 1 ∧
          ‖v (a+i) - v a‖ ≤ ‖v b - v a‖ * (t i) ^ (1/p) ∧
          ‖v (a+i) - v b‖ ≤ ‖v b - v a‖ * (1-t i) ^ (1/p)) ∧
        ∀ i < b-a, ‖v (a+i+1) - v (a+i)‖ ≤ ‖v b - v a‖ / K := by
  let R (u j : ℕ) := ‖v j - v u‖ / (c j - c u) ^ (1/p)
  obtain ⟨a,b,hab,hbn,hgain,hmax⟩ := inverse_snow_max_interval n R hn hratio
  have hd := sub_pos.mpr (hc hab)
  have he : 0 < 1 / p := one_div_pos.mpr hp
  have gain : K * (c b-c a) ^ (1/p) ≤ ‖v b - v a‖ :=
    (le_div_iff₀ (Real.rpow_pos_of_pos hd _)).mp hgain
  have local_bd (u j : ℕ) (huj : u ≤ j) (hj : j ≤ n) :
      ‖v j - v u‖ ≤ ‖v b - v a‖ * ((c j - c u) / (c b - c a)) ^ (1/p) := by
    rcases eq_or_lt_of_le huj with rfl | h
    · simp [Real.zero_rpow he.ne']
    have dd := sub_pos.mpr (hc h)
    have H := (div_le_iff₀ (Real.rpow_pos_of_pos dd (1/p))).mp
      (show ‖v j - v u‖ / (c j - c u) ^ (1/p) ≤ R a b from hmax u j h hj)
    rw [Real.div_rpow dd.le hd.le]
    dsimp [R] at H
    exact H.trans_eq (by ring)
  let t (i : ℕ) := (c (a+i) - c a) / (c b - c a)
  refine ⟨a,b,hab,hbn,(mul_pos hK (Real.rpow_pos_of_pos hd _)).trans_le gain,
    t, by simp [t], ?_, ?_, ?_⟩
  · simp [t, show a + (b-a) = b by omega, hd.ne']
  · intro i hi
    have H : a+i ≤ b := by omega
    have A := hc.monotone (show a ≤ a+i by omega)
    have B := hc.monotone H
    refine ⟨div_nonneg (sub_nonneg.mpr A) hd.le,
      (div_le_iff₀ hd).mpr (by linarith), local_bd a (a+i) (by omega) (by omega), ?_⟩
    have suffix : 1 - t i = (c b - c (a+i)) / (c b - c a) := by
      dsimp [t]
      field_simp [hd.ne'] <;> ring
    rw [norm_sub_rev (v (a+i)) (v b), suffix]
    exact local_bd _ _ H hbn
  · intro i hi
    have cost : ‖v (a+i+1) - v (a+i)‖ ^ p ≤ c b - c a := by
      rw [hstep (a+i) (by omega)]
      linarith only [hc.monotone (show a ≤ a+i by omega),
        hc.monotone (show a+i+1 ≤ b by omega)]
    have H := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) cost he.le
    rw [← Real.rpow_mul (norm_nonneg _), show p * (1/p) = 1 by field_simp,
      Real.rpow_one] at H
    exact H.trans ((le_div_iff₀ hK).mpr (by linarith only [gain]))



end Problem
