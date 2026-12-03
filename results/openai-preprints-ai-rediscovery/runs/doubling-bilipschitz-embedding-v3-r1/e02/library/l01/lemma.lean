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

-- from e02/library/l00
open Problem

theorem partition_doubling_cover (S : Set RealL2) (b : ℕ) (hb : DoublingAtMost S b)
    (x : S) (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∃ cs : Finset S, cs.card ≤ b^n ∧
      ∀ y : S, dist y x < (2:ℝ)^n*a → ∃ c ∈ cs, dist y c < a := by
  classical
  induction n generalizing x with
  | zero =>
    exact ⟨{x}, by simp, fun y hy => ⟨x, by simp, by simpa using hy⟩⟩
  | succ n ih =>
    obtain ⟨cs, hcs, cover⟩ := hb x ((2:ℝ)^(n+1)*a) (by positivity)
    choose ns hnc hnd using ih
    refine ⟨cs.biUnion ns, ?_, ?_⟩
    · calc
        _ ≤ ∑ c ∈ cs, (ns c).card := by apply Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ cs, b^n := Finset.sum_le_sum fun c _ => hnc c
        _ = cs.card * b^n := by simp [nsmul_eq_mul]
        _ ≤ b * b^n := Nat.mul_le_mul_right _ hcs
        _ = b^(n+1) := by rw [pow_succ, mul_comm]
    · intro y hy
      obtain ⟨c, hc, hyc⟩ := cover y hy
      rw [pow_succ] at hyc
      obtain ⟨z, hz, hyz⟩ := hnd c y (by linarith only [hyc])
      exact ⟨z, Finset.mem_biUnion.mpr ⟨c, hc, hz⟩, hyz⟩

theorem inverse_snow_chord_identity {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E) (t : ℝ) :
    ‖v - t • w‖ ^ 2 =
      (1 - t) * ‖v‖ ^ 2 + t * ‖v - w‖ ^ 2 - t * (1 - t) * ‖w‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem inverse_snow_power_majorant {t q : ℝ} (ht : 0 ≤ t)
    (hq : 1 ≤ q) (hq' : q ≤ 2) :
    t ^ q ≤ t * ((q - 1) * t + (2 - q)) := by
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    simp [Real.zero_rpow (show q ≠ 0 by linarith)]
  have H := Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.mpr hq) (sub_nonneg.mpr hq') h.le (show (0 : ℝ) ≤ 1 by norm_num)
    (show (q - 1) + (2 - q) = 1 by ring)
  simp only [Real.one_rpow, mul_one] at H
  calc
    t ^ q = t ^ (1 + (q - 1)) := by rw [show 1 + (q - 1) = q by ring]
    _ = t * t ^ (q - 1) := by rw [Real.rpow_add h, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left H h.le

theorem inverse_snow_scalar_bound {q t : ℝ} (hq : 1 ≤ q) (hq' : q ≤ 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - t) * t ^ q + t * (1 - t) ^ q - t * (1 - t) ≤ (2 - q) / 4 := by
  have H := mul_le_mul_of_nonneg_left (inverse_snow_power_majorant ht hq hq')
    (sub_nonneg.mpr ht')
  have J := mul_le_mul_of_nonneg_left
    (inverse_snow_power_majorant (sub_nonneg.mpr ht') hq hq') ht
  nlinarith only [H, J, mul_nonneg (sub_nonneg.mpr hq') (sq_nonneg (t - 1/2))]

theorem inverse_snow_vertex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E) {p t : ℝ}
    (hp : 1 < p) (hp' : p ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : ‖v‖ ≤ ‖w‖ * t ^ (1 / p))
    (hy : ‖v - w‖ ≤ ‖w‖ * (1 - t) ^ (1 / p)) :
    ‖v - t • w‖ ≤ ‖w‖ * Real.sqrt ((p - 1) / (2 * p)) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ 2 / p := (le_div_iff₀ hp0).mpr (by linarith)
  have hq' : 2 / p ≤ 2 := (div_le_iff₀ hp0).mpr (by linarith)
  have hh := inverse_snow_scalar_bound hq hq' ht ht'
  rw [show (2 - 2 / p) / 4 = (p - 1) / (2 * p) by field_simp; ring] at hh
  have pw (s : ℝ) (hs : 0 ≤ s) : (s ^ (1 / p)) ^ (2 : ℕ) = s ^ (2 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
    congr 1
    push_cast
    ring
  have A := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have B := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [mul_pow, pw t ht] at A
  rw [mul_pow, pw (1 - t) (sub_nonneg.mpr ht')] at B
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hp.le) (by positivity))]
  nlinarith only [inverse_snow_chord_identity v w t,
    mul_le_mul_of_nonneg_left hh (sq_nonneg ‖w‖),
    mul_le_mul_of_nonneg_left A (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left B ht]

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
    · simpa only [sub_self, norm_zero, zero_div] using
        (mul_nonneg (norm_nonneg (v b - v a)) (Real.rpow_nonneg (le_refl (0:ℝ)) (1/p)))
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

theorem inverse_snow_segment_sample {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ℕ → E)
    {n : ℕ} (hn : 0 < n) {p K : ℝ} (hp : 1 < p) (hp' : p ≤ 2)
    (hK : 0 < K) (hstep : ∀ i < n, v (i+1) ≠ v i)
    (hratio : K ≤ ‖v n - v 0‖ /
      (∑ i ∈ Finset.range n, ‖v (i+1) - v i‖ ^ p) ^ (1/p)) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧ 0 < ‖v b - v a‖ ∧
      (∀ i ≤ b-a, ∃ s ∈ Set.Icc (0:ℝ) 1,
        ‖v (a+i) - (v a + s • (v b - v a))‖ ≤
          ‖v b - v a‖ * Real.sqrt ((p-1)/(2*p))) ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, ∃ i ≤ b-a,
        ‖v (a+i) - (v a + s • (v b - v a))‖ ≤
          ‖v b - v a‖ * (Real.sqrt ((p-1)/(2*p)) + 1/(2*K))) := by
  let c (j : ℕ) := ∑ i ∈ Finset.range j,
    if i < n then ‖v (i+1) - v i‖ ^ p else (1:ℝ)
  have step (i : ℕ) : c (i+1) = c i +
      (if i < n then ‖v (i+1) - v i‖ ^ p else (1:ℝ)) := Finset.sum_range_succ _ _
  have hc : StrictMono c := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [step i]
    apply lt_add_of_pos_right
    split_ifs with hi
    · exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hstep i hi))) _
    · norm_num
  have cs (i : ℕ) (hi : i < n) : ‖v (i+1) - v i‖ ^ p = c (i+1) - c i := by
    rw [step (a := i)] <;> first | rfl | skip
    all_goals simp [hi]
  have base : c n - c 0 = ∑ i ∈ Finset.range n, ‖v (i+1) - v i‖ ^ p := by
    rw [show c 0 = 0 by simp [c], sub_zero]
    apply Finset.sum_congr rfl
    intro i hi
    exact if_pos (Finset.mem_range.mp hi)
  obtain ⟨a,b,hab,hbn,hL,t,ht0,htn,H,J⟩ :=
    inverse_snow_extract v c hc hn (show 0 < p by linarith) hK cs (by rwa [base])
  let w := v b - v a
  let u (i : ℕ) := v (a+i) - v a
  have shift (i : ℕ) (s : ℝ) : v (a+i) - (v a + s • w) = u i - s • w := by
    dsimp only [u]
    abel
  have close (i : ℕ) (hi : i ≤ b-a) :
      ‖u i - t i • w‖ ≤ ‖w‖ * Real.sqrt ((p-1)/(2*p)) := by
    obtain ⟨ht,ht',hx,hy⟩ := H i hi
    apply inverse_snow_vertex (u i) w hp hp' ht ht' hx
    have cancel : u i - w = v (a+i) - v b := by dsimp only [u,w]; abel
    rwa [cancel]
  have steps (i : ℕ) (hi : i < b-a) : ‖u (i+1) - u i‖ ≤ ‖w‖/K := by
    have cancel : u (i+1) - u i = v (a+i+1) - v (a+i) := by
      simp only [u, Nat.add_assoc] <;> abel
    rw [cancel]
    exact J i hi
  refine ⟨a,b,hab,hbn,hL,?_,?_⟩
  · intro i hi
    refine ⟨t i, ⟨(H i hi).1, (H i hi).2.1⟩, ?_⟩
    change ‖v (a+i) - (v a + t i • w)‖ ≤ _
    rw [shift]
    exact close i hi
  · intro s hs
    obtain ⟨i,hi,h⟩ := inverse_snow_round_path w u t (b-a)
      (‖w‖ * Real.sqrt ((p-1)/(2*p))) (‖w‖/K)
      (div_nonneg (norm_nonneg _) hK.le) ht0 htn close steps s hs.1 hs.2
    refine ⟨i,hi,?_⟩
    change ‖v (a+i) - (v a + s • w)‖ ≤ ‖w‖ * _
    rw [shift]
    exact h.trans_eq (by field_simp [hK.ne'] <;> ring)


end Problem
