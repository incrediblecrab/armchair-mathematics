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

namespace Annular

def hat (j t : ℝ) : ℝ := max 0 (1 - |t-j|)

theorem hat_nonneg (j t : ℝ) : 0 ≤ hat j t := le_max_left ..

theorem hat_le_one (j t : ℝ) : hat j t ≤ 1 :=
  max_le (by norm_num) (by linarith [abs_nonneg (t-j)])

theorem hat_lip (j s t : ℝ) : |hat j s - hat j t| ≤ |s-t| := by
  have h₁ := abs_add_le (s-t) (t-j)
  have h₂ := abs_add_le (t-s) (s-j)
  rw [show s-t+(t-j) = s-j by ring] at h₁
  rw [show t-s+(s-j) = t-j by ring, abs_sub_comm t s] at h₂
  unfold hat
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (s-t)]

def ix (c : Fin 3) (n : ℤ) : ℤ := 3*n + c.val

noncomputable def pick (c : Fin 3) (t : ℝ) : ℤ :=
  ⌊(t - c.val + 1)/3⌋

theorem pick_unique (c : Fin 3) (t : ℝ) (n : ℤ)
    (h : |t - (ix c n : ℝ)| < 1) : pick c t = n := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  unfold ix at hl hu
  push_cast at hl hu
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith

noncomputable def weight (c : Fin 3) (t : ℝ) : ℝ :=
  hat (ix c (pick c t)) t

theorem heavy (t : ℝ) : ∃ c : Fin 3, 1/2 ≤ weight c t := by
  let j : ℤ := ⌊t + 1/2⌋
  let c : Fin 3 := ⟨(j % 3).toNat, by omega⟩
  have hi : ix c (j / 3) = j := by dsimp [ix,c]; omega
  have hl : (j : ℝ) ≤ t + 1/2 := Int.floor_le _
  have hu : t + 1/2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have h : |t - (j : ℝ)| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hp : pick c t = j / 3 := pick_unique c t _ (by rw [hi]; linarith)
  refine ⟨c, ?_⟩
  unfold weight
  rw [hp,hi]
  exact le_trans (by linarith : 1/2 ≤ 1 - |t - (j : ℝ)|) (le_max_right ..)

theorem off (c : Fin 3) (t : ℝ) (n : ℤ) (h : pick c t ≠ n) :
    hat (ix c n) t = 0 := by
  apply le_antisymm _ (hat_nonneg ..)
  apply max_le le_rfl
  by_contra! hp
  exact h (pick_unique c t n (by linarith))

theorem switch (c : Fin 3) (s t : ℝ) (hne : pick c s ≠ pick c t) :
    weight c s + weight c t ≤ |s-t| := by
  let i : ℝ := ix c (pick c s)
  let j : ℝ := ix c (pick c t)
  have gapZ : (2 : ℤ) ≤ |ix c (pick c s) - ix c (pick c t)| := by
    unfold ix
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have gap : 2 ≤ |i-j| := by dsimp [i,j]; exact_mod_cast gapZ
  have h₁ := abs_add_le (i-s) (s-t)
  have h₂ := abs_add_le (i-t) (t-j)
  rw [show i-s+(s-t) = i-t by ring, abs_sub_comm i s] at h₁
  rw [show i-t+(t-j) = i-j by ring] at h₂
  have a : hat i t = 0 := off c t _ (Ne.symm hne)
  have b : hat j s = 0 := off c s _ hne
  have l := hat_lip i s t
  have r := hat_lip j s t
  rw [a, sub_zero, abs_of_nonneg (hat_nonneg ..)] at l
  rw [b, zero_sub, abs_neg, abs_of_nonneg (hat_nonneg ..)] at r
  change hat i s + hat j t ≤ |s-t|
  rcases le_or_gt (1 - |s-i|) 0 with hs | hs
  · rw [show hat i s = 0 from max_eq_left hs, zero_add]
    exact r
  rcases le_or_gt (1 - |t-j|) 0 with ht | ht
  · rw [show hat j t = 0 from max_eq_left ht, add_zero]
    exact l
  rw [show hat i s = 1 - |s-i| from max_eq_right hs.le,
      show hat j t = 1 - |t-j| from max_eq_right ht.le]
  linarith

noncomputable def block {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Fin 3) (s : ℝ) (u : ℤ → E) : E :=
  weight c s • u (ix c (pick c s))

theorem block_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Fin 3) (u v : ℤ → E) (s t r R d : ℝ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hrad : R-r ≤ d)
    (hlog : r * |s-t| ≤ 2*(R-r))
    (hu : ∀ n, ‖u n‖ ≤ R) (hv : ∀ n, ‖v n‖ ≤ r)
    (hd : ∀ n, dist (u n) (v n) ≤ d) :
    dist (block c s u) (block c t v) ≤ 3*d := by
  let i := ix c (pick c s)
  let j := ix c (pick c t)
  let w := weight c s
  let z := weight c t
  have hw : 0 ≤ w := hat_nonneg ..
  have hz : 0 ≤ z := hat_nonneg ..
  have hw' : w ≤ 1 := hat_le_one ..
  change dist (w • u i) (z • v j) ≤ 3*d
  by_cases he : pick c s = pick c t
  · have hij : i = j := congrArg (ix c) he
    rw [← hij]
    have hdiff : |w-z| ≤ |s-t| := by
      change |hat (i : ℝ) s - hat (j : ℝ) t| ≤ _
      rw [← hij]
      exact hat_lip .. 
    have e₁ : dist (w • u i) (w • v i) = w * dist (u i) (v i) := by
      simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
    have e₂ : dist (w • v i) (z • v i) = |w-z| * ‖v i‖ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have tri := dist_triangle (w • u i) (w • v i) (z • v i)
    rw [e₁,e₂] at tri
    have e := mul_le_mul hdiff (hv i) (norm_nonneg _) (abs_nonneg _)
    have f := mul_le_mul_of_nonneg_right hw' (dist_nonneg (x := u i) (y := v i))
    linarith [hd i]
  · have tri := dist_triangle (w • u i) 0 (z • v j)
    simp only [dist_zero_right, dist_zero_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hw, abs_of_nonneg hz] at tri
    have e₁ := mul_le_mul_of_nonneg_left (hu i) hw
    have e₂ := mul_le_mul_of_nonneg_left (hv j) hz
    have e₃ := mul_le_mul_of_nonneg_right hw' (sub_nonneg.mpr hrR)
    have e₄ : r*(w+z) ≤ r*|s-t| := mul_le_mul_of_nonneg_left (switch c s t he) hr
    linarith

end Annular



end Problem
