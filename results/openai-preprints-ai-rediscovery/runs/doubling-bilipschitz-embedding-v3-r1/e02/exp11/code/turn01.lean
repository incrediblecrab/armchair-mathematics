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

theorem reuse_packing {X : Type*} [PseudoMetricSpace X] (b : ℕ)
    (hd : ∀ x : X, ∀ R : ℝ, 0 < R →
      ∃ C : Finset X, C.card ≤ b ∧ ∀ y : X, dist y x < R →
        ∃ c ∈ C, dist y c < R / 2)
    (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∀ (x : X) (F : Finset X), (∀ y ∈ F, dist y x < (2 : ℝ)^n * r) →
      (∀ y ∈ F, ∀ z ∈ F, y ≠ z → 2*r ≤ dist y z) → F.card ≤ b^n := by
  classical
  induction n with
  | zero =>
    intro x F hball hsep
    simp only [pow_zero, one_mul] at hball
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro y hy z hz
    by_contra hne
    have ht := dist_triangle y x z
    rw [dist_comm x z] at ht
    linarith [hsep y hy z hz hne, hball y hy, hball z hz]
  | succ n ih =>
    intro x F hball hsep
    obtain ⟨C, hC, hcov⟩ := hd x ((2 : ℝ)^(n+1)*r) (by positivity)
    let piece (c : X) := F.filter (fun y => dist y c < (2 : ℝ)^n*r)
    have sub : F ⊆ C.biUnion piece := by
      intro y hy
      obtain ⟨c, hc, hyc⟩ := hcov y (hball y hy)
      refine Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hy, ?_⟩⟩
      rw [pow_succ] at hyc
      linarith
    have small (c : X) : (piece c).card ≤ b^n := by
      apply ih c
      · intro y hy
        exact (Finset.mem_filter.mp hy).2
      · intro y hy z hz
        exact hsep y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1
    calc
      F.card ≤ (C.biUnion piece).card := Finset.card_le_card sub
      _ ≤ ∑ c ∈ C, (piece c).card := by exact?
      _ ≤ ∑ _c ∈ C, b^n := Finset.sum_le_sum (fun c _ => small c)
      _ = C.card * b^n := by simp
      _ ≤ b * b^n := Nat.mul_le_mul_right _ hC
      _ = b^(n+1) := by rw [pow_succ, Nat.mul_comm]

theorem reuse_interval_coloring {ι : Type*} (L R : ι → ℝ)
    (hLR : ∀ i, L i ≤ R i) (B : ℕ) (s : Finset ι) :
    (∀ x : ℝ, (s.filter (fun j => L j ≤ x ∧ x ≤ R j)).card ≤ B) →
    ∃ f : ι → ℕ, (∀ i ∈ s, f i < B) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → L i ≤ R j → L j ≤ R i → f i ≠ f j := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  intro hd
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s L hs
    have hd' (x : ℝ) :
        ((s.erase i).filter (fun j => L j ≤ x ∧ x ≤ R j)).card ≤ B := by
      refine le_trans (Finset.card_le_card ?_) (hd x)
      intro j hj
      obtain ⟨hj', hx⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hj', hx⟩
    obtain ⟨f, hf, hdiff⟩ := ih (s.erase i) (Finset.erase_ssubset hi) hd'
    let active := s.filter (fun j => L j ≤ L i ∧ L i ≤ R j)
    have hiA : i ∈ active := Finset.mem_filter.mpr ⟨hi, le_rfl, hLR i⟩
    have hlt : ((active.erase i).image f).card < B := calc
      _ ≤ (active.erase i).card := Finset.card_image_le
      _ < active.card := Finset.card_lt_card (Finset.erase_ssubset hiA)
      _ ≤ B := hd (L i)
    have hfree : ∃ n ∈ Finset.range B, n ∉ (active.erase i).image f := by
      by_contra hn
      have sub : Finset.range B ⊆ (active.erase i).image f := by
        intro n hnB
        by_contra hnf
        exact hn ⟨n, hnB, hnf⟩
      have hh := Finset.card_le_card sub
      rw [Finset.card_range] at hh
      omega
    obtain ⟨n, hn, hnf⟩ := hfree
    have avoid (j : ι) (hj : j ∈ s) (hne : j ≠ i) (hr : L i ≤ R j) :
        n ≠ f j := by
      intro heq
      apply hnf
      exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr
        ⟨hne, Finset.mem_filter.mpr ⟨hj, hmax j hj, hr⟩⟩, heq.symm⟩
    refine ⟨fun j => if j = i then n else f j, ?_, ?_⟩
    · intro a ha
      by_cases h : a = i
      · simpa [h] using Finset.mem_range.mp hn
      · simpa [h] using hf a (Finset.mem_erase.mpr ⟨h, ha⟩)
    · intro a ha c hc hac h₁ h₂
      by_cases h : a = i
      · subst a
        simpa [Ne.symm hac] using avoid c hc (Ne.symm hac) h₁
      · by_cases h' : c = i
        · subst c
          simpa [h] using (avoid a ha h h₂).symm
        · simpa [h, h'] using hdiff a (Finset.mem_erase.mpr ⟨h, ha⟩)
            c (Finset.mem_erase.mpr ⟨h', hc⟩) hac h₁ h₂
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    exact ⟨fun _ => 0, by simp, by simp⟩



end Problem
