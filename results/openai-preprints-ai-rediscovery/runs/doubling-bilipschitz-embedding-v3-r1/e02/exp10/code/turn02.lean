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

noncomputable def clippedCellDepth {X : Type*} [PseudoMetricSpace X]
    (t : ℝ) (C : Set X) (x : X) : ℝ :=
  sInf (insert t ((fun z : X => dist x z) '' Cᶜ))

theorem le_clippedCellDepth_iff {X : Type*} [PseudoMetricSpace X]
    (t : ℝ) (C : Set X) (x : X) (a : ℝ) :
    a ≤ clippedCellDepth t C x ↔ a ≤ t ∧ ∀ z, z ∉ C → a ≤ dist x z := by
  let A : Set ℝ := insert t ((fun z : X => dist x z) '' Cᶜ)
  have hb : BddBelow A := by
    refine ⟨min t 0, ?_⟩
    rintro u (rfl | ⟨z, _, rfl⟩)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans dist_nonneg
  change a ≤ sInf A ↔ _
  constructor
  · intro h
    exact ⟨h.trans (csInf_le hb (Or.inl rfl)), fun z hz =>
      h.trans (csInf_le hb (Or.inr ⟨z, hz, rfl⟩))⟩
  · rintro ⟨ht, hd⟩
    apply le_csInf (show A.Nonempty from ⟨t, Or.inl rfl⟩)
    rintro u (rfl | ⟨z, hz, rfl⟩)
    · exact ht
    · exact hd z hz

theorem clippedCellDepth_lip {X : Type*} [PseudoMetricSpace X]
    (t : ℝ) (C : Set X) (x y : X) :
    |clippedCellDepth t C x - clippedCellDepth t C y| ≤ dist x y := by
  have one (p q : X) : clippedCellDepth t C p - dist p q ≤ clippedCellDepth t C q := by
    obtain ⟨ht, hd⟩ := (le_clippedCellDepth_iff t C p _).mp le_rfl
    apply (le_clippedCellDepth_iff ..).mpr
    constructor
    · linarith [show 0 ≤ dist p q from dist_nonneg]
    · intro z hz
      linarith [hd z hz, dist_triangle p q z]
  have h := one y x
  rw [dist_comm y x] at h
  exact abs_le.mpr ⟨by linarith, by linarith [one x y]⟩

theorem partition_padded_radii (M : ℕ) (u : Fin M → ℝ) (s t : ℝ) (ht : 0 < t) :
    ∃ good : Finset (Fin (2*M)), M ≤ good.card ∧
      ∀ j ∈ good, ∀ i, t ≤ |u i - (s + 4*(j.val : ℝ)*t)| := by
  classical
  let bad (i : Fin M) := Finset.univ.filter
    (fun j : Fin (2*M) => |u i - (s + 4*(j.val : ℝ)*t)| < t)
  have single (i : Fin M) : (bad i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    have H (a b : Fin (2*M)) (ha : a ∈ bad i) (hb : b ∈ bad i)
        (hab : a.val < b.val) : False := by
      have hgap : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
        exact_mod_cast (show a.val + 1 ≤ b.val from hab)
      have h1 : |u i - (s + 4*(a.val : ℝ)*t)| < t := (Finset.mem_filter.mp ha).2
      have h2 : |u i - (s + 4*(b.val : ℝ)*t)| < t := (Finset.mem_filter.mp hb).2
      nlinarith only [(abs_lt.mp h1).2, (abs_lt.mp h2).1,
        mul_le_mul_of_nonneg_right hgap ht.le, ht]
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact H _ _ hj hk h
    · exact H _ _ hk hj h
  let B := Finset.univ.biUnion bad
  have hB : B.card ≤ M := calc
    B.card ≤ ∑ i : Fin M, (bad i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin M, 1 := Finset.sum_le_sum (fun i _ => single i)
    _ = M := by simp
  refine ⟨Finset.univ \ B, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · intro j hj i
    by_contra! h
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)



end Problem
