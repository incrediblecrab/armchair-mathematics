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

theorem transverse_two_cover_bound {S : Set RealL2} {b : ℕ}
    (hb : DoublingAtMost S b) {I : Type*} [Fintype I] (v : I → S)
    (x : S) {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ i, dist (v i) x < 2*δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) :
    Fintype.card I ≤ b*b := by
  classical
  obtain ⟨C, hC, hcov⟩ := hb x (2*δ) (by linarith)
  have first (i : I) : ∃ e : C, dist (v i) (e : S) < δ := by
    obtain ⟨z, hz, hd⟩ := hcov (v i) (hin i)
    exact ⟨⟨z, hz⟩, by linarith⟩
  choose c hc using first
  have second (e : C) := hb (e : S) δ hδ
  choose B hB hBcov using second
  have leaf (i : I) : ∃ z : B (c i), dist (v i) (z : S) < δ/2 := by
    obtain ⟨z, hz, hd⟩ := hBcov (c i) (v i) (hc i)
    exact ⟨⟨z, hz⟩, hd⟩
  choose z hz using leaf
  let g (i : I) : (Σ e : C, ↥(B e)) := ⟨c i, z i⟩
  have inj : Function.Injective g := by
    intro i j eq
    by_contra hij
    have eqz : (z i : S) = (z j : S) :=
      congrArg (fun w : (Σ e : C, ↥(B e)) => (w.2 : S)) eq
    have h := dist_triangle (v i) (z i : S) (v j)
    rw [eqz, dist_comm (z j : S) (v j)] at h
    linarith [hz i, hz j, hsep i j hij, show dist (v i) (z j : S) < δ/2 from eqz ▸ hz i]
  calc
    Fintype.card I ≤ Fintype.card (Σ e : C, ↥(B e)) :=
      Fintype.card_le_of_injective g inj
    _ = ∑ e : C, (B e).card := by simp [Fintype.card_sigma]
    _ ≤ ∑ _e : C, b := Finset.sum_le_sum (fun e _ => hB e)
    _ ≤ b*b := by simpa using Nat.mul_le_mul_right b hC

-- For 2m balanced blocks on chords incident to one fixed endpoint, let
-- t be the squared cosine product through m blocks, and R the leaf norm.
theorem transverse_fresh_tail_obstruction {S : Set RealL2} {b m : ℕ}
    (hb : DoublingAtMost S b) (v : (Fin m → Bool) → S)
    (z : RealL2) {R t : ℝ} (hR : 0 < R) (ht : t < 1)
    (hradius : ∀ i, dist (v i).val z ^ 2 ≤ R^2*(1-t^2))
    (htails : ∀ i j, i ≠ j →
      2*R^2*(1-t) ≤ dist (v i) (v j)^2) :
    2^m ≤ b*b := by
  let δ := Real.sqrt (2*R^2*(1-t))
  have hrad : 0 < 2*R^2*(1-t) := by
    have := sub_pos.mpr ht
    positivity
  have hδ : 0 < δ := Real.sqrt_pos.2 hrad
  have hδsq : δ^2 = 2*R^2*(1-t) := Real.sq_sqrt hrad.le
  have hgap : R^2*(1-t^2) < δ^2 := by
    rw [hδsq]
    nlinarith only [mul_pos (sq_pos_of_pos hR) (sq_pos_of_pos (sub_pos.mpr ht))]
  have hz (i) : dist (v i).val z < δ := by
    by_contra! h
    exact (not_le_of_gt ((hradius i).trans_lt hgap))
      (pow_le_pow_left₀ hδ.le h 2)
  let o : Fin m → Bool := fun _ => false
  have hin (i) : dist (v i) (v o) < 2*δ := by
    change dist (v i).val (v o).val < 2*δ
    have h := dist_triangle (v i).val z (v o).val
    rw [dist_comm z (v o).val] at h
    linarith [hz i, hz o]
  have hsep (i j) (hij : i ≠ j) : δ ≤ dist (v i) (v j) := by
    by_contra! h
    have hlt := pow_lt_pow_left₀ h (dist_nonneg : 0 ≤ dist (v i) (v j)) (by decide : 2 ≠ 0)
    linarith only [hlt, hδsq, htails i j hij]
  simpa using transverse_two_cover_bound hb v (v o) hδ hin hsep



end Problem
