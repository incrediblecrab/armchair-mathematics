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

-- Test whether sharing transverse directions BETWEEN different chords helps.
-- Only impose freshness along each individual root-to-leaf path.
noncomputable def transverseAvg (f : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, t => f t
  | n+1, t => (transverseAvg f n (false :: t) + transverseAvg f n (true :: t))/2

def transverseAxes {E : Type*} (u : List Bool → E) : List Bool → List E
  | [] => []
  | _ :: t => u t :: transverseAxes u t

noncomputable def transverseResidual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : List Bool → E) (w : E) : List Bool → E
  | [] => w
  | _ :: t =>
    let v := transverseResidual u w t
    v - (inner ℝ (u t) v) • u t

theorem transverse_ancestral_variance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) (p u : List Bool → E)
    (a : List Bool → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hzero : p [] = 0)
    (hm : ∀ t : List Bool, t.length < n → p (false :: t) = p t - a t • u t)
    (hp : ∀ t : List Bool, t.length < n → p (true :: t) = p t + a t • u t)
    (hu : ∀ t : List Bool, t.length < n → ‖u t‖^2 = 1)
    (ha : ∀ t : List Bool, t.length < n → (a t)^2 ≤ A)
    (hort : ∀ t : List Bool, t.length < n →
      ∀ x ∈ transverseAxes u t, inner ℝ (u t) x = 0)
    (w : E) :
    transverseAvg (fun t => (inner ℝ w (p t))^2) n [] ≤ A*‖w‖^2 := by
  have preserve (t : List Bool) (v : E)
      (hv : ∀ x ∈ transverseAxes u t, inner ℝ v x = 0) :
      inner ℝ v (transverseResidual u w t) = inner ℝ v w := by
    induction t with
    | nil => rfl
    | cons b t ih =>
      have h0 := hv (u t) (by simp [transverseAxes])
      simp only [transverseResidual, inner_sub_right, real_inner_smul_right,
        h0, mul_zero, sub_zero]
      exact ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
  have proj (v e : E) (he : ‖e‖^2 = 1) :
      ‖v - (inner ℝ e v) • e‖^2 = ‖v‖^2 - (inner ℝ e v)^2 := by
    have swap : inner ℝ v e = inner ℝ e v := by apply real_inner_comm
    conv_lhs => rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, swap, he]
    ring
  have bound (d : ℕ) (t : List Bool) (ht : t.length + d ≤ n) :
      transverseAvg (fun l => (inner ℝ w (p l))^2) d t ≤
        (inner ℝ w (p t))^2 + A*‖transverseResidual u w t‖^2 := by
    induction d generalizing t with
    | zero => exact le_add_of_nonneg_right (mul_nonneg hA (sq_nonneg _))
    | succ d ih =>
      have ht' : t.length < n := by omega
      have hlen (b : Bool) : (b::t).length + d ≤ n := by
        simp only [List.length_cons]; omega
      have h₁ := ih (false :: t) (hlen false)
      have h₂ := ih (true :: t) (hlen true)
      have hdot : inner ℝ (u t) (transverseResidual u w t) = inner ℝ w (u t) :=
        (preserve t (u t) (hort t ht')).trans (by apply real_inner_comm)
      have hpy := proj (transverseResidual u w t) (u t) (hu t ht')
      rw [hdot] at hpy
      simp only [hm t ht', hp t ht', transverseResidual, inner_sub_right,
        inner_add_right, real_inner_smul_right, hdot, hpy] at h₁ h₂
      rw [transverseAvg]
      nlinarith only [h₁, h₂,
        mul_le_mul_of_nonneg_right (ha t ht') (sq_nonneg (inner ℝ w (u t)))]
  simpa [hzero, transverseResidual] using bound n [] (by simp)

theorem transverse_cap_probe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p z : E} {R : ℝ} (hR : 0 < R)
    (hp : ‖p‖ = R) (hz : dist p z < 3*R/4) :
    R/2 ≤ inner ℝ (‖z‖⁻¹ • z) p := by
  have hn : 0 < ‖z‖ := by
    by_contra! h
    have hzero := norm_eq_zero.mp (le_antisymm h (norm_nonneg z))
    subst z
    rw [dist_zero_right, hp] at hz
    linarith
  have swap : inner ℝ p z = inner ℝ z p := by apply real_inner_comm
  have heq : dist p z ^ 2 = R^2 + ‖z‖^2 - 2*inner ℝ z p := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hp, swap]
    ring
  have hd := pow_le_pow_left₀ dist_nonneg hz.le 2
  rw [heq] at hd
  rw [real_inner_smul_left]
  calc
    R/2 ≤ (inner ℝ z p)/‖z‖ := (le_div_iff₀ hn).2 (by
      nlinarith only [hd, sq_nonneg (‖z‖-R/2), sq_nonneg R])
    _ = _ := by ring

-- A 3R-ball contains the whole R-sphere if centred at any leaf.
-- Two intrinsic doubling covers therefore furnish such C with card ≤ b².
theorem transverse_ancestral_cover_cost {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) (p : List Bool → E)
    (C : Finset E) {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (hradius : ∀ t : List Bool, t.length = n → ‖p t‖ = R)
    (hcover : ∀ t : List Bool, t.length = n → ∃ z ∈ C, dist (p t) z < 3*R/4)
    (hvar : ∀ w : E,
      transverseAvg (fun t => (inner ℝ w (p t))^2) n [] ≤ A*‖w‖^2) :
    R^2 ≤ 4*(C.card : ℝ)*A := by
  classical
  let F (z : E) (t : List Bool) := (inner ℝ (‖z‖⁻¹ • z) (p t))^2
  have lower (d : ℕ) (t : List Bool) (ht : t.length + d = n) :
      (R/2)^2 ≤ ∑ z ∈ C, transverseAvg (F z) d t := by
    induction d generalizing t with
    | zero =>
      have ht' : t.length = n := by simpa using ht
      obtain ⟨z, hz, hd⟩ := hcover t ht'
      have h := transverse_cap_probe hR (hradius t ht') hd
      exact (pow_le_pow_left₀ (by linarith : 0 ≤ R/2) h 2).trans
        (Finset.single_le_sum (f := fun y => F y t) (fun y _ => sq_nonneg _) hz)
    | succ d ih =>
      have hlen (b : Bool) : (b::t).length + d = n := by
        simp only [List.length_cons]; omega
      have h₁ := ih (false :: t) (hlen false)
      have h₂ := ih (true :: t) (hlen true)
      simp only [transverseAvg, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
      linarith only [h₁, h₂]
  have upper (z : E) : transverseAvg (F z) n [] ≤ A := by
    have hn : ‖‖z‖⁻¹ • z‖ ≤ 1 := by
      by_cases hz : z = 0
      · simp [hz]
      · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        simp [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hpos.ne']
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    exact (hvar _).trans (by nlinarith only [mul_le_mul_of_nonneg_left hsq hA])
  have h : (R/2)^2 ≤ (C.card : ℝ)*A := calc
    _ ≤ _ := lower n [] (by simp)
    _ ≤ ∑ _z ∈ C, A := Finset.sum_le_sum (fun z _ => upper z)
    _ = _ := by simp
  nlinarith only [h]



end Problem
