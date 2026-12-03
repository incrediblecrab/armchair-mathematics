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

theorem reuse_scale_sum {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set X) (h v : X → X → ℝ) (hh : ∀ x y, 0 ≤ h x y)
    (L : ℝ) (hL : 0 ≤ L)
    (labels : ∀ r : ℝ, 0 < r → ∃ l : X → E,
      ∀ x ∈ S, ∀ y ∈ S,
        (l x = l y ∨ ‖l x - l y‖ = L) ∧
        (h x y ≤ 2*r → v x y < 4*r → (l x = l y ↔ v x y < r)))
    (t : ℝ) (ht : 0 < t) (n : ℕ) :
    ∃ g : X → E, ∀ x ∈ S, ∀ y ∈ S,
      ‖g x - g y‖ ≤ L * (4^n*t) / 3 ∧
      ‖g x - g y‖ ≤ 4*L/3 * max (v x y) (h x y/2) ∧
      (t ≤ v x y → v x y < 4^n*t → h x y ≤ v x y/2 →
        L/6 * v x y ≤ ‖g x - g y‖) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    intro x hx y hy
    simp only [sub_self, norm_zero, pow_zero, one_mul]
    have hm : 0 ≤ max (v x y) (h x y / 2) :=
      (div_nonneg (hh x y) (by norm_num)).trans (le_max_right ..)
    exact ⟨by positivity, by positivity, fun a b => (not_lt_of_ge a b).elim⟩
  | succ n ih =>
    let R : ℝ := 4^n*t
    have hR : 0 < R := by dsimp [R]; positivity
    have hn : (4:ℝ)^(n+1)*t = 4*R := by dsimp [R]; ring
    obtain ⟨g, hg⟩ := ih
    obtain ⟨l, hl⟩ := labels R hR
    refine ⟨fun x => g x + R • l x, ?_⟩
    intro x hx y hy
    obtain ⟨cap, upper, lower⟩ := hg x hx y hy
    change ‖g x - g y‖ ≤ L*R/3 at cap
    obtain ⟨discrete, localMatch⟩ := hl x hx y hy
    rw [add_sub_add_comm, ← smul_sub, hn]
    have stepnorm : ‖R • (l x - l y)‖ = R * ‖l x - l y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have stepLe : ‖R • (l x - l y)‖ ≤ R*L := by
      rw [stepnorm]
      apply mul_le_mul_of_nonneg_left _ hR.le
      rcases discrete with eq | eq
      · simpa [eq] using hL
      · exact eq.le
    have tri := norm_add_le (g x - g y) (R • (l x - l y))
    have cap' : ‖g x - g y + R • (l x - l y)‖ ≤ L*(4*R)/3 := by
      linarith only [cap, stepLe, tri]
    refine ⟨cap', ?_, ?_⟩
    · by_cases eq : l x = l y
      · simpa [eq] using upper
      · have hm : R ≤ max (v x y) (h x y / 2) := by
          by_contra! hlt
          obtain ⟨vlt, hlt⟩ := max_lt_iff.mp hlt
          exact eq ((localMatch (by linarith) (by linarith)).2 vlt)
        have prod := mul_le_mul_of_nonneg_left hm hL
        linarith only [cap', prod]
    · intro tv v4 hv
      have hh' : h x y ≤ 2*R := by linarith
      have hm := localMatch hh' v4
      by_cases small : v x y < R
      · simpa [hm.2 small] using lower tv small hv
      · have ne : l x ≠ l y := fun eq => small (hm.1 eq)
        have norml := discrete.resolve_left ne
        have rev : ‖R • (l x - l y)‖ ≤
            ‖g x - g y + R • (l x - l y)‖ + ‖g x - g y‖ := by
          calc
            _ = ‖(g x - g y + R • (l x - l y)) - (g x - g y)‖ := by
              congr 1
              abel
            _ ≤ _ := norm_sub_le .. 
        rw [stepnorm, norml] at rev
        have prod := mul_le_mul_of_nonneg_left v4.le hL
        linarith only [cap, rev, prod]

noncomputable def reuseBasis {B : ℕ} (a : ℕ) : EuclideanSpace ℝ (Fin B) :=
  WithLp.toLp 2 (fun i : Fin B => if i.val = a then (1:ℝ) else 0)

theorem reuseBasis_gap {B a b : ℕ} (ha : a < B) (hb : b < B) (hne : a ≠ b) :
    ‖reuseBasis (B := B) a - reuseBasis b‖ = Real.sqrt 2 := by
  classical
  let i : Fin B := ⟨a, ha⟩
  let j : Fin B := ⟨b, hb⟩
  have ij : i ≠ j := fun e => hne (congrArg Fin.val e)
  rw [← dist_eq_norm, EuclideanSpace.dist_eq]
  congr 1
  have term (k : Fin B) :
      dist ((reuseBasis a : EuclideanSpace ℝ (Fin B)) k) ((reuseBasis b) k)^2 =
        (if k = i then (1:ℝ) else 0) + (if k = j then 1 else 0) := by
    change dist (if k.val = a then (1:ℝ) else 0) (if k.val = b then (1:ℝ) else 0)^2 = _
    have ai : k.val = a ↔ k = i := ⟨Fin.ext, fun e => congrArg Fin.val e⟩
    have bj : k.val = b ↔ k = j := ⟨Fin.ext, fun e => congrArg Fin.val e⟩
    rw [ai, bj]
    by_cases ki : k = i <;> by_cases kj : k = j
    · exact (ij (ki.symm.trans kj)).elim
    all_goals norm_num [ki, kj, Real.dist_eq]
  simp_rw [term]
  simp [Finset.sum_add_distrib]

noncomputable def reuseJoin {B : ℕ} (s : ℝ) (g : EuclideanSpace ℝ (Fin B)) :
    EuclideanSpace ℝ (Fin (B+1)) :=
  WithLp.toLp 2 (Fin.cons s (fun i => g i))

theorem reuseJoin_sq {B : ℕ} (s t : ℝ) (g f : EuclideanSpace ℝ (Fin B)) :
    dist (reuseJoin s g) (reuseJoin t f)^2 = |s-t|^2 + ‖g-f‖^2 := by
  rw [← dist_eq_norm, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Fin.sum_univ_succ]
  change dist s t ^ 2 + _ = _
  rfl



end Problem
