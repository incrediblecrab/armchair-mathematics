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

namespace DemandTest

variable {X : Type*} [PseudoMetricSpace X]

noncomputable def lengths : List (X × X) → ℝ
  | [] => 0
  | p :: t => dist p.1 p.2 + lengths t

noncomputable def gaps (x : X) (t : List (X × X)) (y : X) : ℝ :=
  match t with
  | [] => dist x y
  | p :: s => dist x p.1 + gaps p.2 s y

def Potential (A : Set (X × X)) (c : ℝ) (f : X → ℝ) : Prop :=
  (∀ x y, f y ≤ f x + dist x y) ∧
  ∀ p ∈ A, f p.2 ≤ f p.1 - c * dist p.1 p.2

def costs (A : Set (X × X)) (c : ℝ) (x y : X) : Set ℝ :=
  {w | ∃ t : List (X × X), (∀ p ∈ t, p ∈ A) ∧ w = gaps x t y - c * lengths t}

noncomputable def shortest (A : Set (X × X)) (c : ℝ) (x y : X) : ℝ :=
  sInf (costs A c x y)

theorem direct_mem (A : Set (X × X)) (c : ℝ) (x y : X) :
    dist x y ∈ costs A c x y :=
  ⟨[], by simp, by simp [gaps, lengths]⟩

theorem walk_bound {A : Set (X × X)} {c : ℝ} {f : X → ℝ}
    (hf : Potential A c f) (x y : X) (t : List (X × X))
    (ht : ∀ p ∈ t, p ∈ A) :
    f y ≤ f x + gaps x t y - c * lengths t := by
  induction t generalizing x with
  | nil => simpa [gaps, lengths] using hf.1 x y
  | cons p t ih =>
    have h₁ := hf.1 x p.1
    have h₂ := hf.2 p (ht p (by simp))
    have h₃ := ih p.2 (fun q hq => ht q (List.mem_cons_of_mem _ hq))
    simp only [gaps, lengths, mul_add]
    linarith

theorem gaps_end (s y z : X) (t : List (X × X)) :
    gaps s t z ≤ gaps s t y + dist y z := by
  induction t generalizing s with
  | nil => exact dist_triangle s y z
  | cons p t ih =>
    simp only [gaps]
    linarith [ih p.2]

theorem gaps_snoc (s z : X) (p : X × X) (t : List (X × X)) :
    gaps s (t ++ [p]) z = gaps s t p.1 + dist p.2 z := by
  induction t generalizing s with
  | nil => simp [gaps]
  | cons q t ih => simp [gaps, ih, add_assoc]

theorem lengths_snoc (p : X × X) (t : List (X × X)) :
    lengths (t ++ [p]) = lengths t + dist p.1 p.2 := by
  induction t with
  | nil => simp [lengths]
  | cons q t ih => simp [lengths, ih, add_assoc]

def NoNeg (A : Set (X × X)) (c : ℝ) : Prop :=
  ∀ x w, w ∈ costs A c x x → 0 ≤ w

theorem costs_bdd {A : Set (X × X)} {c : ℝ} (h : NoNeg A c) (s y : X) :
    BddBelow (costs A c s y) := by
  refine ⟨-dist y s, ?_⟩
  rintro w ⟨t, ht, rfl⟩
  have hn := h s _ ⟨t, ht, rfl⟩
  linarith [gaps_end s y s t]

theorem shortest_step {A : Set (X × X)} {c : ℝ} (h : NoNeg A c)
    (s x y : X) (a : ℝ)
    (ha : ∀ w ∈ costs A c s x, ∃ z ∈ costs A c s y, z ≤ w + a) :
    shortest A c s y ≤ shortest A c s x + a := by
  apply sub_le_iff_le_add.mp
  apply le_csInf ⟨_, direct_mem A c s x⟩
  intro w hw
  obtain ⟨z, hz, hz'⟩ := ha w hw
  have H := csInf_le (costs_bdd h s y) hz
  change shortest A c s y ≤ z at H
  linarith

theorem shortest_potential {A : Set (X × X)} {c : ℝ} (h : NoNeg A c) (s : X) :
    Potential A c (shortest A c s) := by
  constructor
  · intro x y
    apply shortest_step h
    rintro w ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, by linarith [gaps_end s x y t]⟩
  · intro p hp
    rw [sub_eq_add_neg]
    apply shortest_step h
    rintro w ⟨t, ht, rfl⟩
    refine ⟨_, ⟨t ++ [p], ?_, rfl⟩, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact ht q hq
      · have : q = p := by simpa using hq
        exact this ▸ hp
    · rw [gaps_snoc, lengths_snoc, dist_self]
      linarith only [mul_add c (lengths t) (dist p.1 p.2)]

theorem noNeg_iff (A : Set (X × X)) (c : ℝ) :
    NoNeg A c ↔ ∃ f, Potential A c f := by
  constructor
  · intro h
    by_cases hn : Nonempty X
    · exact ⟨_, shortest_potential h hn.some⟩
    · exact ⟨fun _ => 0, fun x => (hn ⟨x⟩).elim, fun p => (hn ⟨p.1⟩).elim⟩
  · rintro ⟨f, hf⟩ x w ⟨t, ht, rfl⟩
    linarith [walk_bound hf x x t ht]

theorem shortest_self {A : Set (X × X)} {c : ℝ} (h : NoNeg A c) (s : X) :
    shortest A c s s = 0 := by
  apply le_antisymm
  · simpa [shortest] using csInf_le (costs_bdd h s s) (direct_mem A c s s)
  · exact le_csInf ⟨_, direct_mem A c s s⟩ (h s)

theorem accept_iff {A : Set (X × X)} {c : ℝ} (h : NoNeg A c) (p : X × X) :
    NoNeg (insert p A) c ↔ c * dist p.1 p.2 ≤ shortest A c p.2 p.1 := by
  rw [noNeg_iff]
  constructor
  · rintro ⟨f, hf⟩
    have hold : Potential A c f :=
      ⟨hf.1, fun q hq => hf.2 q (Set.mem_insert_of_mem _ hq)⟩
    have hp := hf.2 p (Set.mem_insert ..)
    apply le_csInf ⟨_, direct_mem A c p.2 p.1⟩
    rintro w ⟨t, ht, rfl⟩
    linarith [walk_bound hold p.2 p.1 t ht]
  · intro hp
    have hold := shortest_potential h p.2
    refine ⟨_, hold.1, ?_⟩
    intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · rw [shortest_self h]
      linarith
    · exact hold.2 _ hq

def threeGenWalk : List (ℝ × ℝ) :=
  [(28, 0), (0, 4), (4, 5), (10, 11), (24, 28)]

theorem threeGen_negative :
    ¬ ∃ f, Potential {p | p ∈ threeGenWalk} (1/2) f := by
  rw [← noNeg_iff]
  intro h
  have hn := h 28 _ ⟨threeGenWalk, fun _ hp => hp, rfl⟩
  norm_num [threeGenWalk, gaps, lengths, Real.dist_eq] at hn

end DemandTest



end Problem
