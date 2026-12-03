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

namespace ClusterQuotient

variable {X : Type*} [MetricSpace X] [DecidableEq X]

def Isolated (K : ℝ) (S A : Finset X) : Prop :=
  A ⊆ S ∧ ∃ d : ℝ,
    (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d) ∧
    ∀ x ∈ A, ∀ y ∈ S, y ∉ A → K * d ≤ dist x y

def Child (S A : Finset X) : Prop :=
  Isolated 4 S A ∧ A ≠ S ∧
    ∀ B, Isolated 4 S B → B ≠ S → A ⊆ B → B ⊆ A

structure Partition (S : Finset X) where
  cell : X → Finset X
  rep : X → X
  maximal : ∀ x ∈ S, Child S (cell x)
  own : ∀ x ∈ S, x ∈ cell x
  marked : ∀ x ∈ S, rep x ∈ cell x
  same : ∀ x ∈ S, ∀ y ∈ cell x, rep y = rep x

def Partition.Q {S : Finset X} (p : Partition S) : Finset X := S.image p.rep

theorem Partition.rep_mem_Q {S : Finset X} (p : Partition S) {x : X}
    (hx : x ∈ S) : p.rep x ∈ p.Q := Finset.mem_image_of_mem _ hx

theorem Partition.Q_subset {S : Finset X} (p : Partition S) : p.Q ⊆ S := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  exact (p.maximal x hx).1.1 (p.marked x hx)

theorem Partition.fixed {S : Finset X} (p : Partition S) {i : X}
    (hi : i ∈ p.Q) : p.rep i = i := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  exact p.same x hx _ (p.marked x hx)

theorem Partition.spread {S : Finset X} (p : Partition S) {x j : X}
    (hx : x ∈ S) (hj : j ∈ p.Q) (hne : p.rep x ≠ j) :
    ∀ u ∈ p.cell x, ∀ v ∈ p.cell x, 4 * dist u v ≤ dist (p.rep x) j := by
  obtain ⟨_, d, hd, hg⟩ := (p.maximal x hx).1
  have out : j ∉ p.cell x := fun h =>
    hne ((p.same x hx j h).symm.trans (p.fixed hj))
  intro u hu v hv
  linarith [hd u hu v hv, hg _ (p.marked x hx) j (p.Q_subset hj) out]

theorem Partition.leg {S : Finset X} (p : Partition S) {x j : X}
    (hx : x ∈ S) (hj : j ∈ p.Q) (hne : p.rep x ≠ j) :
    4 * dist x (p.rep x) ≤ dist (p.rep x) j :=
  p.spread hx hj hne x (p.own x hx) _ (p.marked x hx)

theorem Partition.no_isolated_quotient {S : Finset X} (p : Partition S)
    {T : Finset X} (hT : Isolated 12 p.Q T) (hne : T ≠ p.Q)
    {i j : X} (hi : i ∈ T) (hj : j ∈ T) : i = j := by
  classical
  by_contra hij
  obtain ⟨ht, d, hd, hg⟩ := hT
  let U := S.filter (fun x => p.rep x ∈ T)
  have memU (x : X) : x ∈ U ↔ x ∈ S ∧ p.rep x ∈ T := Finset.mem_filter
  have short (x : X) (hx : x ∈ U) : 4 * dist x (p.rep x) ≤ d := by
    obtain ⟨hs, htx⟩ := (memU x).mp hx
    by_cases he : p.rep x = i
    · exact (p.leg hs (ht hj) (by rwa [he])).trans (hd _ htx _ hj)
    · exact (p.leg hs (ht hi) he).trans (hd _ htx _ hi)
  have iso : Isolated 4 S U := by
    refine ⟨Finset.filter_subset _ _, 3*d/2, ?_, ?_⟩
    · intro x hx y hy
      have hh := hd _ ((memU x).mp hx).2 _ ((memU y).mp hy).2
      have a := dist_triangle x (p.rep x) y
      have b := dist_triangle (p.rep x) (p.rep y) y
      rw [dist_comm (p.rep y) y] at b
      linarith [short x hx, short y hy]
    · intro x hx y hys hy
      obtain ⟨hxs, hxt⟩ := (memU x).mp hx
      have hyt : p.rep y ∉ T := fun h => hy ((memU y).mpr ⟨hys, h⟩)
      have hxy : p.rep x ≠ p.rep y := fun e => hyt (e ▸ hxt)
      have a := p.leg hxs (p.rep_mem_Q hys) hxy
      have b := p.leg hys (p.rep_mem_Q hxs) hxy.symm
      rw [dist_comm (p.rep y) (p.rep x)] at b
      have c := dist_triangle (p.rep x) x (p.rep y)
      rw [dist_comm (p.rep x) x] at c
      linarith [dist_triangle x y (p.rep y), hg _ hxt _ (p.rep_mem_Q hys) hyt]
  have proper : U ≠ S := by
    intro he
    apply hne
    apply le_antisymm ht
    intro z hz
    have hzU : z ∈ U := he ▸ p.Q_subset hz
    simpa only [p.fixed hz] using ((memU z).mp hzU).2
  have his := p.Q_subset (ht hi)
  have hjs := p.Q_subset (ht hj)
  have contained : p.cell i ⊆ U := by
    intro x hx
    apply (memU x).mpr
    exact ⟨(p.maximal i his).1.1 hx, by rwa [p.same i his x hx, p.fixed (ht hi)]⟩
  have hju : j ∈ U := (memU j).mpr ⟨hjs, by rwa [p.fixed (ht hj)]⟩
  have hjc := (p.maximal i his).2.2 U iso proper contained hju
  have eq := p.same i his j hjc
  rw [p.fixed (ht hj), p.fixed (ht hi)] at eq
  exact hij eq.symm

theorem subset_doubling {S A : Set RealL2} {b : ℕ} (hAS : A ⊆ S)
    (h : DoublingAtMost S b) : DoublingAtMost A (b*b) := by
  classical
  let inc (x : A) : S := ⟨x.val, hAS x.property⟩
  intro x r hr
  obtain ⟨C, hC, hcov⟩ := h (inc x) r hr
  choose E hE he using fun c : S => h c (r/2) (half_pos hr)
  let pool := C.biUnion E
  let U := pool.filter (fun c => ∃ a : A, dist (inc a) c < r/4)
  have ex (c : S) (hc : c ∈ U) : ∃ a : A, dist (inc a) c < r/4 :=
    (Finset.mem_filter.mp hc).2
  choose m hm using ex
  let mark (z : {c // c ∈ U}) := m z.val z.property
  refine ⟨U.attach.image mark, ?_, ?_⟩
  · calc
      (U.attach.image mark).card ≤ U.attach.card := Finset.card_image_le
      _ = U.card := by simp
      _ ≤ pool.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ ∑ c ∈ C, (E c).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, b := Finset.sum_le_sum (fun c _ => hE c)
      _ = C.card*b := by simp
      _ ≤ b*b := Nat.mul_le_mul_right _ hC
  · intro y hy
    obtain ⟨c, hc, hyc⟩ := hcov (inc y) hy
    obtain ⟨z, hz, hyz⟩ := he c (inc y) hyc
    have hyz' : dist (inc y) z < r/4 := by linarith
    have hzu : z ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨c, hc, hz⟩, ⟨y, hyz'⟩⟩
    let w : {c // c ∈ U} := ⟨z, hzu⟩
    refine ⟨mark w, Finset.mem_image_of_mem mark (Finset.mem_attach _ _), ?_⟩
    change dist (inc y) (inc (m z hzu)) < r/2
    have t := dist_triangle (inc y) z (inc (m z hzu))
    rw [dist_comm z (inc (m z hzu))] at t
    linarith [hm z hzu]

end ClusterQuotient



end Problem
