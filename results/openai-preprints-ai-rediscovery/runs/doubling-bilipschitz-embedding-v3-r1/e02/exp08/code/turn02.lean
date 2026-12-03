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

def parallelDisk_scale (n : ℕ) : ℝ := 4 / (2 : ℝ) ^ n

theorem parallelDisk_scale_pos (n : ℕ) : 0 < parallelDisk_scale n := by
  unfold parallelDisk_scale
  positivity

theorem parallelDisk_scale_add (n i : ℕ) :
    parallelDisk_scale (n + i) = parallelDisk_scale n / (2 : ℝ) ^ i := by
  simp only [parallelDisk_scale, pow_add, div_div]

theorem parallelDisk_scale_anti : Antitone parallelDisk_scale := by
  apply antitone_nat_of_succ_le
  intro n
  rw [parallelDisk_scale_add, pow_one]
  linarith [parallelDisk_scale_pos n]

theorem parallelDisk_extend {X : Type*} [MetricSpace X] (δ : ℝ) (hδ : 0 < δ)
    (A B : Finset X)
    (hB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → δ ≤ dist u v) :
    ∃ C : Finset X, B ⊆ C ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → δ ≤ dist u v) ∧
      ∀ x ∈ A, ∃ y ∈ C, dist x y < δ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨B, fun _ h => h, hB, by simp⟩
  | insert x A hx ih =>
    obtain ⟨C, hBC, hC, hcov⟩ := ih
    by_cases hnear : ∃ y ∈ C, dist x y < δ
    · refine ⟨C, hBC, hC, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hnear
      · exact hcov z hz
    · have hgap (y : X) (hy : y ∈ C) : δ ≤ dist x y :=
        le_of_not_gt fun h => hnear ⟨y, hy, h⟩
      refine ⟨insert x C, fun z hz => Finset.mem_insert_of_mem (hBC hz), ?_, ?_⟩
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact (huv rfl).elim
          · exact hgap v hv
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · simpa only [dist_comm u x] using hgap u hu
          · exact hC u hu v hv huv
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨x, Finset.mem_insert_self .., by simpa using hδ⟩
        · obtain ⟨y, hy, hzy⟩ := hcov z hz
          exact ⟨y, Finset.mem_insert_of_mem hy, hzy⟩

theorem parallelDisk_nets (X : Type*) [MetricSpace X] [Fintype X] :
    ∃ net : ℕ → Finset X, Monotone net ∧
      (∀ n, ∀ u ∈ net n, ∀ v ∈ net n, u ≠ v → parallelDisk_scale n ≤ dist u v) ∧
      ∀ n (x : X), ∃ y ∈ net n, dist x y < parallelDisk_scale n := by
  classical
  let sep (n : ℕ) (C : Finset X) :=
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v → parallelDisk_scale n ≤ dist u v
  let cov (n : ℕ) (C : Finset X) :=
    ∀ x : X, ∃ y ∈ C, dist x y < parallelDisk_scale n
  have step (n : ℕ) (B : Finset X) :
      ∃ C : Finset X, sep n C ∧ cov n C ∧ (sep n B → B ⊆ C) := by
    by_cases h : sep n B
    · obtain ⟨C, hBC, hC, hc⟩ := parallelDisk_extend _ (parallelDisk_scale_pos n)
        Finset.univ B h
      exact ⟨C, hC, fun x => hc x (Finset.mem_univ _), fun _ => hBC⟩
    · obtain ⟨C, _, hC, hc⟩ := parallelDisk_extend _ (parallelDisk_scale_pos n)
        Finset.univ (∅ : Finset X) (by simp)
      exact ⟨C, hC, fun x => hc x (Finset.mem_univ _), fun h' => (h h').elim⟩
  choose grow hs hc he using step
  let net (n : ℕ) : Finset X := Nat.rec (grow 0 ∅) (fun i B => grow (i+1) B) n
  have hn (n : ℕ) : sep n (net n) ∧ cov n (net n) := by
    cases n with
    | zero => exact ⟨hs 0 ∅, hc 0 ∅⟩
    | succ i => exact ⟨hs (i+1) (net i), hc (i+1) (net i)⟩
  refine ⟨net, ?_, fun n => (hn n).1, fun n => (hn n).2⟩
  apply monotone_nat_of_le_succ
  intro n
  apply he (n+1) (net n)
  intro u hu v hv huv
  exact (parallelDisk_scale_anti (Nat.le_succ n)).trans ((hn n).1 u hu v hv huv)

theorem parallelDisk_scale_small (d : ℝ) (hd : 0 < d) :
    ∃ n, parallelDisk_scale n ≤ d := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / d)
  have hp (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [show 0 ≤ (k : ℝ) by positivity]
  refine ⟨n, (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).2 ?_⟩
  have h := (div_lt_iff₀ hd).mp hn
  calc
    4 ≤ (n : ℝ) * d := h.le
    _ ≤ (2 : ℝ)^n * d := mul_le_mul_of_nonneg_right (by linarith [hp n]) hd.le
    _ = _ := mul_comm ..

theorem parallelDisk_birth (X : Type*) [MetricSpace X] [Fintype X] :
    ∃ j : X → ℕ,
      (∀ n (x : X), ∃ y, j y ≤ n ∧ dist x y < parallelDisk_scale n) ∧
      ∀ n (x y : X), j x ≤ n → j y ≤ n → x ≠ y →
        parallelDisk_scale n ≤ dist x y := by
  classical
  obtain ⟨net, hmono, hsep, hcov⟩ := parallelDisk_nets X
  have exhaust (x : X) : ∃ n, x ∈ net n := by
    have isolate (A : Finset X) :
        ∃ d : ℝ, 0 < d ∧ ∀ y ∈ A, y ≠ x → d ≤ dist x y := by
      induction A using Finset.induction_on with
      | empty => exact ⟨1, by norm_num, by simp⟩
      | insert z A hz ih =>
        obtain ⟨d, hd, h⟩ := ih
        by_cases he : z = x
        · subst z
          exact ⟨d, hd, fun y hy hyx => h y ((Finset.mem_insert.mp hy).resolve_left hyx) hyx⟩
        · refine ⟨min d (dist x z), lt_min hd (dist_pos.mpr (Ne.symm he)), ?_⟩
          intro y hy hyx
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact min_le_right .. 
          · exact (min_le_left ..).trans (h y hy hyx)
    obtain ⟨d, hd, hi⟩ := isolate Finset.univ
    obtain ⟨n, hn⟩ := parallelDisk_scale_small d hd
    obtain ⟨y, hy, hxy⟩ := hcov n x
    have he : y = x := by
      by_contra hne
      exact (not_lt_of_ge ((hi y (Finset.mem_univ _) hne).trans' hn)) hxy
    exact ⟨n, he ▸ hy⟩
  let j (x : X) := Nat.find (exhaust x)
  have hiff (x : X) (n : ℕ) : j x ≤ n ↔ x ∈ net n :=
    ⟨fun h => hmono h (Nat.find_spec (exhaust x)), fun h => Nat.find_min' (exhaust x) h⟩
  refine ⟨j, ?_, ?_⟩
  · intro n x
    obtain ⟨y, hy, hxy⟩ := hcov n x
    exact ⟨y, (hiff y n).2 hy, hxy⟩
  · intro n x y hx hy
    exact hsep n x ((hiff x n).1 hx) y ((hiff y n).1 hy)



end Problem
