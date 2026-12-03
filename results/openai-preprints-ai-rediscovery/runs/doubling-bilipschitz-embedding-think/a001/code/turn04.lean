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

-- library carried over from doubling-bilipschitz-embedding-v3-r1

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

-- from e02/library/l02
open Problem

theorem prism_pack_labels {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {ι : Type*} (p : ι → S) (r : ℝ) (hr : 0 < r)
    (n : ℕ) (x : S) (A : Finset ι)
    (hball : ∀ i ∈ A, dist (p i) x < (2 : ℝ)^n * r)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2*r ≤ dist (p i) (p j)) :
    A.card ≤ b^n := by
  classical
  induction n generalizing x A with
  | zero =>
    simp only [pow_zero, one_mul] at hball ⊢
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    have T := dist_triangle (p i) x (p j)
    rw [dist_comm x (p j)] at T
    linarith [hsep i hi j hj hij, hball i hi, hball j hj]
  | succ n ih =>
    obtain ⟨C, hC, hc⟩ := hb x ((2 : ℝ)^(n+1)*r) (by positivity)
    let B (c : S) := A.filter (fun i => dist (p i) c < (2 : ℝ)^n*r)
    have hsub : A ⊆ C.biUnion B := by
      intro i hi
      obtain ⟨c, hcC, hpc⟩ := hc (p i) (hball i hi)
      apply Finset.mem_biUnion.mpr
      refine ⟨c, hcC, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
      rw [pow_succ] at hpc
      linarith
    have hB (c : S) : (B c).card ≤ b^n := by
      apply ih c (B c)
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
      · intro i hi j hj hne
        exact hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
    calc
      A.card ≤ (C.biUnion B).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ C, (B c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, b^n := Finset.sum_le_sum (fun c _ => hB c)
      _ ≤ b^(n+1) := by
        simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_right (b^n) hC

theorem prism_dyadic_direction_cap {S : Set RealL2} {b : ℕ}
    (hb : DoublingAtMost S b) {ι : Type*} (I : Finset ι)
    (p q : ι → S) (L : ι → ℝ) (z : RealL2) (s : ℝ) (hs : 0 < s)
    (hL : ∀ i ∈ I, s ≤ L i ∧ L i < 2*s)
    (g : ι → S → ℝ)
    (hg : ∀ i ∈ I, ∀ u v : S, g i u - g i v ≤ dist u v)
    (hfar : ∀ i ∈ I, L i / 2 ≤ g i (p i))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → g i (p j) ≤ L j / 4)
    (hp : ∀ i ∈ I, dist (p i : RealL2) z ≤ 5*L i/4)
    (hq : ∀ i ∈ I, dist (q i : RealL2) z ≤ 3*L i/4) :
    I.card ≤ b^5 := by
  classical
  by_cases hI : I = ∅
  · simp [hI]
  obtain ⟨o, ho⟩ := Finset.nonempty_iff_ne_empty.mpr hI
  apply prism_pack_labels hb p (s/8) (by positivity) 5 (q o) I
  · intro i hi
    change dist (p i : RealL2) (q o : RealL2) < _
    have ht := dist_triangle (p i : RealL2) z (q o : RealL2)
    rw [dist_comm z (q o : RealL2)] at ht
    linarith only [ht, hp i hi, hq o ho, (hL i hi).2, (hL o ho).2]
  · intro i hi j hj hij
    have H := hg j hj (p j) (p i)
    rw [dist_comm (p j) (p i)] at H
    linarith only [H, hg i hi (p i) (p j), hfar i hi, hfar j hj,
      hcross i hi j hj hij, hcross j hj i hi (Ne.symm hij),
      (hL i hi).1, (hL j hj).1]

theorem prism_atom_scale_cap {ι : Type*} (I : Finset ι) (u N : ℕ)
    (bands : Fin u → Finset ι) (m : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcover : ∀ i ∈ I, ∃ t, i ∈ bands t)
    (hN : ∀ t, (bands t).card ≤ N) (hm : ∀ i ∈ I, m i ≤ M) :
    ∑ i ∈ I, m i ≤ ((u*N : ℕ) : ℝ)*M := by
  classical
  have hsub : I ⊆ Finset.univ.biUnion bands := by
    intro i hi
    obtain ⟨t, ht⟩ := hcover i hi
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩
  have hc : I.card ≤ u*N := calc
    I.card ≤ (Finset.univ.biUnion bands).card := Finset.card_le_card hsub
    _ ≤ ∑ t : Fin u, (bands t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin u, N := Finset.sum_le_sum (fun t _ => hN t)
    _ = u*N := by simp [nsmul_eq_mul]
  calc
    ∑ i ∈ I, m i ≤ ∑ _i ∈ I, M := Finset.sum_le_sum hm
    _ = (I.card : ℝ)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hM

-- from e02/library/l03
theorem transverse_fresh_leg_geometry {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) (h : ℝ) (o : E) (ho : ‖o‖^2 = 1)
    (p e : I → ℕ → E)
    (hstart : ∀ i, p i 0 = o)
    (hstep : ∀ i n, n < m+m → p i (n+1) = p i n + e i n)
    (hsize : ∀ i n, n < m+m → ‖e i n‖^2 = h^2 * ‖p i n‖^2)
    (hpast : ∀ i j n, n < m+m → inner ℝ (p i n) (e j n) = 0)
    (hroot : ∀ i n, n < m+m → inner ℝ o (e i n) = 0)
    (htail : ∀ i j, i ≠ j → ∀ n, m ≤ n → n < m+m →
      inner ℝ (e i n) (e j n) = 0) :
    (∀ i, dist (p i (m+m)) o ^ 2 = (1+h^2)^(m+m) - 1) ∧
    (∀ i j, i ≠ j →
      dist (p i (m+m)) (p j (m+m)) ^ 2 =
        dist (p i m) (p j m) ^ 2 + 2*((1+h^2)^(m+m) - (1+h^2)^m)) := by
  have swap (x y : E) : inner ℝ y x = inner ℝ x y := by apply real_inner_comm
  have flip {x y : E} (hxy : inner ℝ x y = 0) : inner ℝ y x = 0 :=
    (swap x y).trans hxy
  have subSq (x y : E) : dist x y ^ 2 = ‖x‖^2 + ‖y‖^2 - 2*inner ℝ x y := by
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right, swap x y]
    ring
  have len (i : I) (n : ℕ) (hn : n ≤ m+m) : ‖p i n‖^2 = (1+h^2)^n := by
    induction n with
    | zero => simp [hstart, ho]
    | succ n ih =>
      have hn' : n < m+m := by omega
      have ort := hpast i i n hn'
      have py : ‖p i n + e i n‖^2 = ‖p i n‖^2 + ‖e i n‖^2 := by
        simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
          ort, flip ort, add_zero, zero_add]
      rw [hstep i n hn', py, hsize i n hn', ih hn'.le, pow_succ]
      ring
  have rootIP (i : I) (n : ℕ) (hn : n ≤ m+m) : inner ℝ (p i n) o = 1 := by
    induction n with
    | zero => rw [hstart, real_inner_self_eq_norm_sq, ho]
    | succ n ih =>
      have hn' : n < m+m := by omega
      rw [hstep i n hn', inner_add_left, flip (hroot i n hn'), add_zero, ih hn'.le]
  have tailIP (i j : I) (hij : i ≠ j) (n : ℕ) (hn : n ≤ m) :
      inner ℝ (p i (m+n)) (p j (m+n)) = inner ℝ (p i m) (p j m) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : m+n < m+m := by omega
      have ht := htail i j hij (m+n) (by omega) hn'
      rw [Nat.add_succ, hstep i (m+n) hn', hstep j (m+n) hn']
      simp only [inner_add_left, inner_add_right, hpast i j _ hn',
        flip (hpast j i _ hn'), ht, add_zero, zero_add]
      exact ih (by omega)
  constructor
  · intro i
    rw [subSq, len i _ le_rfl, ho, rootIP i _ le_rfl]
    ring
  · intro i j hij
    rw [subSq, subSq (p i m) (p j m), tailIP i j hij m le_rfl,
      len i _ le_rfl, len j _ le_rfl, len i m (by omega), len j m (by omega)]
    ring

-- from e02/library/l04
open Problem
open MeasureTheory
open scoped ENNReal

theorem parallelDisk_common_slice {X V Y : Type*} [Fintype X]
    [PseudoMetricSpace V] [MeasurableSpace V]
    (μ : Measure V) (o : V) (t : ℝ) (R : X → ℝ) (hR : ∀ x, t ≤ R x)
    (put : X → V → Y) (G : Set Y)
    (hloss : (∑ x : X, μ {v : V | dist v o ≤ R x ∧ put x v ∉ G}) <
      μ (Metric.ball o t)) :
    ∃ v ∈ Metric.ball o t, ∀ x, put x v ∈ G := by
  classical
  let bad (x : X) : Set V := {v | dist v o ≤ R x ∧ put x v ∉ G}
  let B (A : Finset X) : Set V := {v | ∃ x ∈ A, v ∈ bad x}
  have hub (A : Finset X) : μ (B A) ≤ ∑ x ∈ A, μ (bad x) := by
    induction A using Finset.induction_on with
    | empty => simp [B]
    | insert x A hx ih =>
      have hsub : B (insert x A) ⊆ bad x ∪ B A := by
        intro v hv
        obtain ⟨y, hy, hvy⟩ := hv
        rcases Finset.mem_insert.mp hy with he | hy'
        · exact Or.inl (by simpa only [he] using hvy)
        · exact Or.inr ⟨y, hy', hvy⟩
      calc
        μ (B (insert x A)) ≤ μ (bad x ∪ B A) := measure_mono hsub
        _ ≤ μ (bad x) + μ (B A) := measure_union_le _ _
        _ ≤ _ := by
          rw [Finset.sum_insert hx]
          exact add_le_add le_rfl ih
  by_contra hno
  have hsub : Metric.ball o t ⊆ B Finset.univ := by
    intro v hv
    by_contra hn
    apply hno
    refine ⟨v, hv, fun x => ?_⟩
    by_contra hx
    exact hn ⟨x, Finset.mem_univ x, (Metric.mem_ball.mp hv).le.trans (hR x), hx⟩
  exact (not_le_of_gt hloss) ((measure_mono hsub).trans (hub Finset.univ))

theorem parallelDisk_conull_restrict {S : Set RealL2} [Fintype S] {V Y : Type*}
    [PseudoMetricSpace V] [MeasurableSpace V] [PseudoMetricSpace Y]
    (μ : Measure V) (o : V) (hpos : ∀ t : ℝ, 0 < t → 0 < μ (Metric.ball o t))
    (R : S → ℝ) (hR : ∀ x, 0 < R x)
    (put : S → V → Y) (hslice : ∀ v x y, dist (put x v) (put y v) = dist x y)
    (G : Set Y)
    (hnull : (∑ x : S, μ {v : V | dist v o ≤ R x ∧ put x v ∉ G}) = 0)
    (k : ℕ) (f : G → EuclideanSpace ℝ (Fin k))
    (a D : ℝ) (ha : 0 < a) (hD : 1 ≤ D)
    (hf : ∀ x y : G, a * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ D * a * dist x y) :
    AdmitsBiLipschitzEmbedding S k := by
  classical
  have hmin (A : Finset S) : ∃ t : ℝ, 0 < t ∧ ∀ x ∈ A, t ≤ R x := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | insert x A hx ih =>
      obtain ⟨t, ht, h⟩ := ih
      refine ⟨min t (R x), lt_min ht (hR x), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with he | hy'
      · rw [he]
        exact min_le_right ..
      · exact (min_le_left ..).trans (h y hy')
  obtain ⟨t, ht, h⟩ := hmin Finset.univ
  obtain ⟨v, _, hv⟩ := parallelDisk_common_slice μ o t R
    (fun x => h x (Finset.mem_univ x)) put G (by rw [hnull]; exact hpos t ht)
  let g (x : S) : G := ⟨put x v, hv x⟩
  refine ⟨fun x => f (g x), a, ha, D, hD, ?_⟩
  intro x y
  have he : dist (g x) (g y) = dist x y := hslice v x y
  simpa only [he] using hf (g x) (g y)

-- from e02/library/l05
theorem partition_residual_identity
    {J I E : Type*} [Fintype J] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v u : E) (w z : J → I → ℝ)
    (hw : (∑ j, ∑ i, (w j i)^2) = 1) (hz : (∑ j, ∑ i, (z j i)^2) = 1) :
    (∑ j, ∑ i, ‖w j i • v - z j i • u‖^2) =
      ‖v - u‖^2 + (∑ j, ∑ i, (w j i - z j i)^2) * inner ℝ v u := by
  have term (j : J) (i : I) :
      ‖w j i • v - z j i • u‖^2 =
        (w j i)^2 * (‖v‖^2 - inner ℝ v u) +
        (z j i)^2 * (‖u‖^2 - inner ℝ v u) +
        (w j i - z j i)^2 * inner ℝ v u := by
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [term]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hw, hz, one_mul, norm_sub_sq_real]
  ring

-- from e02/library/l06
theorem grid_color_energy (l : List ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hp : l.Pairwise (fun x y => 4 * |y| ≤ |x|))
    (hbound : ∀ x ∈ l, |x| ≤ M) :
    |l.sum| ≤ (4/3 : ℝ) * M ∧
    (l.map (fun x => x^2)).sum ≤ (16/15 : ℝ) * M^2 ∧
    (5/12 : ℝ) * (l.map (fun x => x^2)).sum ≤ l.sum^2 ∧
    l.sum^2 ≤ (5/3 : ℝ) * (l.map (fun x => x^2)).sum := by
  induction l generalizing M with
  | nil =>
    simp only [List.sum_nil, List.map_nil, abs_zero]
    exact ⟨by positivity, by positivity, by norm_num, by norm_num⟩
  | cons x l ih =>
    obtain ⟨htail, hpair⟩ := List.pairwise_cons.mp hp
    have hx := hbound x (by simp)
    obtain ⟨hs, hq, _, hu⟩ := ih (|x| / 4) (by positivity) hpair
      (fun y hy => by linarith only [htail y hy])
    have hs' : |l.sum| ≤ |x| / 3 := by linarith only [hs]
    have ht : |x| ≤ |x + l.sum| + |l.sum| := by
      calc
        |x| = |(x + l.sum) + (-l.sum)| := by congr 1 <;> ring
        _ ≤ |x + l.sum| + |l.sum| := by
          simpa only [abs_neg] using abs_add_le (x + l.sum) (-l.sum)
    have hgap := pow_le_pow_left₀
      (by positivity : 0 ≤ (2/3 : ℝ) * |x|)
      (show (2/3 : ℝ) * |x| ≤ |x + l.sum| by linarith only [hs', ht]) 2
    have hm := pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hcross : x * l.sum ≤ |x| * (|x| / 3) := calc
      x * l.sum ≤ |x * l.sum| := le_abs_self _
      _ = |x| * |l.sum| := abs_mul _ _
      _ ≤ |x| * (|x| / 3) := mul_le_mul_of_nonneg_left hs' (abs_nonneg x)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨(abs_add_le x l.sum).trans (by linarith only [hs', hx]), ?_, ?_, ?_⟩
    · nlinarith only [hq, hm, sq_abs x]
    · nlinarith only [hq, hgap, sq_abs x, sq_abs (x + l.sum)]
    · nlinarith only [hu, hcross, sq_abs x]

-- from e02/library/l07
theorem gauss_fine_first_bound (r e : ℕ → ℝ) (m n : ℕ) (α ε δ : ℝ)
    (hα1 : α ≤ 1) (hε : 0 ≤ ε) (hr : ∀ i, 0 ≤ r i)
    (drift : ∀ i < m, r (i+1) ≤ (1-α)*r i + α*ε)
    (small : ∀ i < m, e i ≤ δ)
    (pay : ∀ i, r (i+1)^2 + e i ≤ r i^2) :
    (∑ i ∈ Finset.range (m+n), e i) ≤ (m : ℝ)*δ + ((1-α)^m*r 0 + ε)^2 := by
  have R : ∀ k ≤ m, r k ≤ (1-α)^k*r 0 + ε := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [pow_zero, one_mul] using (show r 0 ≤ r 0 + ε by linarith)
    | succ k ih =>
      intro hk
      have s := drift k (by omega)
      have t := mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr hα1)
      rw [pow_succ]
      nlinarith only [s, t]
  have smallsum : (∑ i ∈ Finset.range m, e i) ≤ (m : ℝ)*δ := by
    calc
      _ ≤ ∑ _i ∈ Finset.range m, δ :=
        Finset.sum_le_sum fun i hi => small i (Finset.mem_range.mp hi)
      _ = _ := by simp [nsmul_eq_mul]
  have T (k : ℕ) : (∑ i ∈ Finset.range (m+k), e i) + (r (m+k))^2 ≤
      (∑ i ∈ Finset.range m, e i) + (r m)^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, Finset.sum_range_succ]
      linarith only [ih, pay (m+k)]
  have K := pow_le_pow_left₀ (hr m) (R m le_rfl) 2
  linarith only [T n, K, smallsum, sq_nonneg (r (m+n))]

private theorem sparse_scale_nets {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) (C : ℝ) (hC : 0 ≤ C)
    (m : ℕ) (hm : 2 * C < (2 : ℝ)^m) :
    ∃ G : Finset (S × S), G.card ≤ Fintype.card S * b^m ∧
      ∀ t : ℝ, 0 < t → ∃ N : Finset S,
        (∀ x : S, ∃ u ∈ N, dist x u ≤ t) ∧
        ∀ u ∈ N, ∀ v ∈ N, u ≠ v → dist u v ≤ C*t →
          (u,v) ∈ G ∨ (v,u) ∈ G := by
  classical
  let Good (G : Finset (S × S)) (A : Finset S) : Prop :=
    ∀ t : ℝ, 0 < t → ∃ N : Finset S,
      (∀ x : S, ∃ u ∈ N, dist x u ≤ t) ∧
      ∀ u ∈ N, ∀ v ∈ N, u ≠ v → dist u v ≤ C*t →
        (u ∈ A ∧ v ∈ A) ∨ (u,v) ∈ G ∨ (v,u) ∈ G
  have grow : ∀ (n : ℕ) (A : Finset S) (δ : ℝ), A.Nonempty →
      Fintype.card S = A.card + n →
      (∀ x : S, ∃ u ∈ A, dist x u ≤ δ) →
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → δ ≤ dist u v) →
      ∃ G : Finset (S × S), G.card ≤ n * b^m ∧ Good G A := by
    intro n
    induction n with
    | zero =>
      intro A δ _ hcount _ _
      have hall : A = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
          rw [Finset.card_univ]
          omega)
      refine ⟨∅, by simp, fun t ht => ⟨A, ?_, ?_⟩⟩
      · intro x
        exact ⟨x, by simp [hall], by simpa only [dist_self] using ht.le⟩
      · exact fun u hu v hv _ _ => Or.inl ⟨hu,hv⟩
    | succ n ih =>
      intro A δ hA hcount hcov hsep
      obtain ⟨w,hw⟩ : ∃ w : S, w ∉ A := by
        by_contra! hall
        have he : A = Finset.univ := Finset.ext (fun x => by simp [hall x])
        rw [he, Finset.card_univ] at hcount
        omega
      choose a ha hmin using fun x : S => Finset.exists_min_image A (dist x) hA
      obtain ⟨p,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset S)
        (fun x => dist x (a x)) ⟨w, Finset.mem_univ _⟩
      let r := dist p (a p)
      have toR (x : S) : dist x (a x) ≤ r := hmax x (Finset.mem_univ _)
      have hw' : w ≠ a w := by
        intro he
        exact hw (by simpa only [← he] using ha w)
      have hr : 0 < r := (dist_pos.mpr hw').trans_le (toR w)
      have hpr (v : S) (hv : v ∈ A) : r ≤ dist p v := hmin p v hv
      have hpA : p ∉ A := by
        intro h
        have H := hpr p h
        rw [dist_self] at H
        exact (not_le_of_gt hr) H
      have hrδ : r ≤ δ := by
        obtain ⟨u,hu,hd⟩ := hcov p
        exact (hpr u hu).trans hd
      have sep' : ∀ u ∈ insert p A, ∀ v ∈ insert p A, u ≠ v → r ≤ dist u v := by
        intro u hu v hv hne
        rcases Finset.mem_insert.mp hu with hup | huA <;>
          rcases Finset.mem_insert.mp hv with hvp | hvA
        · exact (hne (hup.trans hvp.symm)).elim
        · rw [hup]
          exact hpr v hvA
        · rw [hvp, dist_comm u p]
          exact hpr u huA
        · exact hrδ.trans (hsep u huA v hvA hne)
      have hcins : (insert p A).card = A.card + 1 := by simp [hpA]
      have hnext : Fintype.card S = (insert p A).card + n := by
        rw [hcins]
        omega
      obtain ⟨G,hG,hGood⟩ := ih (insert p A) r ⟨p, by simp⟩ hnext
        (fun x => ⟨a x, Finset.mem_insert.mpr (Or.inr (ha x)), toR x⟩) sep'
      let U := A.filter (fun v => dist p v ≤ C*r)
      have hU : U.card ≤ b^m := by
        apply prism_pack_labels hb (fun x : S => x) (r/2) (by linarith) m p U
        · intro i hi
          have hd : dist p i ≤ C*r := (Finset.mem_filter.mp hi).2
          change dist i p < _
          rw [dist_comm i p]
          exact hd.trans_lt (by nlinarith only [mul_lt_mul_of_pos_right hm hr])
        · intro i hi j hj hij
          have H := hrδ.trans
            (hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
          change 2*(r/2) ≤ dist i j
          linarith only [H]
      let B := U.image (fun v => (p,v))
      refine ⟨G ∪ B, ?_, ?_⟩
      · have hB : B.card ≤ U.card := Finset.card_image_le
        calc
          (G ∪ B).card ≤ G.card + B.card := by apply Finset.card_union_le
          _ ≤ n*b^m + b^m := Nat.add_le_add hG (hB.trans hU)
          _ = (n+1)*b^m := by rw [Nat.add_mul, one_mul]
      · intro t ht
        by_cases hrt : r ≤ t
        · exact ⟨A, fun x => ⟨a x, ha x, (toR x).trans hrt⟩,
            fun u hu v hv _ _ => Or.inl ⟨hu,hv⟩⟩
        obtain ⟨N,hn,hN⟩ := hGood t ht
        have addp (v : S) (hv : v ∈ A) (hd : dist p v ≤ C*t) : (p,v) ∈ G ∪ B := by
          apply Finset.mem_union.mpr ∘ Or.inr
          exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
            ⟨hv, hd.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hrt) hC)⟩, rfl⟩
        refine ⟨N,hn,?_⟩
        intro u hu v hv huv hd
        rcases hN u hu v hv huv hd with ⟨hua,hva⟩ | he | he
        · rcases Finset.mem_insert.mp hua with hup | huA <;>
            rcases Finset.mem_insert.mp hva with hvp | hvA
          · exact (huv (hup.trans hvp.symm)).elim
          · rw [hup] at hd ⊢
            exact Or.inr (Or.inl (addp v hvA hd))
          · rw [hvp] at hd ⊢
            exact Or.inr (Or.inr (addp u huA ((dist_comm p u).le.trans hd)))
          · exact Or.inl ⟨huA,hvA⟩
        · exact Or.inr (Or.inl (Finset.mem_union.mpr (Or.inl he)))
        · exact Or.inr (Or.inr (Finset.mem_union.mpr (Or.inl he)))
  by_cases hs : Nonempty S
  · obtain ⟨o⟩ := hs
    obtain ⟨p,_,hp⟩ := Finset.exists_max_image (Finset.univ : Finset S)
      (fun x => dist x o) ⟨o, Finset.mem_univ _⟩
    have cnt : 1 ≤ Fintype.card S := by
      simpa only [Finset.card_singleton, Finset.card_univ] using
        Finset.card_le_card (Finset.subset_univ ({o} : Finset S))
    obtain ⟨G,hG,hN⟩ := grow (Fintype.card S - 1) {o} (dist p o) ⟨o, by simp⟩
      (by simp only [Finset.card_singleton]; omega)
      (fun x => ⟨o, by simp, hp x (Finset.mem_univ _)⟩) (by simp)
    refine ⟨G,hG.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)),?_⟩
    intro t ht
    obtain ⟨N,hc,hn⟩ := hN t ht
    refine ⟨N,hc,?_⟩
    intro u hu v hv huv hd
    rcases hn u hu v hv huv hd with ⟨hu',hv'⟩ | he
    · exact (huv ((Finset.mem_singleton.mp hu').trans (Finset.mem_singleton.mp hv').symm)).elim
    · exact he
  · exact ⟨∅, by simp, fun t _ => ⟨∅, fun x => (hs ⟨x⟩).elim, fun u => (hs ⟨u⟩).elim⟩⟩

private theorem sparse_dist_compare {Z : Type*} [PseudoMetricSpace Z] (x y u v : Z) :
    dist x y ≤ dist u v + (dist x u + dist y v) := by
  have H := dist_triangle u v y
  rw [dist_comm v y] at H
  linarith only [H, dist_triangle x u y]

private theorem sparse_chart_transfer {X : Type*} [MetricSpace X] [Fintype X]
    {D : ℝ} (hD : 1 ≤ D) {G : Finset (X × X)}
    (rep : ∀ x y : X, x ≠ y → ∃ u v : X, ((u,v) ∈ G ∨ (v,u) ∈ G) ∧
      4*(D+1)*(dist x u + dist y v) ≤ dist x y)
    {Y : Type*} [PseudoMetricSpace Y] (f : X → Y)
    (edge : ∀ e ∈ G, dist e.1 e.2 ≤ dist (f e.1) (f e.2) ∧
      dist (f e.1) (f e.2) ≤ D * dist e.1 e.2) :
    ∀ x y : X, dist x y / 2 ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ 2*D*dist x y := by
  classical
  have step (x y : X) (hne : x ≠ y)
      (small : ∀ z w : X, dist z w < dist x y → dist (f z) (f w) ≤ 2*D*dist z w) :
      dist x y / 2 ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ 2*D*dist x y := by
    obtain ⟨u,v,hev,hd⟩ := rep x y hne
    have euv : dist u v ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ D*dist u v := by
      rcases hev with h | h
      · exact edge _ h
      · rw [dist_comm u v, dist_comm (f u) (f v)]
        exact edge _ h
    have hD₀ : 0 ≤ D := by linarith
    have hx : 0 ≤ dist x u := dist_nonneg
    have hy : 0 ≤ dist y v := dist_nonneg
    have hDe := mul_nonneg hD₀ (add_nonneg hx hy)
    have hshort : dist x u + dist y v < dist x y := by
      nlinarith only [hd, dist_pos.mpr hne, hDe]
    have hferr := add_le_add (small x u (by linarith only [hy,hshort]))
      (small y v (by linarith only [hx,hshort]))
    have A := sparse_dist_compare x y u v
    have B := sparse_dist_compare u v x y
    rw [dist_comm u x, dist_comm v y] at B
    have A' := sparse_dist_compare (f x) (f y) (f u) (f v)
    have B' := sparse_dist_compare (f u) (f v) (f x) (f y)
    rw [dist_comm (f u) (f x), dist_comm (f v) (f y)] at B'
    constructor
    · nlinarith only [A, B', hferr, euv.1, hd, hx, hy]
    · have hthree : 3*(dist x u + dist y v) ≤ dist x y := by
        nlinarith only [hd,hDe,hx,hy]
      nlinarith only [A', euv.2, hferr, mul_le_mul_of_nonneg_left B hD₀,
        mul_le_mul_of_nonneg_left hthree hD₀]
  have upper (x y : X) : dist (f x) (f y) ≤ 2*D*dist x y := by
    by_contra hn
    let W := (Finset.univ : Finset (X × X)).filter
      (fun e => 2*D*dist e.1 e.2 < dist (f e.1) (f e.2))
    have hxy : (x,y) ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hn⟩
    obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image W
      (fun e => dist e.1 e.2) ⟨_,hxy⟩
    have bad : 2*D*dist q.1 q.2 < dist (f q.1) (f q.2) := (Finset.mem_filter.mp hq).2
    have hne : q.1 ≠ q.2 := by intro he; simp [he] at bad
    apply not_le_of_gt bad
    refine (step q.1 q.2 hne ?_).2
    intro z w hd
    by_contra h
    have hz : (z,w) ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge h⟩
    exact (not_le_of_gt hd) (hmin _ hz)
  intro x y
  by_cases h : x = y
  · subst y
    simp
  · exact step x y h (fun z w _ => upper z w)

-- The map need only satisfy the two distance inequalities on G.
theorem sparse_finite_chart_test {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) (D : ℝ) (hD : 1 ≤ D)
    (m : ℕ) (hm : 16*(D+1) + 4 < (2 : ℝ)^m) :
    ∃ G : Finset (S × S), G.card ≤ Fintype.card S * b^m ∧
      ∀ (Y : Type*) [PseudoMetricSpace Y] (f : S → Y),
        (∀ e ∈ G, dist e.1 e.2 ≤ dist (f e.1) (f e.2) ∧
          dist (f e.1) (f e.2) ≤ D*dist e.1 e.2) →
        ∀ x y : S, dist x y / 2 ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ 2*D*dist x y := by
  classical
  let L := 8*(D+1)
  have hL : 0 < L := by dsimp [L]; linarith
  obtain ⟨G,hG,net⟩ := sparse_scale_nets hb (L+2) (by linarith) m
    (by dsimp only [L]; linarith only [hm])
  refine ⟨G,hG,?_⟩
  intro Y _ f hedge
  refine sparse_chart_transfer (G := G) hD ?_ f hedge
  intro x y hne
  let t := dist x y / L
  have ht : 0 < t := div_pos (dist_pos.mpr hne) hL
  have heq : L*t = dist x y := by
    dsimp only [t]
    field_simp [ne_of_gt hL] <;> ring
  obtain ⟨N,cover,edges⟩ := net t ht
  obtain ⟨u,hu,hx⟩ := cover x
  obtain ⟨v,hv,hy⟩ := cover y
  have huv : u ≠ v := by
    intro he
    subst v
    have H := dist_triangle x u y
    rw [dist_comm u y] at H
    have hbig : 2*t < L*t := mul_lt_mul_of_pos_right (by dsimp only [L]; linarith) ht
    linarith only [H,hx,hy,hbig,heq]
  have hd : dist u v ≤ (L+2)*t := by
    have H := dist_triangle u x v
    rw [dist_comm u x] at H
    nlinarith only [H, dist_triangle x y v, hx, hy, heq]
  refine ⟨u,v,edges u hu v hv huv hd,?_⟩
  have H := mul_le_mul_of_nonneg_left (add_le_add hx hy)
    (show (0 : ℝ) ≤ 4*(D+1) by linarith)
  dsimp only [L] at heq
  nlinarith only [H,heq]



end Problem
