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

/-- Uniform charts on balls of radius `h a / 8` control every pair at distance
at most `2^m * h x` from its positive-height endpoint `x`. The coordinate count
is independent of the number of height scales, and the charts need not agree
on overlaps. -/
theorem whitney_local_chart_transfer
    {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (T : Finset S) (h : S → ℝ) (hh : ∀ x y, h x - h y ≤ dist x y)
    (m k : ℕ) (D : ℝ) (hD : 1 ≤ D)
    (g : S → Fin k → S → ℝ)
    (hg : ∀ a ∈ T, ∀ c x y, g a c x - g a c y ≤ dist x y)
    (hloc : ∀ a ∈ T, 0 < h a → ∀ x ∈ T, ∀ y ∈ T,
      dist x a ≤ h a / 8 → dist y a ≤ h a / 8 →
      ∃ c, dist x y ≤ D * |g a c x - g a c y|) :
    ∃ F : Option (Fin (b^(m+17) + 1) × Option (Fin k)) → S → ℝ,
      (∀ c x y, |F c x - F c y| ≤ dist x y) ∧
      ∀ x ∈ T, ∀ y ∈ T, 0 < h x → dist x y ≤ (2:ℝ)^m * h x →
        ∃ c, dist x y ≤ (32 * (2:ℝ)^m * D) * |F c x - F c y| := by
  classical
  let M := (2:ℝ)^m
  have pow1 (n : ℕ) : 1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; linarith
  have hM : 1 ≤ M := pow1 m
  have hM0 : 0 ≤ M := by linarith
  let I := T.filter (fun a => 0 < h a)
  have net (B : Finset S) (hB : B ⊆ I) :
      ∃ A : Finset S, A ⊆ B ∧
        (∀ i ∈ A, ∀ j ∈ A, i ≠ j → min (h i) (h j) / 64 ≤ dist i j) ∧
        ∀ i ∈ B, ∃ j ∈ A, dist i j ≤ min (h i) (h j) / 64 := by
    induction B using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp, by simp⟩
    | insert a B _ ih =>
      have sub : B ⊆ I := fun _ hz => hB (Finset.mem_insert_of_mem hz)
      obtain ⟨A, hAB, sep, cov⟩ := ih sub
      by_cases hit : ∃ j ∈ A, dist a j < min (h a) (h j) / 64
      · refine ⟨A, fun _ hz => Finset.mem_insert_of_mem (hAB hz), sep, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with he | hi
        · subst i
          obtain ⟨j, hj, hj'⟩ := hit
          exact ⟨j, hj, hj'.le⟩
        · exact cov i hi
      · refine ⟨insert a A, ?_, ?_, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with he | hz
          · exact Finset.mem_insert.mpr (Or.inl he)
          · exact Finset.mem_insert_of_mem (hAB hz)
        · intro x hx y hy hxy
          by_cases hxa : x = a
          · subst x
            exact le_of_not_gt (fun e => hit
              ⟨y, (Finset.mem_insert.mp hy).resolve_left hxy.symm, e⟩)
          · have hx' := (Finset.mem_insert.mp hx).resolve_left hxa
            by_cases hya : y = a
            · subst y
              rw [min_comm, dist_comm x a]
              exact le_of_not_gt (fun e => hit ⟨x, hx', e⟩)
            · exact sep x hx' y ((Finset.mem_insert.mp hy).resolve_left hya) hxy
        · intro i hi
          rcases Finset.mem_insert.mp hi with he | hi
          · subst i
            have ha : 0 < h a := (Finset.mem_filter.mp (hB (Finset.mem_insert_self ..))).2
            exact ⟨a, Finset.mem_insert_self .., by simp; positivity⟩
          · obtain ⟨j, hj, hd⟩ := cov i hi
            exact ⟨j, Finset.mem_insert_of_mem hj, hd⟩
  obtain ⟨A, hAI, sep, cov⟩ := net I (fun _ hz => hz)
  have pos (a) (ha : a ∈ A) : 0 < h a := (Finset.mem_filter.mp (hAI ha)).2
  have inT (a) (ha : a ∈ A) : a ∈ T := (Finset.mem_filter.mp (hAI ha)).1

  let near (a j : S) : Prop :=
    h a ≤ 8*h j ∧ h j ≤ 8*h a ∧ dist a j ≤ 4*M*(h a + h j)
  have rev (a j) (e : near a j) : near j a :=
    ⟨e.2.1, e.1, by simpa only [dist_comm j a, add_comm (h j) (h a)] using e.2.2⟩
  have count (a : S) (ha : a ∈ A) (B : Finset S) (sub : B ⊆ A) :
      (B.filter (near a)).card ≤ b^(m+17) := by
    have ha0 := pos a ha
    apply prism_pack_labels hb id (h a / 1024) (by positivity) (m+17) a
    · intro j hj
      have e := (Finset.mem_filter.mp hj).2
      change dist j a < _
      calc
        dist j a = dist a j := dist_comm ..
        _ ≤ 4*M*(h a + h j) := e.2.2
        _ ≤ 4*M*(h a + 8*h a) :=
          mul_le_mul_of_nonneg_left (add_le_add_right e.2.1 _) (by positivity)
        _ < (2:ℝ)^(m+17)*(h a/1024) := by
          rw [pow_add]
          change 4*M*(h a + 8*h a) < M*2^17*(h a/1024)
          nlinarith only [mul_pos (lt_of_lt_of_le zero_lt_one hM) ha0]
    · intro i hi j hj hij
      obtain ⟨hiB, ei⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjB, ej⟩ := Finset.mem_filter.mp hj
      have hm : h a / 8 ≤ min (h i) (h j) :=
        le_min (by linarith only [ei.1]) (by linarith only [ej.1])
      change 2*(h a/1024) ≤ dist i j
      linarith only [hm, sep i (sub hiB) j (sub hjB) hij]

  let N := b^(m+17)
  have color (B : Finset S) (hB : B ⊆ A) :
      ∃ col : S → Fin (N+1), ∀ x ∈ B, ∀ y ∈ B, x ≠ y → near x y → col x ≠ col y := by
    induction B using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert a B _ ih =>
      have sub : B ⊆ A := fun _ hz => hB (Finset.mem_insert_of_mem hz)
      obtain ⟨col, good⟩ := ih sub
      let U := (B.filter (near a)).image col
      have hU : U.card ≤ N :=
        Finset.card_image_le.trans (count a (hB (Finset.mem_insert_self ..)) B sub)
      have free : ∃ t : Fin (N+1), t ∉ U := by
        by_contra! hall
        have hsub : (Finset.univ : Finset (Fin (N+1))) ⊆ U := fun t _ => hall t
        have bad : N+1 ≤ N := by simpa using (Finset.card_le_card hsub).trans hU
        omega
      obtain ⟨t, ht⟩ := free
      have diff (y : S) (hy : y ∈ B) (e : near a y) : t ≠ col y := by
        intro he
        exact ht (he ▸ Finset.mem_image_of_mem col (Finset.mem_filter.mpr ⟨hy, e⟩))
      refine ⟨fun z => if z = a then t else col z, ?_⟩
      intro x hx y hy hxy e
      by_cases hxa : x = a
      · subst x
        simpa [hxy.symm] using diff y ((Finset.mem_insert.mp hy).resolve_left hxy.symm) e
      · have hx' := (Finset.mem_insert.mp hx).resolve_left hxa
        by_cases hya : y = a
        · subst y
          simpa [hxa] using (diff x hx' (rev _ _ e)).symm
        · simpa [hxa, hya] using good x hx' y ((Finset.mem_insert.mp hy).resolve_left hya) hxy e
  obtain ⟨col, good⟩ := color A (fun _ hz => hz)

  let w (a : S) (u : Option (Fin k)) (z : S) : ℝ := match u with
    | none => h a / 4 - dist z a
    | some c => min (h a / 2 - dist z a) (h a / 4 + (g a c z - g a c a))
  have wlip (a) (ha : a ∈ A) (u z v) : w a u z - w a u v ≤ dist z v := by
    have hd := dist_triangle v z a
    rw [dist_comm v z] at hd
    cases u with
    | none => dsimp [w]; linarith only [hd]
    | some c =>
      dsimp [w]
      rcases le_total (h a/2 - dist v a) (h a/4 + (g a c v - g a c a)) with e | e
      · rw [min_eq_left e]
        linarith only [hd, min_le_left (h a/2 - dist z a) (h a/4 + (g a c z - g a c a))]
      · rw [min_eq_right e]
        linarith only [hg a (inT a ha) c z v,
          min_le_right (h a/2 - dist z a) (h a/4 + (g a c z - g a c a))]
  have supp (a) (ha : a ∈ A) (u z) (hw : 0 < w a u z) : dist z a < h a/2 := by
    cases u with
    | none => dsimp [w] at hw; linarith only [hw, pos a ha]
    | some c =>
      have H : 0 < h a/2 - dist z a := hw.trans_le (min_le_left ..)
      linarith only [H]

  let V (t : Fin (N+1)) (u : Option (Fin k)) (z : S) :=
    insert (0:ℝ) ((A.filter (fun j => col j = t)).image (fun j => w j u z))
  have memV (t u z v) : v ∈ V t u z ↔ v = 0 ∨ ∃ j ∈ A, col j = t ∧ w j u z = v := by
    simp only [V, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, and_assoc]
  have zeroV (t u z) : 0 ∈ V t u z := (memV ..).mpr (Or.inl rfl)
  let G (t u z) := (V t u z).max' ⟨0, zeroV t u z⟩
  have dom (t u z v) (hv : v ∈ V t u z) : v ≤ G t u z := Finset.le_max' _ _ hv
  have att (t u z) : G t u z = 0 ∨ ∃ j ∈ A, col j = t ∧ w j u z = G t u z :=
    (memV ..).mp (Finset.max'_mem _ _)
  have glip (t u x y) : G t u x - G t u y ≤ dist x y := by
    rcases att t u x with e | ⟨j, hj, ht, e⟩
    · linarith only [e, dom t u y 0 (zeroV ..), (dist_nonneg : 0 ≤ dist x y)]
    · have low := dom t u y _ ((memV ..).mpr (Or.inr ⟨j, hj, ht, rfl⟩))
      linarith only [low, wlip j hj u x y, e]
  have single (a) (ha : a ∈ A) (z : S)
      (hz : ∀ j ∈ A, col j = col a → dist z j < h j / 2 → j = a) (u) :
      G (col a) u z = max 0 (w a u z) := by
    apply le_antisymm
    · rcases att (col a) u z with e | ⟨j, hj, hc, e⟩
      · rw [e]; exact le_max_left ..
      · rw [← e]
        by_cases hw : 0 < w j u z
        · rw [hz j hj hc (supp j hj u z hw)]; exact le_max_right ..
        · exact (le_of_not_gt hw).trans (le_max_left ..)
    · exact max_le (dom _ _ _ _ (zeroV ..))
        (dom _ _ _ _ ((memV ..).mpr (Or.inr ⟨a, ha, rfl, rfl⟩)))

  let F (c : Option (Fin (N+1) × Option (Fin k))) : S → ℝ := match c with
    | none => h
    | some (t,u) => G t u
  refine ⟨F, ?_, ?_⟩
  · intro c x y
    have H (c : Option (Fin (N+1) × Option (Fin k))) (x y) : F c x - F c y ≤ dist x y := by
      cases c with
      | none => exact hh x y
      | some p => exact glip p.1 p.2 x y
    have H' := H c y x
    rw [dist_comm y x] at H'
    exact abs_le.mpr ⟨by linarith only [H'], H c x y⟩
  · intro x hx y hy hx0 hxy
    change dist x y ≤ M*h x at hxy
    have cheap (v : ℝ) (hv : h x ≤ 32*v) : dist x y ≤ 32*M*D*v := by
      have hv0 : 0 ≤ v := by linarith only [hv, hx0]
      have e := mul_le_mul_of_nonneg_left hv hM0
      nlinarith only [hxy, e, mul_nonneg (mul_nonneg hM0 hv0) (sub_nonneg.mpr hD)]
    by_cases large : h x/2 ≤ |h x - h y|
    · exact ⟨none, cheap _ (by linarith only [large, abs_nonneg (h x - h y)])⟩
    have bal := abs_lt.mp (lt_of_not_ge large)
    obtain ⟨a, ha, close⟩ := cov x (Finset.mem_filter.mpr ⟨hx,hx0⟩)
    have ha0 := pos a ha
    have tiny : dist x a ≤ h a/64 := by linarith only [close, min_le_right (h x) (h a)]
    have dx : dist x a ≤ h x/64 := by linarith only [close, min_le_left (h x) (h a)]
    have ax := hh a x
    rw [dist_comm a x] at ax
    have xa : h x ≤ 2*h a := by linarith only [hh x a, tiny, ha0]
    have ax' : h a ≤ 2*h x := by linarith only [ax, dx, hx0]
    have uniq (z : S) (zl : h x/2 ≤ h z) (zu : h z ≤ 2*h x)
        (zd : dist x z ≤ M*h x) (j) (hj : j ∈ A) (hc : col j = col a)
        (hs : dist z j < h j/2) : j = a := by
      by_contra hne
      apply (good a ha j hj (Ne.symm hne) ?_) hc.symm
      have jz := hh j z
      rw [dist_comm j z] at jz
      refine ⟨by linarith only [ax', zl, hh z j, hs, pos j hj],
        by linarith only [xa, zu, jz, hs], ?_⟩
      have tri := dist_triangle a x j
      rw [dist_comm a x] at tri
      have ea := mul_le_mul_of_nonneg_left xa hM0
      have eb := mul_le_mul_of_nonneg_right hM ha0.le
      have ec := mul_le_mul_of_nonneg_right hM (pos j hj).le
      nlinarith only [tri, dist_triangle x z j, zd, tiny, hs, ea, eb, ec, ha0, pos j hj]
    have ex := single a ha x (uniq x (by linarith) (by linarith)
      (by rw [dist_self]; exact mul_nonneg hM0 hx0.le))
    have ey := single a ha y (uniq y (by linarith only [bal.2]) (by linarith only [bal.1,hx0]) hxy)
    have core (z) (hz : dist z a ≤ h a/8) (c : Fin k) :
        max 0 (w a (some c) z) = h a/4 + (g a c z - g a c a) := by
      have up := hg a (inT a ha) c z a
      have lo := hg a (inT a ha) c a z
      rw [dist_comm a z] at lo
      change max 0 (min _ _) = _
      rw [min_eq_right (by linarith only [up,hz]), max_eq_right (by linarith only [lo,hz,ha0])]
    have cx : dist x a ≤ h a/8 := by linarith only [tiny,ha0]
    by_cases cy : dist y a ≤ h a/8
    · obtain ⟨c, hc⟩ := hloc a (inT a ha) ha0 x hx y hy cx cy
      refine ⟨some (col a, some c), ?_⟩
      change dist x y ≤ 32*M*D*|G (col a) (some c) x - G (col a) (some c) y|
      have ex' := (ex (some c)).trans (core x cx c)
      have ey' := (ey (some c)).trans (core y cy c)
      have eq : G (col a) (some c) x - G (col a) (some c) y = g a c x - g a c y := by
        linarith only [ex', ey']
      have coeff : D ≤ 32*M*D := by
        nlinarith only [mul_le_mul_of_nonneg_right hM (show 0 ≤ D by linarith), hD]
      calc
        dist x y ≤ D * |g a c x - g a c y| := hc
        _ ≤ 32*M*D*|g a c x - g a c y| :=
          mul_le_mul_of_nonneg_right coeff (abs_nonneg _)
        _ = 32*M*D*|G (col a) (some c) x - G (col a) (some c) y| :=
          congrArg (fun r : ℝ => 32*M*D*|r|) eq.symm
    · refine ⟨some (col a, none), cheap _ ?_⟩
      change h x ≤ 32*|G (col a) none x - G (col a) none y|
      have left : h a/4 - dist x a ≤ G (col a) none x := calc
        h a/4 - dist x a ≤ max 0 (w a none x) := le_max_right _ _
        _ = G (col a) none x := (ex none).symm
      have right : G (col a) none y ≤ h a/8 := calc
        G (col a) none y = max 0 (w a none y) := ey none
        _ ≤ h a/8 := max_le (by positivity)
          (show h a/4 - dist y a ≤ h a/8 by linarith only [lt_of_not_ge cy])
      linarith only [left,right,tiny,xa,ha0,le_abs_self (G (col a) none x - G (col a) none y)]



end Problem
