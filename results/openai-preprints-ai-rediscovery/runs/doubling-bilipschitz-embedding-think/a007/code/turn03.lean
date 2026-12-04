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

-- from e04/library/l00
noncomputable def netGraphPoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v n : E) (t : ℝ) : E :=
  u + t • (v - u) + (min t (1 - t) * dist v u / 2) • n

theorem netGraph_private_height {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v n x : E) (hn : ‖n‖ = 1)
    (hu : inner ℝ u n = 0) (hv : inner ℝ v n = 0) (hx : inner ℝ x n = 0)
    (t : ℝ) : min t (1 - t) * dist v u / 2 ≤ dist (netGraphPoint u v n t) x := by
  calc
    min t (1 - t) * dist v u / 2 = inner ℝ (netGraphPoint u v n t - x) n := by
      simp [netGraphPoint, inner_sub_left, inner_add_left, real_inner_smul_left,
        hu, hv, hx, real_inner_self_eq_norm_sq, hn]
    _ ≤ ‖netGraphPoint u v n t - x‖ * ‖n‖ := real_inner_le_norm _ _
    _ = dist (netGraphPoint u v n t) x := by simp only [hn, mul_one, dist_eq_norm]

theorem netGraph_escape {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v n x : E) (hn : ‖n‖ = 1)
    (hu : inner ℝ u n = 0) (hv : inner ℝ v n = 0) (hx : inner ℝ x n = 0)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ e : ℝ, (e = 0 ∨ e = 1) ∧
      (3/2 : ℝ) * |t-e| * dist v u ≤ 3 * dist (netGraphPoint u v n t) x := by
  have H := netGraph_private_height u v n x hn hu hv hx t
  by_cases h : t ≤ 1-t
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [min_eq_left h] at H
    rw [sub_zero, abs_of_nonneg ht]
    linarith
  · refine ⟨1, Or.inr rfl, ?_⟩
    rw [min_eq_right (le_of_not_ge h)] at H
    rw [abs_of_nonpos (sub_nonpos.mpr ht')]
    linarith

-- from e08/library/l00
private noncomputable def routeBudget (d h : ℝ) : ℝ :=
  if h ≤ d then h else 3*d - 2*d^2/h

private theorem routeBudget_bounds {d h : ℝ} (hd : 0 ≤ d) (hh : 0 < h) :
    0 ≤ routeBudget d h ∧ routeBudget d h ≤ 3*d := by
  unfold routeBudget
  split_ifs with H
  · constructor <;> linarith
  · have A : 2*d^2/h ≤ 2*d := by
      apply (div_le_iff₀ hh).mpr
      nlinarith [mul_nonneg hd (sub_nonneg.mpr (le_of_not_ge H))]
    have B : 0 ≤ 2*d^2/h := by positivity
    constructor <;> linarith

private theorem routeBudget_step {d h : ℝ} (hd : 0 ≤ d) (hh : 0 < h) :
    min h (d^2/h) ≤ routeBudget d (2*h) - routeBudget d h := by
  by_cases H : 2*h ≤ d
  · have H' : h ≤ d := by linarith
    simp only [routeBudget, if_pos H, if_pos H']
    linarith [min_le_left h (d^2/h)]
  by_cases K : h ≤ d
  · simp only [routeBudget, if_neg H, if_pos K]
    apply (min_le_left h _).trans
    have Q := mul_nonneg (sub_nonneg.mpr K) (sub_nonneg.mpr (le_of_not_ge H))
    field_simp [ne_of_gt hh]
    nlinarith
  · simp only [routeBudget, if_neg H, if_neg K]
    apply (min_le_right h _).trans
    apply le_of_eq
    field_simp [ne_of_gt hh]
    <;> ring

theorem route_dyadic_scalar_glue {X : Type*} [PseudoMetricSpace X]
    (n : ℕ) (h : ℕ → ℝ) (hh : ∀ i, 0 < h i)
    (step : ∀ i, h (i+1) = 2*h i)
    (G : ℕ → X → ℝ)
    (osc : ∀ i < n, ∀ x y, |G i x - G i y| ≤ h i)
    (smooth : ∀ i < n, ∀ x y, |G i x - G i y| ≤ (dist x y)^2 / h i) :
    ∀ x y, |(∑ i ∈ Finset.range n, G i x) - (∑ i ∈ Finset.range n, G i y)|
      ≤ 3*dist x y := by
  intro x y
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  have aux (m : ℕ) (hm : m ≤ n) :
      |(∑ i ∈ Finset.range m, G i x) - (∑ i ∈ Finset.range m, G i y)| ≤
        routeBudget d (h m) - routeBudget d (h 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < n := by omega
      have A := ih hm'.le
      have B := (le_min (osc m hm' x y) (smooth m hm' x y)).trans
        (routeBudget_step hd (hh m))
      rw [← step] at B
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [show (∑ i ∈ Finset.range m, G i x) + G m x -
              ((∑ i ∈ Finset.range m, G i y) + G m y) =
            ((∑ i ∈ Finset.range m, G i x) - (∑ i ∈ Finset.range m, G i y)) +
              (G m x - G m y) by ring]
      exact (abs_add_le ..).trans (by linarith only [A, B])
  have A := aux n le_rfl
  have B := (routeBudget_bounds hd (hh n)).2
  have C := (routeBudget_bounds hd (hh 0)).1
  change _ ≤ 3*d
  linarith only [A, B, C]

-- from e08/library/l01
theorem route_select_signs {I : Type*} (A : Finset I) (w : I → ℝ)
    (hw : ∀ j ∈ A, 0 ≤ w j) (v : ℕ → I → ℝ) (level : I → ℕ)
    (n : ℕ) (hn : ∀ j ∈ A, level j < n) :
    ∃ s : ℕ → ℝ, (∀ i, |s i| = 1) ∧
      (∑ j ∈ A, w j * |v (level j) j|) ≤
        ∑ j ∈ A, w j * |∑ i ∈ Finset.range n, s i * v i j| := by
  classical
  have two (x y : ℝ) : 2 * |x| ≤ |x+y| + |x-y| := by
    calc
      2 * |x| = |(x+y)+(x-y)| := by
        rw [show (x+y)+(x-y) = 2*x by ring, abs_mul]
        norm_num
      _ ≤ _ := abs_add_le ..
  let gain (m : ℕ) (j : I) (z : ℝ) :=
    if level j < m then |z| - |v (level j) j| else 0
  have pair (m : ℕ) (j : I) (z : ℝ) :
      2 * gain m j z ≤ gain (m+1) j (z+v m j) + gain (m+1) j (z-v m j) := by
    by_cases h : level j < m
    · have h' : level j < m+1 := by omega
      simp only [gain, if_pos h, if_pos h']
      linarith only [two z (v m j)]
    by_cases he : level j = m
    · simp [gain, he]
      have T := two (v m j) z
      rw [add_comm (v m j) z, abs_sub_comm (v m j) z] at T
      linarith only [T]
    · have h' : ¬level j < m+1 := by omega
      simp [gain, h, h']
  let vec (m : ℕ) (s : ℕ → ℝ) (j : I) := ∑ i ∈ Finset.range m, s i * v i j
  let score (m : ℕ) (u : I → ℝ) := ∑ j ∈ A, w j * gain m j (u j)
  have pick (m : ℕ) : ∃ s : ℕ → ℝ, (∀ i, |s i| = 1) ∧ 0 ≤ score m (vec m s) := by
    induction m with
    | zero => exact ⟨fun _ => 1, by simp, by simp [score, gain]⟩
    | succ m ih =>
      obtain ⟨s, hs, hscore⟩ := ih
      let u := vec m s
      have total : 2 * score m u ≤
          score (m+1) (fun j => u j + v m j) + score (m+1) (fun j => u j - v m j) := by
        unfold score
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j hj
        have J := mul_nonneg (le_refl (0 : ℝ)) (hw j hj)
        clear J
        have J := mul_le_mul_of_nonneg_left (pair m j (u j)) (hw j hj)
        linarith only [J]
      have upd (t : ℝ) (ht : |t| = 1)
          (H : 0 ≤ score (m+1) (fun j => u j + t * v m j)) :
          ∃ s' : ℕ → ℝ, (∀ i, |s' i| = 1) ∧ 0 ≤ score (m+1) (vec (m+1) s') := by
        let s' (i : ℕ) := if i = m then t else s i
        refine ⟨s', fun i => by by_cases h : i = m <;> simp [s', h, ht, hs], ?_⟩
        have eqv : vec (m+1) s' = fun j => u j + t * v m j := by
          funext j
          simp only [vec, Finset.sum_range_succ, s', if_pos rfl]
          apply congrArg (· + t * v m j)
          apply Finset.sum_congr rfl
          intro i hi
          simp [ne_of_lt (Finset.mem_range.mp hi)]
        rwa [eqv]
      change 0 ≤ score m u at hscore
      by_cases hp : 0 ≤ score (m+1) (fun j => u j + v m j)
      · apply upd 1 (by norm_num)
        simpa using hp
      · apply upd (-1) (by norm_num)
        simp only [neg_one_mul, ← sub_eq_add_neg]
        linarith only [hp, total, hscore]
  obtain ⟨s, hs, H⟩ := pick n
  refine ⟨s, hs, ?_⟩
  have eqs : score n (vec n s) =
      (∑ j ∈ A, w j * |vec n s j|) - ∑ j ∈ A, w j * |v (level j) j| := by
    unfold score
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp [gain, hn j hj, mul_sub]
  rw [eqs] at H
  exact sub_nonneg.mp H

private theorem palette_triangle (a b c : ℝ) : |a-c| ≤ |a-b| + |b-c| := by
  simpa only [Real.dist_eq] using dist_triangle a b c

private theorem palette_snap {X : Type*} (p : X → ℝ) (r R : ℝ)
    (hr : 0 < r) (hR : 2*R < r)
    (gap : ∀ x y, |p x-p y| < r → |p x-p y| ≤ R) :
    ∃ s : X → ℝ, (∀ x, |p x-s x| ≤ R) ∧
      ∀ x y, |p x-p y| < r → s x = s y := by
  classical
  let N (x : X) : Set X := {z | |p z-p x| < r}
  let pick (A : Set X) (h : A.Nonempty) : X := h.choose
  have hn (x : X) : (N x).Nonempty := ⟨x, by simpa [N] using hr⟩
  refine ⟨fun x => p (pick (N x) (hn x)), ?_, ?_⟩
  · intro x
    have H : |p (pick (N x) (hn x))-p x| < r := (hn x).choose_spec
    apply gap
    rwa [abs_sub_comm]
  · intro x y hxy
    have sub (a b : X) (hab : |p a-p b| < r) : N a ⊆ N b := by
      intro z hz
      change |p z-p b| < r
      linarith only [palette_triangle (p z) (p a) (p b), gap z a hz, gap a b hab, hR]
    have he : N x = N y := Set.Subset.antisymm (sub x y hxy)
      (sub y x (by rwa [abs_sub_comm]))
    have key (A B : Set X) (ha : A.Nonempty) (hb : B.Nonempty) (e : A = B) :
        pick A ha = pick B hb := by subst B; rfl
    exact congrArg p (key _ _ _ _ he)

set_option maxHeartbeats 1200000 in
private theorem palette_digit {X : Type*} (p : X → ℝ) (L U : ℝ)
    (hL : 0 < L) (hLU : L ≤ U)
    (bands : ∀ x y, |p x-p y| ≤ L/128 ∨
      (L ≤ |p x-p y| ∧ |p x-p y| ≤ U) ∨ 128*U ≤ |p x-p y|) :
    ∃ g : X → ℝ, ∀ x y,
      (g x = g y ∨ L/8 ≤ |g x-g y|) ∧
      |g x-g y| ≤ 3*U ∧
      |g x-g y| ≤ (5/4 : ℝ)*|p x-p y| ∧
      (L ≤ |p x-p y| → |p x-p y| ≤ U →
        (3/4 : ℝ)*|p x-p y| ≤ |g x-g y|) := by
  classical
  obtain ⟨s, hs, hs'⟩ := palette_snap p L (L/128) hL (by linarith) (by
    intro x y H
    rcases bands x y with h | h | h
    · exact h
    · linarith only [h.1,H]
    · linarith only [h,H,hL,hLU])
  obtain ⟨t, ht, ht'⟩ := palette_snap p (4*U) U (by linarith) (by linarith) (by
    intro x y H
    rcases bands x y with h | h | h
    · linarith only [h,hLU,hL]
    · exact h.2
    · linarith only [h,H,hL,hLU])
  let δ : ℝ := L/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ = L/8 := rfl
  let z (x : X) : ℤ := ⌊(s x - t x) / δ⌋
  let g (x : X) : ℝ := (z x : ℝ)*δ
  have round (x : X) : g x ≤ s x-t x ∧ s x-t x < g x + δ := by
    constructor
    · exact (le_div_iff₀ hδ).mp (Int.floor_le ((s x-t x)/δ))
    · have hh : (s x-t x)/δ < (z x : ℝ) + 1 := Int.lt_floor_add_one _
      have hh' := (div_lt_iff₀ hδ).mp hh
      simpa only [g, add_mul, one_mul] using hh'
  have mag (x : X) : |g x| ≤ 3*U/2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hs x)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (ht x)
    obtain ⟨q₁,q₂⟩ := round x
    apply abs_le.mpr
    constructor <;> linarith only [h₁,h₂,h₃,h₄,q₁,q₂,hLU,hL,hδeq]
  refine ⟨g, ?_⟩
  intro x y
  have amp : |g x-g y| ≤ 3*U := by
    have H := palette_triangle (g x) 0 (g y)
    simp only [sub_zero, zero_sub, abs_neg] at H
    linarith only [H, mag x, mag y]
  have compare (H : |p x-p y| ≤ U) :
      |g x-g y| ≤ |p x-p y| + L/4 ∧ |p x-p y| ≤ |g x-g y| + L/4 := by
    have T := ht' x y (by linarith only [H,hL,hLU])
    have E : |(g x-g y)-(p x-p y)| ≤ L/4 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hs x)
      obtain ⟨h₃,h₄⟩ := abs_le.mp (hs y)
      obtain ⟨q₁,q₂⟩ := round x
      obtain ⟨q₃,q₄⟩ := round y
      rw [T] at q₁ q₂
      apply abs_le.mpr
      constructor <;> linarith only [h₁,h₂,h₃,h₄,q₁,q₂,q₃,q₄,hδeq,hL]
    have A := palette_triangle (g x-g y) (p x-p y) 0
    have B := palette_triangle (p x-p y) (g x-g y) 0
    rw [abs_sub_comm (p x-p y) (g x-g y)] at B
    simp only [sub_zero] at A B
    constructor <;> linarith only [A,B,E]
  refine ⟨?_, amp, ?_, ?_⟩
  · by_cases he : z x = z y
    · exact Or.inl (by simp only [g,he])
    right
    change δ ≤ |g x-g y|
    have H : z x + 1 ≤ z y ∨ z y + 1 ≤ z x := by omega
    rcases H with H | H
    · have C : (z x : ℝ) + 1 ≤ (z y : ℝ) := by exact_mod_cast H
      have M := mul_le_mul_of_nonneg_right C hδ.le
      have A := neg_le_abs (g x-g y)
      dsimp only [g] at A ⊢
      linarith only [M,A]
    · have C : (z y : ℝ) + 1 ≤ (z x : ℝ) := by exact_mod_cast H
      have M := mul_le_mul_of_nonneg_right C hδ.le
      have A := le_abs_self (g x-g y)
      dsimp only [g] at A ⊢
      linarith only [M,A]
  · rcases bands x y with H | H | H
    · have S := hs' x y (by linarith only [H,hL])
      have T := ht' x y (by linarith only [H,hL,hLU])
      have Z : z x = z y := by simp only [z,S,T]
      simp only [g,Z,sub_self,abs_zero]
      positivity
    · linarith only [(compare H.2).1,H.1]
    · linarith only [amp,H,hL,hLU]
  · intro h₁ h₂
    linarith only [(compare h₂).2,h₁]

private theorem palette_ordered {α : Type*} (A : Finset α) (w : α → ℝ)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      4*|w i| ≤ |w j| ∨ 4*|w j| ≤ |w i|) :
    ∃ l : List ℝ, l.Pairwise (fun a b => 4*|b| ≤ |a|) ∧
      (∀ t ∈ l, ∃ i ∈ A, w i = t) ∧
      l.sum = ∑ i ∈ A, w i ∧
      (l.map (fun x => x^2)).sum = ∑ i ∈ A, (w i)^2 := by
  classical
  induction A using Finset.strongInductionOn
  rename_i A ih
  by_cases hA : A.Nonempty
  · obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image A (fun i => |w i|) hA
    obtain ⟨l,hl,hmemb,hs,hq⟩ := ih (A.erase m) (Finset.erase_ssubset hm)
      (fun i hi j hj hij =>
        sep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
    refine ⟨w m :: l, List.pairwise_cons.mpr ⟨?_,hl⟩, ?_, ?_, ?_⟩
    · intro t htl
      obtain ⟨i,hi,rfl⟩ := hmemb t htl
      have hi' : i ∈ A := Finset.mem_of_mem_erase hi
      rcases sep i hi' m hm (Finset.mem_erase.mp hi).1 with H | H
      · exact H
      · linarith only [H,hmax i hi',abs_nonneg (w i)]
    · intro t ht
      rcases List.mem_cons.mp ht with h | h
      · exact ⟨m,hm,h.symm⟩
      · obtain ⟨i,hi,e⟩ := hmemb t h
        exact ⟨i,Finset.mem_of_mem_erase hi,e⟩
    · simp only [List.sum_cons,hs]
      rw [add_comm,Finset.sum_erase_add _ _ hm]
    · simp only [List.map_cons,List.sum_cons,hq]
      rw [add_comm,Finset.sum_erase_add _ _ hm]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    exact ⟨[], by simp⟩

private theorem palette_energy {α : Type*} (A : Finset α) (w : α → ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      4*|w i| ≤ |w j| ∨ 4*|w j| ≤ |w i|)
    (bound : ∀ i ∈ A, |w i| ≤ M) :
    (∑ i ∈ A, (w i)^2) ≤ (16/15 : ℝ)*M^2 ∧
    (5/12 : ℝ)*(∑ i ∈ A, (w i)^2) ≤ (∑ i ∈ A, w i)^2 ∧
    (∑ i ∈ A, w i)^2 ≤ (5/3 : ℝ)*(∑ i ∈ A, (w i)^2) := by
  obtain ⟨l,hl,hm,hs,hq⟩ := palette_ordered A w sep
  have H := grid_color_energy l M hM hl (by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := hm z hz
    exact bound i hi)
  rw [hs,hq] at H
  exact H.2

private theorem palette_fibers {J α : Type*} [Fintype J] [Fintype α] [DecidableEq α]
    (π : J → α) (u : J → ℝ) :
    (∑ a, ∑ j ∈ Finset.univ.filter (fun t => π t = a), u j) = ∑ j, u j := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

set_option maxHeartbeats 1500000 in
theorem spectral_band_palette_chart
    {X I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (v : I → X → ℝ) (axis : J → I) (color : J → K) (lo hi : J → ℝ)
    (hpos : ∀ j, 0 < lo j) (hwidth : ∀ j, lo j ≤ hi j)
    (hcover : ∀ i x y, v i x ≠ v i y →
      ∃ j, axis j = i ∧ lo j ≤ |v i x - v i y| ∧ |v i x - v i y| ≤ hi j)
    (hsep : ∀ j t, j ≠ t → (axis j = axis t ∨ color j = color t) →
      128 * hi j ≤ lo t ∨ 128 * hi t ≤ lo j) :
    ∃ f : K → X → ℝ, ∀ x y,
      (1/5 : ℝ) * (∑ i, (v i x - v i y)^2) ≤ ∑ c, (f c x - f c y)^2 ∧
      (∑ c, (f c x - f c y)^2) ≤ 3 * ∑ i, (v i x - v i y)^2 := by
  classical
  have bands (j : J) (x y : X) :
      |v (axis j) x-v (axis j) y| ≤ lo j / 128 ∨
      (lo j ≤ |v (axis j) x-v (axis j) y| ∧ |v (axis j) x-v (axis j) y| ≤ hi j) ∨
      128*hi j ≤ |v (axis j) x-v (axis j) y| := by
    by_cases he : v (axis j) x = v (axis j) y
    · left
      rw [he,sub_self,abs_zero]
      exact div_nonneg (hpos j).le (by norm_num)
    obtain ⟨t, ha, hl, hu⟩ := hcover (axis j) x y he
    by_cases ht : t = j
    · subst t
      exact Or.inr (Or.inl ⟨hl,hu⟩)
    rcases hsep t j ht (Or.inl ha) with H | H
    · exact Or.inl (by linarith only [H,hu])
    · exact Or.inr (Or.inr (by linarith only [H,hl]))
  choose d hd using fun j => palette_digit (v (axis j)) (lo j) (hi j)
    (hpos j) (hwidth j) (bands j)
  let A (i : I) : Finset J := Finset.univ.filter (fun j => axis j = i)
  let B (c : K) : Finset J := Finset.univ.filter (fun j => color j = c)
  have memA (i : I) (j : J) : j ∈ A i ↔ axis j = i := by simp [A]
  have memB (c : K) (j : J) : j ∈ B c ↔ color j = c := by simp [B]
  let f (c : K) (x : X) := ∑ j ∈ B c, d j x
  refine ⟨f, ?_⟩
  intro x y
  let w (j : J) := d j x - d j y
  have sep (j t : J) (hne : j ≠ t) (h : axis j = axis t ∨ color j = color t) :
      4*|w j| ≤ |w t| ∨ 4*|w t| ≤ |w j| := by
    rcases (hd j x y).1 with e | L
    · left
      have E : w j = 0 := sub_eq_zero.mpr e
      rw [E,abs_zero,mul_zero]
      exact abs_nonneg _
    rcases (hd t x y).1 with e | M
    · right
      have E : w t = 0 := sub_eq_zero.mpr e
      rw [E,abs_zero,mul_zero]
      exact abs_nonneg _
    rcases hsep j t hne h with H | H
    · left
      change 4*|d j x-d j y| ≤ |d t x-d t y|
      linarith only [H,(hd j x y).2.1,M,hpos j,hwidth j]
    · right
      change 4*|d t x-d t y| ≤ |d j x-d j y|
      linarith only [H,(hd t x y).2.1,L,hpos t,hwidth t]
  have row (i : I) :
      (9/16 : ℝ)*(v i x-v i y)^2 ≤ ∑ j ∈ A i, (w j)^2 ∧
      (∑ j ∈ A i, (w j)^2) ≤ (5/3 : ℝ)*(v i x-v i y)^2 := by
    constructor
    · by_cases e : v i x = v i y
      · simpa [e] using
          (show 0 ≤ ∑ j ∈ A i, (w j)^2 from Finset.sum_nonneg fun j _ => sq_nonneg _)
      obtain ⟨j,ha,h₁,h₂⟩ := hcover i x y e
      have hj := (memA i j).mpr ha
      have H := (hd j x y).2.2.2
      rw [ha] at H
      have Q := pow_le_pow_left₀ (by positivity : 0 ≤ (3/4 : ℝ)*|v i x-v i y|)
        (H h₁ h₂) 2
      change ((3/4 : ℝ)*|v i x-v i y|)^2 ≤ |w j|^2 at Q
      have T : (w j)^2 ≤ ∑ t ∈ A i, (w t)^2 :=
        Finset.single_le_sum (fun t _ => sq_nonneg (w t)) hj
      nlinarith only [Q,T,sq_abs (w j),sq_abs (v i x-v i y)]
    · have H := palette_energy (A i) w ((5/4 : ℝ)*|v i x-v i y|) (by positivity)
        (fun j hj t ht hne => sep j t hne
          (Or.inl (Eq.trans ((memA i j).mp hj) ((memA i t).mp ht).symm))) (by
          intro j hj
          have ha : axis j = i := (memA i j).mp hj
          simpa only [w,ha] using (hd j x y).2.2.1)
      nlinarith only [H.1,sq_abs (v i x-v i y)]
  have col (c : K) :
      (5/12 : ℝ)*(∑ j ∈ B c, (w j)^2) ≤ (f c x-f c y)^2 ∧
      (f c x-f c y)^2 ≤ (5/3 : ℝ)*(∑ j ∈ B c, (w j)^2) := by
    have H := palette_energy (B c) w (∑ j ∈ B c, |w j|)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun j hj t ht hne => sep j t hne
        (Or.inr (Eq.trans ((memB c j).mp hj) ((memB c t).mp ht).symm)))
      (fun j hj => Finset.single_le_sum (fun t _ => abs_nonneg (w t)) hj)
    simpa only [f,w,Finset.sum_sub_distrib] using H.2
  have axes : (∑ i, ∑ j ∈ A i, (w j)^2) = ∑ j, (w j)^2 :=
    palette_fibers axis (fun j => (w j)^2)
  have colors : (∑ c, ∑ j ∈ B c, (w j)^2) = ∑ j, (w j)^2 :=
    palette_fibers color (fun j => (w j)^2)
  have R₁ := Finset.sum_le_sum (s := Finset.univ) (fun (i : I) _ => (row i).1)
  have R₂ := Finset.sum_le_sum (s := Finset.univ) (fun (i : I) _ => (row i).2)
  have C₁ := Finset.sum_le_sum (s := Finset.univ) (fun (c : K) _ => (col c).1)
  have C₂ := Finset.sum_le_sum (s := Finset.univ) (fun (c : K) _ => (col c).2)
  simp only [← Finset.mul_sum] at R₁ R₂ C₁ C₂
  rw [axes] at R₁ R₂
  rw [colors] at C₁ C₂
  have N : 0 ≤ ∑ i, (v i x-v i y)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor <;> linarith only [R₁,R₂,C₁,C₂,N]

-- Cut a finite positive spectrum after each gap larger than a factor of 128.
-- Every scale in an expanded band has a witness in the original spectrum.
private theorem palette_spectrum_bands (T : Finset ℝ) (hp : ∀ s ∈ T, 0 < s) :
    ∃ (E : Finset ℝ) (lo : ↥E → ℝ),
      (∀ j, 0 < lo j ∧ lo j ≤ (j : ℝ)) ∧
      (∀ s ∈ T, ∃ j : E, lo j ≤ s ∧ s ≤ (j : ℝ)) ∧
      (∀ j k : E, (j : ℝ) < (k : ℝ) → 128*(j : ℝ) < lo k) ∧
      (∀ (j : E) (q : ℝ), lo j ≤ q → q ≤ 128*(j : ℝ) →
        ∃ s ∈ T, s ≤ q ∧ q ≤ 128*s) := by
  classical
  let E := T.filter (fun u => ∀ s ∈ T, u < s → 128*u < s)
  have memE (u : ℝ) : u ∈ E ↔ u ∈ T ∧ ∀ s ∈ T, u < s → 128*u < s :=
    Finset.mem_filter
  let G (j : E) := T.filter (fun s => s ≤ (j : ℝ) ∧ ∀ e ∈ E, e < (j : ℝ) → e < s)
  have memG (j : E) (s : ℝ) : s ∈ G j ↔
      s ∈ T ∧ s ≤ (j : ℝ) ∧ ∀ e ∈ E, e < (j : ℝ) → e < s :=
    Finset.mem_filter
  have hG (j : E) : (G j).Nonempty :=
    ⟨j, (memG j j).mpr ⟨((memE j).mp j.property).1, le_rfl, fun _ _ h => h⟩⟩
  let lo (j : E) := (G j).min' (hG j)
  have hlo (j : E) := (memG j (lo j)).mp (Finset.min'_mem (G j) (hG j))
  refine ⟨E, lo, fun j => ⟨hp _ (hlo j).1, (hlo j).2.1⟩, ?_, ?_, ?_⟩
  · intro s hs
    let t := T.max' ⟨s,hs⟩
    have ht : t ∈ E := (memE t).mpr ⟨Finset.max'_mem T _, by
      intro u hu htu
      exact False.elim ((not_lt_of_ge (Finset.le_max' T u hu)) htu)⟩
    let F := E.filter (fun e => s ≤ e)
    have hf : F.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, Finset.le_max' T s hs⟩⟩
    let m := F.min' hf
    have hm : m ∈ E ∧ s ≤ m :=
      (show m ∈ F ↔ m ∈ E ∧ s ≤ m from Finset.mem_filter).mp (Finset.min'_mem F hf)
    let j : E := ⟨m,hm.1⟩
    have hg : s ∈ G j := (memG j s).mpr ⟨hs,hm.2,by
      intro e he hej
      by_contra hn
      have heF : e ∈ F := Finset.mem_filter.mpr ⟨he, le_of_not_gt hn⟩
      exact (not_lt_of_ge (Finset.min'_le F e heF)) hej⟩
    exact ⟨j, Finset.min'_le (G j) s hg, hm.2⟩
  · intro j k hjk
    exact ((memE j).mp j.property).2 _ (hlo k).1 ((hlo k).2.2 j j.property hjk)
  · intro j q h₁ h₂
    by_cases hu : (j : ℝ) ≤ q
    · exact ⟨j, ((memE j).mp j.property).1, hu, h₂⟩
    let F := T.filter (fun s => s ≤ q)
    have hF : lo j ∈ F := Finset.mem_filter.mpr ⟨(hlo j).1,h₁⟩
    let z := F.max' ⟨_,hF⟩
    have hz : z ∈ T ∧ z ≤ q :=
      (show z ∈ F ↔ z ∈ T ∧ z ≤ q from Finset.mem_filter).mp (Finset.max'_mem F _)
    refine ⟨z,hz.1,hz.2,?_⟩
    by_contra! hbad
    have he : z ∈ E := (memE z).mpr ⟨hz.1,by
      intro w hw hzw
      by_cases hwq : w ≤ q
      · have hwF : w ∈ F := Finset.mem_filter.mpr ⟨hw,hwq⟩
        exact False.elim ((not_lt_of_ge (Finset.le_max' F w hwF)) hzw)
      · exact lt_trans hbad (lt_of_not_ge hwq)⟩
    have zl := (hlo j).2.2 z he (lt_of_le_of_lt hz.2 (lt_of_not_ge hu))
    exact (not_lt_of_ge (Finset.le_max' F (lo j) hF)) zl

private theorem palette_color_intervals {J : Type*} [Fintype J]
    (lo hi : J → ℝ) (n : ℕ)
    (cap : ∀ (m : J) (A : Finset J),
      (∀ t ∈ A, lo t ≤ lo m ∧ lo m ≤ 128*hi t) → A.card ≤ n) :
    ∃ C : J → Fin (n+1), ∀ j t, j ≠ t → C j = C t →
      128*hi j ≤ lo t ∨ 128*hi t ≤ lo j := by
  classical
  have aux (A : Finset J) : ∃ C : J → Fin (n+1),
      ∀ j ∈ A, ∀ t ∈ A, j ≠ t → C j = C t → 128*hi j ≤ lo t ∨ 128*hi t ≤ lo j := by
    induction A using Finset.strongInductionOn
    rename_i A ih
    by_cases hA : A.Nonempty
    · obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image A lo hA
      obtain ⟨old,hold⟩ := ih (A.erase m) (Finset.erase_ssubset hm)
      let V := (A.erase m).filter (fun t => lo m ≤ 128*hi t)
      have memV (t : J) : t ∈ V ↔ t ∈ A.erase m ∧ lo m ≤ 128*hi t := Finset.mem_filter
      have hV := cap m V (by
        intro t ht
        obtain ⟨ha,hb⟩ := (memV t).mp ht
        exact ⟨hmax t (Finset.mem_of_mem_erase ha),hb⟩)
      have hb : (V.image old).card ≤ n := Finset.card_image_le.trans hV
      obtain ⟨c,hc⟩ : ∃ c : Fin (n+1), c ∉ V.image old := by
        by_contra hno
        have sub : (Finset.univ : Finset (Fin (n+1))) ⊆ V.image old := by
          intro c _
          by_contra h
          exact hno ⟨c,h⟩
        have hcard := Finset.card_le_card sub
        simp only [Finset.card_univ, Fintype.card_fin] at hcard
        omega
      let C (j : J) := if j = m then c else old j
      have chk (j : J) (hj : j ∈ A) (hne : j ≠ m) (he : c = old j) :
          128*hi j ≤ lo m := by
        by_contra! h
        have hjV := (memV j).mpr ⟨Finset.mem_erase.mpr ⟨hne,hj⟩,h.le⟩
        apply hc
        rw [he]
        exact Finset.mem_image_of_mem old hjV
      refine ⟨C, ?_⟩
      intro j hj t ht hne he
      by_cases hjm : j = m
      · subst j
        have htm : t ≠ m := Ne.symm hne
        exact Or.inr (chk t ht htm (by simpa only [C,if_pos rfl,if_neg htm] using he))
      by_cases htm : t = m
      · subst t
        exact Or.inl (chk j hj hjm (by simpa only [C,if_pos rfl,if_neg hjm] using he.symm))
      exact hold j (Finset.mem_erase.mpr ⟨hjm,hj⟩) t (Finset.mem_erase.mpr ⟨htm,ht⟩)
        hne (by simpa only [C,if_neg hjm,if_neg htm] using he)
    · exact ⟨fun _ => 0, fun j hj => False.elim (hA ⟨j,hj⟩)⟩
  obtain ⟨C,hC⟩ := aux Finset.univ
  exact ⟨C,fun j t => hC j (Finset.mem_univ j) t (Finset.mem_univ t)⟩

-- The dimension depends only on the largest number of axes with a
-- realized increment in a common [q/128,q], not on the number of scales.
set_option maxHeartbeats 1000000 in
theorem spectral_multiplicity_chart {X I : Type*} [Fintype I]
    (v : I → X → ℝ) (T : I → Finset ℝ) (n : ℕ)
    (hp : ∀ i, ∀ s ∈ T i, 0 < s)
    (hT : ∀ i x y, v i x ≠ v i y → |v i x-v i y| ∈ T i)
    (cap : ∀ q : ℝ, 0 < q → ∀ A : Finset I,
      (∀ i ∈ A, ∃ s ∈ T i, s ≤ q ∧ q ≤ 128*s) → A.card ≤ n) :
    ∃ f : Fin (n+1) → X → ℝ, ∀ x y,
      (1/5 : ℝ) * (∑ i, (v i x-v i y)^2) ≤ ∑ c, (f c x-f c y)^2 ∧
      (∑ c, (f c x-f c y)^2) ≤ 3 * ∑ i, (v i x-v i y)^2 := by
  classical
  choose E lower hw cover apart witness using fun i => palette_spectrum_bands (T i) (hp i)
  let J := Σ i : I, ↥(E i)
  let axis (j : J) : I := j.1
  let lo (j : J) : ℝ := lower j.1 j.2
  let hi (j : J) : ℝ := j.2.val
  have different (j t : J) (hne : j ≠ t) (he : axis j = axis t) :
      128*hi j < lo t ∨ 128*hi t < lo j := by
    rcases j with ⟨i,u⟩
    rcases t with ⟨k,w⟩
    change i = k at he
    subst k
    have hval : u.val ≠ w.val := by
      intro h
      have eu : u = w := Subtype.ext h
      exact hne (by cases eu; rfl)
    rcases lt_or_gt_of_ne hval with h | h
    · exact Or.inl (apart i u w h)
    · exact Or.inr (apart i w u h)
  have localCap (m : J) (A : Finset J)
      (hall : ∀ t ∈ A, lo t ≤ lo m ∧ lo m ≤ 128*hi t) : A.card ≤ n := by
    have inj : Set.InjOn axis (A : Set J) := by
      intro j hj t ht he
      by_contra hne
      rcases different j t hne he with h | h
      · exact (not_lt_of_ge ((hall t ht).1.trans (hall j hj).2)) h
      · exact (not_lt_of_ge ((hall j hj).1.trans (hall t ht).2)) h
    have hc : (A.image axis).card = A.card := by
      first | exact Finset.card_image_of_injOn inj | exact Finset.card_image_iff.mpr inj
    rw [← hc]
    apply cap (lo m) (hw m.1 m.2).1
    intro i hi'
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi'
    exact witness j.1 j.2 (lo m) (hall j hj).1 (hall j hj).2
  obtain ⟨C,hC⟩ := palette_color_intervals lo hi n localCap
  refine spectral_band_palette_chart v axis C lo hi
    (fun j => (hw j.1 j.2).1) (fun j => (hw j.1 j.2).2) ?_ ?_
  · intro i x y he
    obtain ⟨u,hl,hr⟩ := cover i _ (hT i x y he)
    exact ⟨(⟨i,u⟩ : J),rfl,hl,hr⟩
  · intro j t hne h
    rcases h with ha | hc
    · rcases different j t hne ha with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    · exact hC j t hne hc



end Problem
