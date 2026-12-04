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

section
set_option maxHeartbeats 4000000

private theorem qb_net {X : Type*} [PseudoMetricSpace X]
    (s : ℝ) (hs : 0 < s) (A : Finset X) :
    ∃ N : Finset X, N ⊆ A ∧
      (∀ u ∈ N, ∀ v ∈ N, u ≠ v → s ≤ dist u v) ∧
      ∀ x ∈ A, ∃ u ∈ N, dist x u < s := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, fun _ hx => hx, by simp, by simp⟩
  | @insert z A hz ih =>
    obtain ⟨N, hN, sep, cov⟩ := ih
    by_cases H : ∃ u ∈ N, dist z u < s
    · refine ⟨N, fun _ hu => Finset.mem_insert_of_mem (hN hu), sep, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact H
      · exact cov x hx
    · have far (u : X) (hu : u ∈ N) : s ≤ dist z u :=
        le_of_not_gt (fun e => H ⟨u, hu, e⟩)
      refine ⟨insert z N, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact Finset.mem_insert_self ..
        · exact Finset.mem_insert_of_mem (hN hu)
      · intro u hu v hv huv
        by_cases eu : u = z
        · subst u
          exact far v ((Finset.mem_insert.mp hv).resolve_left huv.symm)
        by_cases ev : v = z
        · subst v
          rw [dist_comm]
          exact far u ((Finset.mem_insert.mp hu).resolve_left eu)
        exact sep u ((Finset.mem_insert.mp hu).resolve_left eu)
          v ((Finset.mem_insert.mp hv).resolve_left ev) huv
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨_, Finset.mem_insert_self .., by simpa using hs⟩
        · obtain ⟨u, hu, hd⟩ := cov x hx
          exact ⟨u, Finset.mem_insert_of_mem hu, hd⟩

private theorem qb_color {X : Type*} [PseudoMetricSpace X]
    (N : Finset X) (K : ℕ) (R : ℝ)
    (cap : ∀ z : X, (N.filter fun u => dist u z < R).card ≤ K) :
    ∃ col : X → Fin (K+1), ∀ u ∈ N, ∀ v ∈ N,
      u ≠ v → col u = col v → R ≤ dist u v := by
  classical
  have aux (A : Finset X) (hA : A ⊆ N) :
      ∃ col : X → Fin (K+1), ∀ u ∈ A, ∀ v ∈ A,
        u ≠ v → col u = col v → R ≤ dist u v := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert z A hz ih =>
      have sub : A ⊆ N := fun _ hu => hA (Finset.mem_insert_of_mem hu)
      obtain ⟨col, hcol⟩ := ih sub
      let B := A.filter fun u => dist u z < R
      let U := B.image col
      have count : U.card ≤ K := calc
        U.card ≤ B.card := Finset.card_image_le
        _ ≤ (N.filter fun u => dist u z < R).card := by
          apply Finset.card_le_card
          intro u hu
          obtain ⟨ha, hd⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨sub ha, hd⟩
        _ ≤ K := cap z
      obtain ⟨k, hk⟩ : ∃ k : Fin (K+1), k ∉ U := by
        by_contra! all
        have H := Finset.card_le_card
          (show (Finset.univ : Finset (Fin (K+1))) ⊆ U from fun u _ => all u)
        simp only [Finset.card_univ, Fintype.card_fin] at H
        omega
      have far (v : X) (hv : v ∈ A) (he : k = col v) : R ≤ dist v z := by
        by_contra! hd
        exact hk (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hd⟩, he.symm⟩)
      refine ⟨fun u => if u = z then k else col u, ?_⟩
      intro u hu v hv huv he
      by_cases eu : u = z
      · subst u
        rw [dist_comm]
        exact far v ((Finset.mem_insert.mp hv).resolve_left huv.symm)
          (by simpa [huv.symm] using he)
      by_cases ev : v = z
      · subst v
        exact far u ((Finset.mem_insert.mp hu).resolve_left eu)
          (by simpa [eu] using he.symm)
      exact hcol u ((Finset.mem_insert.mp hu).resolve_left eu)
        v ((Finset.mem_insert.mp hv).resolve_left ev) huv (by simpa [eu, ev] using he)
  exact aux N (fun _ hu => hu)

private theorem qb_envelope {X : Type*} (A : Finset X) (g : X → X → ℝ) :
    ∃ G : X → ℝ, (∀ x, 0 ≤ G x) ∧
      (∀ u ∈ A, ∀ x, g u x ≤ G x) ∧
      ∀ x t, 0 ≤ t → (∀ u ∈ A, g u x ≤ t) → G x ≤ t := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => le_rfl, by simp, fun _ _ ht _ => ht⟩
  | @insert z A hz ih =>
    obtain ⟨G, G0, dom, least⟩ := ih
    refine ⟨fun x => max (g z x) (G x), fun x => (G0 x).trans (le_max_right ..), ?_, ?_⟩
    · intro u hu x
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact le_max_left ..
      · exact (dom u hu x).trans (le_max_right ..)
    · intro x t ht H
      exact max_le (H z (Finset.mem_insert_self ..))
        (least x t ht (fun u hu => H u (Finset.mem_insert_of_mem hu)))

private def qbBarrier {X : Type*} [PseudoMetricSpace X]
    (H s : ℝ) (x : X) (g : X → ℝ) : Prop :=
  (∀ z, 0 ≤ g z ∧ g z ≤ H) ∧
  (∀ u v, |g u - g v| ≤ (dist u v)^2 / H) ∧
  16*s ≤ g x ∧ ∀ z, H/2 ≤ dist z x → g z = 0

private theorem qb_level {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) (k : ℕ) (H s : ℝ)
    (hH : 0 < H) (hs : 0 < s) (hs4 : s ≤ H/4)
    (hpack : 4*H ≤ (2:ℝ)^k*(s/2)) :
    ∃ G : Fin (b^k+1) → S → ℝ,
      (∀ c x, 0 ≤ G c x ∧ G c x ≤ H) ∧
      (∀ c x y, |G c x - G c y| ≤ (dist x y)^2 / H) ∧
      ∀ x y, H ≤ dist x y → dist x y ≤ 2*H →
        (∃ g, qbBarrier H s x g) → ∃ c, 15*s ≤ G c x - G c y := by
  classical
  let good (x : S) : Prop := ∃ g, qbBarrier H s x g
  let A := Finset.univ.filter good
  obtain ⟨N, sub, sep, cov⟩ := qb_net s hs A
  have cap (z : S) : (N.filter fun u => dist u z < 4*H).card ≤ b^k := by
    let B := N.filter fun u => dist u z < 4*H
    apply prism_pack_labels hb (fun u : S => u) (s/2) (by positivity) k z B
    · intro u hu
      exact lt_of_lt_of_le (show dist u z < 4*H from (Finset.mem_filter.mp hu).2) hpack
    · intro u hu v hv huv
      rw [show 2*(s/2) = s by ring]
      exact sep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
  obtain ⟨col, clash⟩ := qb_color N (b^k) (4*H) cap
  let g (u : S) : S → ℝ := if h : good u then Classical.choose h else fun _ => 0
  have spec (u : S) (hu : u ∈ N) : qbBarrier H s u (g u) := by
    have hg : good u := (Finset.mem_filter.mp (sub hu)).2
    simpa only [g, dif_pos hg] using Classical.choose_spec hg
  let B (c : Fin (b^k+1)) := N.filter fun u => col u = c
  have env (c : Fin (b^k+1)) := qb_envelope (B c) g
  choose G G0 dom least using env
  have one (c : Fin (b^k+1)) (x y : S) :
      G c x ≤ G c y + (dist x y)^2 / H := by
    apply least c x _ (add_nonneg (G0 c y) (by positivity))
    intro u hu
    have J := (abs_le.mp ((spec u (Finset.mem_filter.mp hu).1).2.1 x y)).2
    linarith only [J, dom c u hu y]
  refine ⟨G, ?_, ?_, ?_⟩
  · intro c x
    exact ⟨G0 c x, least c x H hH.le
      (fun u hu => ((spec u (Finset.mem_filter.mp hu).1).1 x).2)⟩
  · intro c x y
    have J := one c y x
    rw [dist_comm y x] at J
    exact abs_le.mpr ⟨by linarith only [J], by linarith only [one c x y]⟩
  · intro x y hlo hhi hx
    have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    obtain ⟨u, hu, hxu⟩ := cov x hxA
    refine ⟨col u, ?_⟩
    have small : (dist u x)^2 / H ≤ s := by
      rw [dist_comm u x]
      apply (div_le_iff₀ hH).mpr
      calc
        _ ≤ s^2 := pow_le_pow_left₀ dist_nonneg hxu.le 2
        _ ≤ s*H := by nlinarith only [mul_nonneg hs.le (show 0 ≤ H-s by linarith)]
    have gx := (abs_le.mp (((spec u hu).2.1 u x).trans small)).2
    have gx' := dom (col u) u (Finset.mem_filter.mpr ⟨hu, rfl⟩) x
    have gy : G (col u) y ≤ 0 := by
      apply least _ _ _ le_rfl
      intro v hv
      have hvN : v ∈ N := (Finset.mem_filter.mp hv).1
      have he : col v = col u := (Finset.mem_filter.mp hv).2
      apply le_of_eq
      apply (spec v hvN).2.2.2
      by_cases e : v = u
      · subst v
        rw [dist_comm y u]
        linarith only [dist_triangle x u y, hlo, hxu, hs4, hH]
      · have J := clash u hu v hvN (Ne.symm e) he.symm
        have J' := dist_triangle u x v
        rw [dist_comm u x] at J'
        linarith only [J, J', dist_triangle x y v, hxu, hs4, hhi, hH]
    linarith only [(spec u hu).2.2.1, gx, gx', gy]

private theorem qb_kept_sum (m n i : ℕ) (hm : 4 ≤ m) (hi : i < n)
    (h : ℕ → ℝ) (hh : ∀ j, 0 < h j) (step : ∀ j, h (j+1) = 2*h j)
    (d : ℝ) (hd : 0 ≤ d) (hd2 : d ≤ 2*h i) (u : ℕ → ℝ)
    (osc : ∀ j, |u j| ≤ h j) (quad : ∀ j, |u j| ≤ d^2 / h j)
    (off : ∀ j, j % m ≠ i % m → u j = 0)
    (gain : 15*(h i / (2:ℝ)^m) ≤ u i) :
    h i / (2:ℝ)^m ≤ |∑ j ∈ Finset.range n, u j| := by
  let T : ℝ := 2^m
  have hT : 0 < T := by dsimp [T]; positivity
  let s := h i / T
  have hs : 0 < s := div_pos (hh i) hT
  let W (k : ℕ) := ∑ j ∈ Finset.range k, u j
  have ws (k : ℕ) : W (k+1) = W k + u k := Finset.sum_range_succ ..
  have shift (j t : ℕ) : h (j+t) = (2:ℝ)^t * h j := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.add_succ, step, ih, pow_succ]; ring
  have mono : Monotone h := monotone_nat_of_le_succ fun j => by
    rw [step j]
    linarith only [hh j]
  have gap {j k : ℕ} (hlt : j < k) (he : j % m = k % m) : j+m ≤ k := by
    have A := Nat.mod_add_div j m
    have B := Nat.mod_add_div k m
    have H : j / m < k / m := by
      by_contra! hn
      have J := Nat.mul_le_mul_left m hn
      omega
    have J := Nat.mul_le_mul_left m (show j/m+1 ≤ k/m from H)
    rw [Nat.mul_add, Nat.mul_one] at J
    omega
  have basic (k : ℕ) : |W k| ≤ h k := by
    induction k with
    | zero => simpa [W] using (hh 0).le
    | succ k ih =>
      rw [ws, step k]
      exact (abs_add_le ..).trans (by linarith only [ih, osc k])
  have pre (k : ℕ) (hk : k ≤ i) : |W k| ≤ 2*s := by
    induction k with
    | zero => simpa [W] using (show 0 ≤ 2*s by positivity)
    | succ j ih =>
      by_cases e : j % m = i % m
      · have H := mono (gap (show j < i by omega) e)
        rw [shift j m] at H
        have J : h j ≤ s := (le_div_iff₀ hT).mpr (by
          change h j * (2:ℝ)^m ≤ h i
          rw [mul_comm]
          exact H)
        exact (basic (j+1)).trans (by rw [step j]; linarith only [J])
      · rw [ws, off j e, add_zero]
        exact ih (by omega)
  have tail (k t : ℕ) : |W (k+t) - W k| ≤ 2*d^2 / h k := by
    induction t generalizing k with
    | zero =>
      have hk := hh k
      simp only [Nat.add_zero, sub_self, abs_zero]
      positivity
    | succ t ih =>
      have E : W (k+(t+1)) - W k = (W ((k+1)+t) - W (k+1)) + u k := by
        rw [show k+(t+1) = (k+1)+t by omega, ws k]
        ring
      rw [E]
      apply (abs_add_le ..).trans
      have A := ih (k+1)
      rw [step k, show 2*d^2 / (2*h k) = d^2 / h k by
        field_simp [(hh k).ne'] <;> ring] at A
      calc
        _ ≤ d^2 / h k + d^2 / h k := add_le_add A (quad k)
        _ = 2*d^2 / h k := by ring
  have flat (t : ℕ) (ht : i+1+t ≤ i+m) : W (i+1+t) = W (i+1) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have ne : (i+1+t) % m ≠ i % m := by
        intro he
        have H := gap (show i < i+1+t by omega) he.symm
        omega
      change W ((i+1+t)+1) = _
      rw [ws, off _ ne, add_zero]
      exact ih (by omega)
  have flat' (j : ℕ) (hj : i+1 ≤ j) (hj' : j ≤ i+m) : W j = W (i+1) := by
    have E : i+1+(j-(i+1)) = j := by omega
    simpa only [E] using flat (j-(i+1)) (by omega)
  have post : |W n - W (i+1)| ≤ 8*s := by
    by_cases hn : n ≤ i+m
    · rw [flat' n (by omega) hn, sub_self, abs_zero]
      positivity
    · rw [← flat' (i+m) (by omega) le_rfl]
      have J := tail (i+m) (n-(i+m))
      rw [show i+m+(n-(i+m)) = n by omega, shift i m] at J
      apply J.trans
      change 2*d^2 / (T*h i) ≤ 8*s
      apply (div_le_iff₀ (mul_pos hT (hh i))).mpr
      have E : 8*s*(T*h i) = 8*(h i)^2 := calc
        _ = 8*(s*T)*h i := by ring
        _ = _ := by rw [show s*T = h i from div_mul_cancel₀ _ hT.ne']; ring
      rw [E]
      nlinarith only [pow_le_pow_left₀ hd hd2 2]
  change 15*s ≤ u i at gain
  change s ≤ |W n|
  linarith only [(abs_le.mp (pre i le_rfl)).1, (abs_le.mp post).1,
    ws i, gain, hs, le_abs_self (W n)]

theorem simultaneous_quadratic_barrier_chart
    {S : Set RealL2} [Fintype S] {b : ℕ} (hb : DoublingAtMost S b)
    (m n : ℕ) (hm : 4 ≤ m) (h : ℕ → ℝ) (hh : ∀ i, 0 < h i)
    (step : ∀ i, h (i+1) = 2 * h i) :
    ∃ F : Fin m → Fin (b^(m+4)+1) → S → ℝ,
      (∀ r c x y, |F r c x - F r c y| ≤ 3 * dist x y) ∧
      ∀ i < n, ∀ x y : S, h i ≤ dist x y → dist x y ≤ 2 * h i →
        (∃ g : S → ℝ,
          (∀ z, 0 ≤ g z ∧ g z ≤ h i) ∧
          (∀ u v, |g u - g v| ≤ (dist u v)^2 / h i) ∧
          16 * (h i / (2:ℝ)^m) ≤ g x ∧
          ∀ z, h i / 2 ≤ dist z x → g z = 0) →
        ∃ r c, h i / (2:ℝ)^m ≤ |F r c x - F r c y| := by
  classical
  let T : ℝ := 2^m
  have h16 : (16:ℝ) ≤ T := calc
    (16:ℝ) = 2^4 := by norm_num
    _ ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hm
  have hT : 0 < T := by linarith
  have Q (i : ℕ) : 0 < h i / T := div_pos (hh i) hT
  have Qmul (i : ℕ) : (h i / T)*T = h i := div_mul_cancel₀ _ hT.ne'
  have Q4 (i : ℕ) : h i / T ≤ h i / 4 := by
    nlinarith only [Qmul i, mul_nonneg (Q i).le (show 0 ≤ T-4 by linarith)]
  have Qpack (i : ℕ) : 4*h i ≤ (2:ℝ)^(m+4)*((h i / T)/2) := by
    rw [pow_add]
    change 4*h i ≤ T * 2^4 * ((h i / T)/2)
    calc
      _ ≤ 8*h i := by linarith only [hh i]
      _ = 8*((h i / T)*T) := by rw [Qmul]
      _ = _ := by ring
  have lev (i : ℕ) := qb_level hb (m+4) (h i) (h i/T) (hh i) (Q i) (Q4 i) (Qpack i)
  choose G bounds smooth detect using lev
  let L (r : Fin m) (c : Fin (b^(m+4)+1)) (j : ℕ) (x : S) :=
    if j % m = r.val then G j c x else 0
  have osc (r : Fin m) (c : Fin (b^(m+4)+1)) (j : ℕ) (x y : S) :
      |L r c j x - L r c j y| ≤ h j := by
    by_cases e : j % m = r.val
    · simp only [L, if_pos e]
      exact abs_le.mpr ⟨by linarith only [(bounds j c y).2, (bounds j c x).1],
        by linarith only [(bounds j c x).2, (bounds j c y).1]⟩
    · simpa [L, e] using (hh j).le
  have quad (r : Fin m) (c : Fin (b^(m+4)+1)) (j : ℕ) (x y : S) :
      |L r c j x - L r c j y| ≤ (dist x y)^2 / h j := by
    by_cases e : j % m = r.val
    · simpa only [L, if_pos e] using smooth j c x y
    · have hj := hh j
      simpa [L, e] using (show 0 ≤ (dist x y)^2 / h j by positivity)
  let F (r : Fin m) (c : Fin (b^(m+4)+1)) (x : S) := ∑ j ∈ Finset.range n, L r c j x
  refine ⟨F, ?_, ?_⟩
  · intro r c
    exact route_dyadic_scalar_glue n h hh step (L r c)
      (fun j _ => osc r c j) (fun j _ => quad r c j)
  intro i hi x y hlo hhi hx
  obtain ⟨c, gain⟩ := detect i x y hlo hhi hx
  let r : Fin m := ⟨i % m, Nat.mod_lt _ (by omega)⟩
  refine ⟨r, c, ?_⟩
  have J := qb_kept_sum m n i hm hi h hh step (dist x y) dist_nonneg hhi
    (fun j => L r c j x - L r c j y) (fun j => osc r c j x y) (fun j => quad r c j x y)
    (by intro j e; simp [L, r, e]) (by simpa [L, r] using gain)
  simpa only [F, Finset.sum_sub_distrib] using J

private theorem qb_potential {X : Type*} [PseudoMetricSpace X]
    (H s : ℝ) (hH : 0 < H) (hcap : 16*s ≤ H) (x : X)
    (hexit : ∀ (k : ℕ) (p : ℕ → X), p 0 = x → H/2 ≤ dist (p k) x →
      16*s ≤ ∑ j ∈ Finset.range k, (dist (p j) (p (j+1)))^2 / H) :
    ∃ g : X → ℝ, qbBarrier H s x g := by
  classical
  let work (k : ℕ) (p : ℕ → X) :=
    ∑ j ∈ Finset.range k, (dist (p j) (p (j+1)))^2 / H
  let C (u : X) : Set ℝ := {t | t = H ∨ ∃ (k : ℕ) (p : ℕ → X),
    p 0 = u ∧ H/2 ≤ dist (p k) x ∧ t = work k p}
  have cap (u : X) : H ∈ C u := Or.inl rfl
  have non (u : X) : (C u).Nonempty := ⟨H, cap u⟩
  have low (u : X) (t : ℝ) (ht : t ∈ C u) : 0 ≤ t := by
    rcases ht with e | ⟨k, p, _, _, e⟩
    · rw [e]; exact hH.le
    · rw [e]
      exact Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) hH.le
  have bd (u : X) : BddBelow (C u) := ⟨0, fun t ht => low u t ht⟩
  let g (u : X) := sInf (C u)
  have top (u : X) : g u ≤ H := csInf_le (bd u) (cap u)
  have bot (u : X) : 0 ≤ g u := le_csInf (non u) (low u)
  have one (u v : X) : g u ≤ g v + dist u v ^ 2 / H := by
    have A : g u - dist u v ^ 2 / H ≤ g v := by
      apply le_csInf (non v)
      intro t ht
      rcases ht with e | ⟨k, p, hp, he, hc⟩
      · rw [e]
        linarith only [top u, div_nonneg (sq_nonneg (dist u v)) hH.le]
      · let w : ℕ → X := fun j => Nat.casesOn j u p
        have we : work (k+1) w = work k p + dist u v ^ 2 / H := by
          unfold work
          rw [Finset.sum_range_succ']
          first
          | change (∑ j ∈ Finset.range k, (dist (p j) (p (j+1)))^2 / H) +
                dist u (p 0)^2/H = _
            rw [hp]
          | change dist u (p 0)^2/H +
                (∑ j ∈ Finset.range k, (dist (p j) (p (j+1)))^2 / H) = _
            rw [hp, add_comm]
        have mem : t + dist u v ^ 2 / H ∈ C u := by
          refine Or.inr ⟨k+1, w, rfl, ?_, ?_⟩
          · exact he
          · rw [we, hc]
        have J : g u ≤ t + dist u v ^ 2 / H := csInf_le (bd u) mem
        linarith only [J]
    linarith only [A]
  refine ⟨g, fun u => ⟨bot u, top u⟩, ?_, ?_, ?_⟩
  · intro u v
    have J := one v u
    rw [dist_comm v u] at J
    exact abs_le.mpr ⟨by linarith only [J], by linarith only [one u v]⟩
  · apply le_csInf (non x)
    intro t ht
    rcases ht with e | ⟨k, p, hp, he, hc⟩
    · rw [e]; exact hcap
    · rw [hc]; exact hexit k p hp he
  · intro z hz
    have mem : (0 : ℝ) ∈ C z :=
      Or.inr ⟨0, fun _ => z, rfl, hz, by simp [work]⟩
    exact le_antisymm (csInf_le (bd z) mem) (bot z)

theorem simultaneous_cheap_chain_alternative
    {S : Set RealL2} [Fintype S] {b : ℕ} (hb : DoublingAtMost S b)
    (m n : ℕ) (hm : 4 ≤ m) (h : ℕ → ℝ) (hh : ∀ i, 0 < h i)
    (step : ∀ i, h (i+1) = 2 * h i) :
    ∃ F : Fin m → Fin (b^(m+4)+1) → S → ℝ,
      (∀ r c x y, |F r c x - F r c y| ≤ 3 * dist x y) ∧
      ∀ i < n, ∀ x y : S, h i ≤ dist x y → dist x y ≤ 2 * h i →
        (∃ r c, h i / (2:ℝ)^m ≤ |F r c x - F r c y|) ∨
        ∀ z : S, z = x ∨ z = y →
          ∃ (k : ℕ) (p : ℕ → S), p 0 = z ∧ h i / 2 ≤ dist (p k) z ∧
            (∑ j ∈ Finset.range k, (dist (p j) (p (j+1)))^2 / h i) <
              16 * (h i / (2:ℝ)^m) := by
  classical
  obtain ⟨F, hF, detect⟩ := simultaneous_quadratic_barrier_chart hb m n hm h hh step
  refine ⟨F, hF, ?_⟩
  intro i hi x y hlo hhi
  by_cases hit : ∃ r c, h i / (2:ℝ)^m ≤ |F r c x - F r c y|
  · exact Or.inl hit
  apply Or.inr
  intro z hz
  by_contra hn
  have H (k : ℕ) (p : ℕ → S) (hp : p 0 = z) (he : h i / 2 ≤ dist (p k) z) :
      16 * (h i / (2:ℝ)^m) ≤ ∑ j ∈ Finset.range k, (dist (p j) (p (j+1)))^2 / h i :=
    le_of_not_gt (fun hl => hn ⟨k, p, hp, he, hl⟩)
  have ht : 0 < (2:ℝ)^m := by positivity
  have h16 : (16:ℝ) ≤ 2^m := calc
    (16:ℝ) = 2^4 := by norm_num
    _ ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hm
  have hcap : 16 * (h i / (2:ℝ)^m) ≤ h i := calc
    _ ≤ (2:ℝ)^m * (h i / (2:ℝ)^m) :=
      mul_le_mul_of_nonneg_right h16 (div_pos (hh i) ht).le
    _ = h i := by rw [mul_comm, div_mul_cancel₀ _ ht.ne']
  have Z := qb_potential (h i) (h i / (2:ℝ)^m) (hh i) hcap z H
  apply hit
  rcases hz with ex | ey
  · rw [ex] at Z
    exact detect i hi x y hlo hhi Z
  · rw [ey] at Z
    have lo : h i ≤ dist y x := by rwa [dist_comm y x]
    have up : dist y x ≤ 2 * h i := by rwa [dist_comm y x]
    obtain ⟨r, c, hc⟩ := detect i hi y x lo up Z
    exact ⟨r, c, by simpa only [abs_sub_comm (F r c y) (F r c x)] using hc⟩

end



end Problem
