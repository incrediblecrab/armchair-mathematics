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

-- from e11/library/l00
namespace DemandCuts

theorem count_of_scalar_detectors
    {X : Type*} [PseudoMetricSpace X] {n k C : ℕ}
    (p q : Fin n → Fin n → X) (τ : Fin n → Fin n → ℝ)
    (hcut : ∀ g : X → ℝ, (∀ x y, dist (g x) (g y) ≤ dist x y) →
      ∃ U : Fin C → Set (Fin n), ∀ i j, i < j →
        τ i j ≤ dist (g (p i j)) (g (q i j)) →
          ∃ s, i ∈ U s ∧ j ∉ U s)
    (G : Fin k → X → ℝ)
    (hG : ∀ t x y, dist (G t x) (G t y) ≤ dist x y)
    (hsep : ∀ i j, i < j → ∃ t,
      τ i j ≤ dist (G t (p i j)) (G t (q i j))) :
    n ≤ 2 ^ (k * C) := by
  classical
  choose U hU using fun t => hcut (G t) (hG t)
  let code (i : Fin n) (t : Fin k) (s : Fin C) : Bool :=
    decide (i ∈ U t s)
  have different (i j : Fin n) (hij : i < j) : code i ≠ code j := by
    obtain ⟨t, ht⟩ := hsep i j hij
    obtain ⟨s, hi, hj⟩ := hU t i j hij ht
    intro he
    have hbit := congrFun (congrFun he t) s
    simpa [code, hi, hj] using hbit
  have inj : Function.Injective code := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (different i j hij he).elim
    · exact hij
    · exact (different j i hji he.symm).elim
  simpa [Fintype.card_fun, ← pow_mul, Nat.mul_comm] using
    Fintype.card_le_of_injective code inj

end DemandCuts

private theorem passage_sparse_level
    {X : Type*} (A : Finset X) (w : X → ℝ) (hw : ∀ x ∈ A, 0 ≤ w x)
    (m : ℕ) (hm : 0 < m) (L V : ℝ) (hL : 0 < L)
    (u : X → ℕ → ℝ) (hu : ∀ x, Monotone (u x))
    (hV : ∀ x, u x m - u x 0 ≤ V) :
    ∃ j < m, ∃ K : Finset X, K ⊆ A ∧
      (m : ℝ) * L * ((∑ x ∈ A, w x) - ∑ x ∈ K, w x) ≤ V * ∑ x ∈ A, w x ∧
      ∀ x ∈ K, ∀ k, j ≤ k → k ≤ m →
        u x k - u x j ≤ L * ((k : ℝ) - (j : ℝ)) := by
  classical
  let bad (x : X) (j : ℕ) : Prop :=
    ∃ k : ℕ, j ≤ k ∧ k ≤ m ∧ L * ((k : ℝ) - (j : ℝ)) < u x k - u x j
  let bill (x : X) (j : ℕ) : ℝ := if bad x j then L else 0
  have maximal (x : X) : (∑ j ∈ Finset.range m, bill x j) ≤ V := by
    let p (j : ℕ) := ∑ i ∈ Finset.range j, bill x i
    have ps (j : ℕ) : p (j+1) = p j + bill x j := by
      simp only [p, Finset.sum_range_succ]
    have slow (j n : ℕ) : p (j+n) - p j ≤ L * (n : ℝ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hb : bill x (j+n) ≤ L := by
          by_cases H : bad x (j+n) <;> simp [bill, H, hL.le]
        rw [Nat.add_succ, ps, Nat.cast_succ]
        linarith only [ih, hb]
    have tail (n : ℕ) : ∀ j : ℕ, j+n = m → p m - p j ≤ u x m - u x j := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro j hj
        by_cases he : j = m
        · simp [he]
        by_cases H : bad x j
        · obtain ⟨k, hjk, hkm, hk⟩ := H
          have hne : j ≠ k := by
            rintro rfl
            simp at hk
          have R := ih (m-k) (by omega) k (by omega)
          have B := slow j (k-j)
          rw [show j + (k-j) = k by omega, Nat.cast_sub hjk] at B
          linarith only [R, B, hk]
        · have R := ih (m-(j+1)) (by omega) (j+1) (by omega)
          rw [ps, show bill x j = 0 by simp [bill, H], add_zero] at R
          linarith only [R, hu x (Nat.le_succ j)]
    have R := tail m 0 (Nat.zero_add m)
    rw [show p 0 = 0 by simp [p], sub_zero] at R
    exact R.trans (hV x)
  let W := ∑ x ∈ A, w x
  let cost (j : ℕ) := ∑ x ∈ A, w x * bill x j
  have total : (∑ j ∈ Finset.range m, cost j) ≤ V * W := by
    calc
      _ = ∑ x ∈ A, w x * ∑ j ∈ Finset.range m, bill x j := by
        dsimp only [cost]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ x ∈ A, w x * V :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (maximal x) (hw x hx)
      _ = V * W := by rw [← Finset.sum_mul]; exact mul_comm _ _
  have small : ∃ j ∈ Finset.range m, (m : ℝ) * cost j ≤ V * W := by
    by_contra H
    have big (j : ℕ) (hj : j ∈ Finset.range m) : V * W < (m : ℝ) * cost j :=
      lt_of_not_ge fun h => H ⟨j, hj, h⟩
    have C : (∑ _j ∈ Finset.range m, V * W) <
        ∑ j ∈ Finset.range m, (m : ℝ) * cost j :=
      Finset.sum_lt_sum (fun j hj => (big j hj).le)
        ⟨0, Finset.mem_range.mpr hm, big 0 (Finset.mem_range.mpr hm)⟩
    have C' : (m : ℝ) * (V * W) < (m : ℝ) * (∑ j ∈ Finset.range m, cost j) := calc
      _ = ∑ _j ∈ Finset.range m, V * W := by simp [nsmul_eq_mul]
      _ < _ := C
      _ = _ := (Finset.mul_sum ..).symm
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg m))) C'
  obtain ⟨j, hj, hc⟩ := small
  let K := A.filter (fun x => ¬bad x j)
  have identity : cost j = L * (W - ∑ x ∈ K, w x) := by
    simp only [cost, W, K, Finset.sum_filter, mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases H : bad x j <;> simp [bill, H, mul_comm]
  rw [identity, ← mul_assoc] at hc
  refine ⟨j, Finset.mem_range.mp hj, K, Finset.filter_subset _ _, hc, ?_⟩
  intro x hx k hjk hkm
  have H : ¬bad x j := (Finset.mem_filter.mp hx).2
  exact le_of_not_gt fun h => H ⟨k, hjk, hkm, h⟩

theorem first_passage_half_mass_chart
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (A : Finset X) (w : X → ℝ) (hw : ∀ x ∈ A, 0 ≤ w x)
    (T m : ℕ) (hm : 0 < m) (D L : ℝ) (hD : 0 ≤ D) (hL : 0 < L)
    (hTL : 2 * (T : ℝ) ≤ (m : ℝ) * L)
    (h : X → ℕ → ℝ) (z : X → ℕ → Y)
    (hstart : ∀ x, h x 0 ≤ 0) (hend : ∀ x, (m : ℝ) ≤ h x T)
    (hstep : ∀ x i, i < T → h x (i+1) ≤ h x i + 1)
    (hz : ∀ x i k, i ≤ k → k ≤ T →
      dist (z x i) (z x k) ≤ (k : ℝ) - (i : ℝ))
    (hsync : ∀ x y i, i ≤ T →
      |h x i - h y i| ≤ D * dist x y ∧ dist (z x i) (z y i) ≤ D * dist x y)
    (hlower : ∀ x y i k, i ≤ T → k ≤ T →
      dist x y ≤ |h x i - h y k| + dist (z x i) (z y k)) :
    ∃ K : Finset X, ∃ G : X → Y, K ⊆ A ∧
      (∑ x ∈ A, w x) ≤ 2 * ∑ x ∈ K, w x ∧
      ∀ x ∈ K, ∀ y ∈ K,
        dist x y - 1 ≤ dist (G x) (G y) ∧
        dist (G x) (G y) ≤ D * dist x y + L * (D * dist x y + 1) := by
  classical
  let hit (x : X) (j i : ℕ) : Prop := (j < m ∧ (j : ℝ) + 1 ≤ h x i) ∨ i = T
  have ex (x : X) (j : ℕ) : ∃ i, hit x j i := ⟨T, Or.inr rfl⟩
  let t (x : X) (j : ℕ) := Nat.find (ex x j)
  have spec (x : X) (j : ℕ) : hit x j (t x j) := Nat.find_spec (ex x j)
  have least (x : X) (j i : ℕ) (H : hit x j i) : t x j ≤ i := Nat.find_min' (ex x j) H
  have cap (x : X) (j : ℕ) : t x j ≤ T := least x j T (Or.inr rfl)
  have flat (x : X) (k : ℕ) (hk : m ≤ k) : t x k = T := by
    rcases spec x k with ⟨H, _⟩ | H
    · omega
    · exact H
  let u (x : X) (j : ℕ) : ℝ := (t x j : ℝ)
  have monoU (x : X) : Monotone (u x) := by
    intro i j hij
    have M : t x i ≤ t x j := by
      rcases spec x j with ⟨hj, H⟩ | H
      · have H' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        exact least x i _ (Or.inl ⟨lt_of_le_of_lt hij hj, by linarith only [H, H']⟩)
      · rw [H]
        exact cap x i
    dsimp only [u]
    exact_mod_cast M
  have size (x : X) : u x m - u x 0 ≤ (T : ℝ) := by
    have C : (t x m : ℝ) ≤ (T : ℝ) := by exact_mod_cast cap x m
    dsimp only [u]
    linarith only [C, Nat.cast_nonneg (α := ℝ) (t x 0)]
  obtain ⟨j, hj, K, hKA, hmass, growth⟩ :=
    passage_sparse_level A w hw m hm L (T : ℝ) hL u monoU size
  have W0 : 0 ≤ ∑ x ∈ A, w x := Finset.sum_nonneg hw
  have half : (∑ x ∈ A, w x) ≤ 2 * ∑ x ∈ K, w x := by
    by_contra! H
    have pos : 0 < (m : ℝ) * L := mul_pos (by exact_mod_cast hm) hL
    nlinarith only [hmass, mul_le_mul_of_nonneg_right hTL W0,
      mul_pos pos (sub_pos.mpr H)]
  have advance (x : X) (hx : x ∈ K) (q : ℕ) :
      u x (j+q) - u x j ≤ L * (q : ℝ) := by
    let k := min (j+q) m
    have hk : k ≤ j+q := min_le_left ..
    have E : u x (j+q) = u x k := by
      by_cases H : j+q ≤ m
      · simp [k, min_eq_left H]
      · have H' : m ≤ j+q := by omega
        simp only [k, min_eq_right H', u, flat x _ H', flat x m le_rfl]
    have R := growth x hx k (le_min (by omega) hj.le) (min_le_right ..)
    have H : (k : ℝ) ≤ (j : ℝ) + (q : ℝ) := by exact_mod_cast hk
    rw [E]
    exact R.trans (mul_le_mul_of_nonneg_left (by linarith only [H]) hL.le)
  have reach (x : X) : (j : ℝ) + 1 ≤ h x (t x j) := by
    rcases spec x j with ⟨_, H⟩ | H
    · exact H
    · rw [H]
      have C : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show j+1 ≤ m from hj)
      exact C.trans (hend x)
  have hitUpper (x : X) : h x (t x j) ≤ (j : ℝ) + 1 + 1 := by
    cases H : t x j with
    | zero => linarith only [hstart x, Nat.cast_nonneg (α := ℝ) j]
    | succ i =>
      have prev : h x i < (j : ℝ) + 1 := by
        apply lt_of_not_ge
        intro h'
        have ht := least x j i (Or.inl ⟨hj, h'⟩)
        omega
      have C := cap x j
      exact (hstep x i (by omega)).trans (add_le_add prev.le (le_refl 1))
  have cross (x y : X) (q : ℕ) (Hq : D * dist x y ≤ (q : ℝ)) :
      t x j ≤ t y (j+q) := by
    rcases spec y (j+q) with ⟨_, H⟩ | H
    · have C := (abs_le.mp (hsync x y _ (cap y (j+q))).1).1
      rw [Nat.cast_add] at H
      exact least x j _ (Or.inl ⟨hj, by linarith only [C, H, Hq]⟩)
    · rw [H]
      exact cap x j
  refine ⟨K, fun x => z x (t x j), hKA, half, ?_⟩
  intro x hx y hy
  constructor
  · have gap : |h x (t x j) - h y (t y j)| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith only [reach x, reach y, hitUpper x, hitUpper y]
    linarith only [gap, hlower x y _ _ (cap x j) (cap y j)]
  · let q := ⌈D * dist x y⌉₊
    have Hq : D * dist x y ≤ (q : ℝ) := Nat.le_ceil _
    have Hq' : (q : ℝ) ≤ D * dist x y + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hD dist_nonneg)).le
    have extra := mul_le_mul_of_nonneg_left Hq' hL.le
    rcases le_total (t x j) (t y j) with H | H
    · have R : D * dist y x ≤ (q : ℝ) := by rwa [dist_comm y x]
      have del : (t y j : ℝ) ≤ (t x (j+q) : ℝ) := by exact_mod_cast cross y x q R
      have inc := advance x hx q
      dsimp only [u] at inc
      have tri := dist_triangle (z x (t x j)) (z x (t y j)) (z y (t y j))
      linarith only [hz x _ _ H (cap y j), del, inc, tri,
        (hsync x y _ (cap y j)).2, extra]
    · have del : (t x j : ℝ) ≤ (t y (j+q) : ℝ) := by exact_mod_cast cross x y q Hq
      have inc := advance y hy q
      dsimp only [u] at inc
      have leg := hz y _ _ H (cap x j)
      rw [dist_comm (z y (t y j)) (z y (t x j))] at leg
      have tri := dist_triangle (z x (t x j)) (z y (t x j)) (z y (t y j))
      linarith only [leg, del, inc, tri, (hsync x y _ (cap x j)).2, extra]

/-- A single long column selects the normal direction from the chart itself.
On at least half the base mass the new chart takes values in its orthogonal
hyperplane. No common privileged coordinate of the input chart is assumed. -/
theorem long_column_hyperplane_chart
    {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o : X) (A : Finset X) (w : X → ℝ) (hw : ∀ x ∈ A, 0 ≤ w x)
    (T m : ℕ) (hm : 0 < m) (D L R : ℝ) (hD : 0 ≤ D) (hL : 0 < L)
    (hTL : 2 * (T : ℝ) ≤ (m : ℝ) * L) (hradius : ∀ x, dist x o ≤ R)
    (f : X → ℕ → E)
    (hlength : (m : ℝ) + 2 * (D * R) ≤ dist (f o T) (f o 0))
    (hvert : ∀ x i k, i ≤ k → k ≤ T →
      dist (f x i) (f x k) ≤ (k : ℝ) - (i : ℝ))
    (hrow : ∀ x y i, i ≤ T → dist (f x i) (f y i) ≤ D * dist x y)
    (hbase : ∀ x y i k, i ≤ T → k ≤ T → dist x y ≤ dist (f x i) (f y k)) :
    ∃ n : E, ‖n‖ = 1 ∧ ∃ K : Finset X, ∃ G : X → E,
      (∀ x, inner ℝ (G x) n = 0) ∧ K ⊆ A ∧
      (∑ x ∈ A, w x) ≤ 2 * ∑ x ∈ K, w x ∧
      ∀ x ∈ K, ∀ y ∈ K,
        dist x y - 1 ≤ dist (G x) (G y) ∧
        dist (G x) (G y) ≤ D * dist x y + L * (D * dist x y + 1) := by
  classical
  let v := f o T - f o 0
  have hlen : (m : ℝ) + 2 * (D * R) ≤ ‖v‖ := by
    simpa only [v, dist_eq_norm] using hlength
  have hR : 0 ≤ R := dist_nonneg.trans (hradius o)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hv : 0 < ‖v‖ := by linarith only [hlen, hm', mul_nonneg hD hR]
  let n : E := ‖v‖⁻¹ • v
  have hn : ‖n‖ = 1 := by
    simp only [n, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv)]
    exact inv_mul_cancel₀ hv.ne'
  let p (a : E) := inner ℝ a n
  have hAlign : p (f o T) - p (f o 0) = ‖v‖ := by
    change inner ℝ (f o T) n - inner ℝ (f o 0) n = _
    rw [← inner_sub_left]
    change inner ℝ v (‖v‖⁻¹ • v) = ‖v‖
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hv.ne'] <;> ring
  have osc (a b : E) : |p a - p b| ≤ dist a b := by
    have one (c d : E) : p c - p d ≤ dist c d := by
      simpa only [p, inner_sub_left, dist_eq_norm, hn, mul_one] using
        real_inner_le_norm (c-d) n
    have H := one b a
    rw [dist_comm b a] at H
    exact abs_le.mpr ⟨by linarith only [H], one a b⟩
  let V := {b : E // inner ℝ b n = 0}
  let cut (a : E) : V := ⟨a - p a • n, by
    simp only [p, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one, sub_self]⟩
  have cutDiff (a b : E) :
      (cut a : E) - (cut b : E) = (a-b) - (p a - p b) • n := by
    change (a - p a • n) - (b - p b • n) = _
    rw [sub_smul]
    abel
  have contract (a b : E) : dist (cut a) (cut b) ≤ dist a b := by
    change dist (cut a : E) (cut b : E) ≤ dist a b
    simp only [dist_eq_norm, cutDiff]
    have ip : inner ℝ (a-b) n = p a - p b := by simp only [p, inner_sub_left]
    have py : ‖(a-b) - (p a - p b) • n‖^2 = ‖a-b‖^2 - (p a - p b)^2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs,
        real_inner_smul_right, ip]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith only [py, sq_nonneg (p a - p b)])
  have joined (a b : E) : dist a b ≤ |p a - p b| + dist (cut a) (cut b) := by
    change dist a b ≤ |p a - p b| + dist (cut a : E) (cut b : E)
    simp only [dist_eq_norm, cutDiff]
    have H := norm_add_le ((p a - p b) • n) ((a-b) - (p a - p b) • n)
    rw [show (p a - p b) • n + ((a-b) - (p a - p b) • n) = a-b by abel,
      norm_smul, Real.norm_eq_abs, hn, mul_one] at H
    exact H
  let h (x : X) (i : ℕ) := p (f x i) - p (f o 0) - D * R
  have dif (x y : X) (i k : ℕ) :
      h x i - h y k = p (f x i) - p (f y k) := by dsimp only [h]; ring
  have rad (x : X) (i : ℕ) (hi : i ≤ T) : |p (f x i) - p (f o i)| ≤ D * R :=
    ((osc _ _).trans (hrow x o i hi)).trans (mul_le_mul_of_nonneg_left (hradius x) hD)
  have hs (x : X) : h x 0 ≤ 0 := by
    dsimp only [h]
    linarith only [(abs_le.mp (rad x 0 (Nat.zero_le T))).2]
  have he (x : X) : (m : ℝ) ≤ h x T := by
    dsimp only [h]
    linarith only [hlen, hAlign, (abs_le.mp (rad x T le_rfl)).1]
  have hstep (x : X) (i : ℕ) (hi : i < T) : h x (i+1) ≤ h x i + 1 := by
    have H := (abs_le.mp (osc (f x (i+1)) (f x i))).2
    rw [dist_comm (f x (i+1)) (f x i)] at H
    have B := hvert x i (i+1) (Nat.le_succ i) hi
    rw [Nat.cast_succ] at B
    linarith only [H, B, dif x x (i+1) i]
  obtain ⟨K, G, hKA, mass, pair⟩ := first_passage_half_mass_chart A w hw T m hm
    D L hD hL hTL h (fun x i => cut (f x i)) hs he hstep
    (fun x i k hik hk => (contract _ _).trans (hvert x i k hik hk))
    (fun x y i hi => ⟨by
      rw [dif]
      exact (osc _ _).trans (hrow x y i hi), (contract _ _).trans (hrow x y i hi)⟩)
    (fun x y i k hi hk => by
      rw [dif]
      exact (hbase x y i k hi hk).trans (joined _ _))
  exact ⟨n, hn, K, fun x => (G x : E), fun x => (G x).property, hKA, mass, pair⟩



end Problem
