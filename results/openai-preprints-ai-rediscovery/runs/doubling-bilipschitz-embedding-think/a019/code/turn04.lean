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

open scoped BigOperators

private theorem trackClockSelection
    {ι : Type*} (N H : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (clock z : ι → ℕ → ℝ) (hc : ∀ i, Monotone (clock i))
    (hstart : ∀ i, z i 0 ≤ 0) (hend : ∀ i, (H : ℝ) ≤ z i N)
    (hrise : ∀ i, ∀ n < N, z i (n+1) ≤ z i n + 1)
    (lag : ι → ι → ℕ) (skew : ι → ι → ℝ)
    (hmatch : ∀ i j, ∀ n ≤ N, ∃ m ≤ N,
      clock i m ≤ clock j n + skew i j ∧ z j n - (lag i j : ℝ) ≤ z i m) :
    ∃ q : ι → ℕ → ℕ, ∃ bad : ι → Finset ℕ,
      (∀ i, ((bad i).card : ℝ) * K ≤ clock i N - clock i 0) ∧
      ∀ s : ℕ, 0 < s → s ≤ H →
        (∀ i, q i s ≤ N ∧ (s : ℝ) ≤ z i (q i s) ∧
          z i (q i s) < (s : ℝ) + 1) ∧
        ∀ i, s ∉ bad i → ∀ j,
          clock i (q i s) ≤ clock j (q j s) + skew i j + K * (lag i j : ℝ) := by
  classical
  let ok (i : ι) (s n : ℕ) : Prop := s = 0 ∨ ((min s H : ℕ) : ℝ) ≤ z i n
  have top (i : ι) (s : ℕ) : ok i s N := by
    apply Or.inr
    exact (show ((min s H : ℕ) : ℝ) ≤ (H : ℝ) by
      exact_mod_cast min_le_right s H).trans (hend i)
  have ex (i : ι) (s : ℕ) : ∃ n, ok i s n := ⟨N, top i s⟩
  let q (i : ι) (s : ℕ) := Nat.find (ex i s)
  have spec (i : ι) (s : ℕ) : ok i s (q i s) := Nat.find_spec (ex i s)
  have least (i : ι) (s n : ℕ) (h : ok i s n) : q i s ≤ n :=
    Nat.find_min' (ex i s) h
  have qb (i : ι) (s : ℕ) : q i s ≤ N := least i s N (top i s)
  have q0 (i : ι) : q i 0 = 0 := by
    have h := least i 0 0 (Or.inl rfl)
    omega
  have qm (i : ι) : Monotone (q i) := by
    intro a b hab
    apply least
    rcases spec i b with hb | hb
    · exact Or.inl (by omega)
    · apply Or.inr
      exact (show ((min a H : ℕ) : ℝ) ≤ ((min b H : ℕ) : ℝ) by
        exact_mod_cast (show min a H ≤ min b H by omega)).trans hb
  have hit (i : ι) {s : ℕ} (hs : 0 < s) (hH : s ≤ H) :
      (s : ℝ) ≤ z i (q i s) := by
    rcases spec i s with h | h
    · omega
    · simpa only [min_eq_left hH] using h

  let u (i : ι) (s : ℕ) := clock i (q i s)
  let cap (i : ι) : ℕ → ℝ := Nat.rec (u i 0)
    (fun s prev => min (u i (s+1)) (prev + K))
  have cs (i : ι) (s : ℕ) :
      cap i (s+1) = min (u i (s+1)) (cap i s + K) := rfl
  have cle (i : ι) (s : ℕ) : cap i s ≤ u i s := by
    cases s with
    | zero => exact le_rfl
    | succ s => exact min_le_left _ _
  have inc (i : ι) (s : ℕ) : cap i s ≤ cap i (s+1) := by
    rw [cs]
    exact le_min ((cle i s).trans (hc i (qm i (Nat.le_succ s)))) (by linarith)
  have slope (i : ι) (a t : ℕ) (hat : a ≤ t) :
      cap i t ≤ cap i a + ((t : ℝ) - (a : ℝ)) * K := by
    induction t with
    | zero =>
      have he : a = 0 := by omega
      simp [he]
    | succ t ih =>
      by_cases h : a ≤ t
      · have h₁ := ih h
        have h₂ : cap i (t+1) ≤ cap i t + K := min_le_right _ _
        simp only [Nat.cast_succ]
        nlinarith only [h₁, h₂]
      · have he : a = t+1 := by omega
        simp [he]

  let late (i : ι) (t : ℕ) : Prop := cap i t ≠ u i t
  let dec (i : ι) (t : ℕ) : Decidable (late i t) :=
    Classical.propDecidable (late i t)
  let fee (i : ι) (t : ℕ) : ℝ := @ite ℝ (late i t) (dec i t) K 0
  have charge (i : ι) (s : ℕ) :
      fee i (s+1) ≤ cap i (s+1) - cap i s := by
    by_cases h : late i (s+1)
    · have he : cap i (s+1) = cap i s + K := by
        by_cases h' : u i (s+1) ≤ cap i s + K
        · exact (h ((cs i s).trans (min_eq_left h'))).elim
        · exact (cs i s).trans (min_eq_right (le_of_not_ge h'))
      simp only [fee, if_pos h]
      linarith only [he]
    · simpa only [fee, if_neg h] using sub_nonneg.mpr (inc i s)
  have total (i : ι) (s : ℕ) :
      (∑ t ∈ Finset.range (s+1), fee i t) ≤ cap i s - cap i 0 := by
    induction s with
    | zero =>
      have hz : ¬ late i 0 := fun h => h rfl
      simp [fee, hz]
    | succ s ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, charge i s]

  let bad (i : ι) : Finset ℕ :=
    @Finset.filter ℕ (late i) (dec i) (Finset.range (H+1))
  refine ⟨q, bad, ?_, ?_⟩
  · intro i
    calc
      ((bad i).card : ℝ) * K = ∑ _t ∈ bad i, K := by simp [nsmul_eq_mul]
      _ = ∑ t ∈ Finset.range (H+1), fee i t := by
        simp only [bad, Finset.sum_filter, fee]
      _ ≤ cap i H - cap i 0 := total i H
      _ ≤ clock i N - clock i 0 := by
        have ht : cap i H ≤ clock i N := (cle i H).trans (hc i (qb i H))
        have hz : cap i 0 = clock i 0 := by
          change clock i (q i 0) = clock i 0
          rw [q0]
        linarith only [ht, hz]
  · intro s hs hH
    constructor
    · intro i
      refine ⟨qb i s, hit i hs hH, ?_⟩
      cases e : q i s with
      | zero =>
        have hn : (0 : ℝ) ≤ (s : ℝ) := by positivity
        linarith only [hstart i, hn]
      | succ n =>
        have hn : n < N := by
          have h := qb i s
          omega
        have hlo : z i n < (s : ℝ) := by
          by_contra h
          have hok : ok i s n := Or.inr (by
            rw [min_eq_left hH]
            exact le_of_not_gt h)
          have hq := least i s n hok
          omega
        linarith only [hrise i n hn, hlo]
    · intro i hi j
      have he : cap i s = u i s := by
        by_contra h
        apply hi
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), show late i s from h⟩
      obtain ⟨m, _, ht, hz⟩ := hmatch i j (q j s) (qb j s)
      have hok : ok i (s - lag i j) m := by
        by_cases h : s ≤ lag i j
        · exact Or.inl (Nat.sub_eq_zero_of_le h)
        · apply Or.inr
          rw [min_eq_left (show s - lag i j ≤ H by omega),
            Nat.cast_sub (show lag i j ≤ s by omega)]
          linarith only [hit j hs hH, hz]
      have hback : u i (s - lag i j) ≤ u j s + skew i j :=
        (hc i (least i _ m hok)).trans ht
      have hgap : (s : ℝ) - ((s - lag i j : ℕ) : ℝ) ≤ (lag i j : ℝ) := by
        have h : (s : ℝ) ≤ ((s - lag i j : ℕ) : ℝ) + (lag i j : ℝ) := by
          exact_mod_cast (show s ≤ s - lag i j + lag i j by omega)
        linarith only [h]
      change u i s ≤ u j s + skew i j + K * (lag i j : ℝ)
      nlinarith only [he, slope i (s - lag i j) s (Nat.sub_le ..),
        cle i (s - lag i j), hback, mul_le_mul_of_nonneg_right hgap hK]

private theorem trackMajorityLevel {I : Type*} [Fintype I] [Nonempty I]
    (H : ℕ) (bad : I → Finset ℕ) (rare : ∀ i, 2*(bad i).card < H) :
    ∃ s : ℕ, 0 < s ∧ s ≤ H ∧ ∃ A : Finset I,
      Fintype.card I < 2*A.card ∧ ∀ i ∈ A, s ∉ bad i := by
  classical
  let levels := Finset.Icc 1 H
  have hcard : levels.card = H := by simp [levels, Nat.card_Icc]
  let B (s : ℕ) := Finset.univ.filter (fun i : I => s ∈ bad i)
  have ones {β : Type*} (F : Finset β) (p : β → Prop) [DecidablePred p] :
      (∑ x ∈ F, if p x then (1:ℕ) else 0) = (F.filter p).card := by
    calc
      _ = ∑ _x ∈ F.filter p, (1:ℕ) := by rw [Finset.sum_filter]
      _ = _ := by simp
  have count : (∑ s ∈ levels, (B s).card) ≤ ∑ i : I, (bad i).card := by
    calc
      _ = ∑ s ∈ levels, ∑ i : I, if s ∈ bad i then (1:ℕ) else 0 := by
        simp only [ones, B]
      _ = ∑ i : I, ∑ s ∈ levels, if s ∈ bad i then (1:ℕ) else 0 :=
        Finset.sum_comm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [ones]
        exact Finset.card_le_card (fun s hs => (Finset.mem_filter.mp hs).2)
  have small : 2*(∑ i : I, (bad i).card) < Fintype.card I * H := by
    rw [Finset.mul_sum]
    calc
      _ < ∑ _i : I, H := Finset.sum_lt_sum (fun i _ => (rare i).le)
        ⟨Classical.arbitrary I, Finset.mem_univ _, rare _⟩
      _ = _ := by simp [nsmul_eq_mul]
  obtain ⟨s, hs, hsB⟩ : ∃ s ∈ levels, 2*(B s).card < Fintype.card I := by
    by_contra! h
    have lo : (∑ _s ∈ levels, Fintype.card I) ≤ ∑ s ∈ levels, 2*(B s).card :=
      Finset.sum_le_sum h
    have lo' : H * Fintype.card I ≤ 2*(∑ s ∈ levels, (B s).card) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, hcard, Finset.mul_sum] using lo
    exact (not_le_of_gt small) (by
      rw [Nat.mul_comm (Fintype.card I) H]
      exact lo'.trans (Nat.mul_le_mul_left 2 count))
  have hs' : 1 ≤ s ∧ s ≤ H := Finset.mem_Icc.mp hs
  refine ⟨s, hs'.1, hs'.2, Finset.univ \ B s, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  · intro i hi h
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- A family of tracks shadowing one another at the transverse distance has
a majority transversal in a single target hyperplane. Matching indices need
not agree, and the loss does not depend on the number of tracks or samples. -/
theorem staggered_track_hyperplane_minor
    {I E : Type*} [Fintype I] [Nonempty I] [MetricSpace I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N H : ℕ) (hH : 0 < H) (D K R : ℝ) (hD : 1 ≤ D) (hK : 0 < K) (hR : 0 ≤ R)
    (p : I → ℕ → E) (clock : I → ℕ → ℝ) (a b : E)
    (hc : ∀ i, Monotone (clock i))
    (budget : ∀ i, 2*(clock i N - clock i 0) < (H : ℝ)*K)
    (start : ∀ i, dist (p i 0) a ≤ R) (finish : ∀ i, dist (p i N) b ≤ R)
    (span : (H : ℝ) + 2*R ≤ dist b a)
    (step : ∀ i, ∀ n < N, dist (p i (n+1)) (p i n) ≤ 1)
    (along : ∀ i n m, n ≤ N → m ≤ N →
      dist (p i n) (p i m) ≤ |clock i n - clock i m|)
    (shadow : ∀ i j, ∀ n ≤ N, ∃ m ≤ N,
      dist (p i m) (p j n) ≤ dist i j ∧ |clock i m - clock j n| ≤ dist i j)
    (cross : ∀ i j n m, n ≤ N → m ≤ N → dist i j ≤ D * dist (p i n) (p j m))
    (mesh : ∀ i j : I, i ≠ j → 2*D ≤ dist i j) :
    ∃ (A : Finset I) (e : E) (g : I → E),
      Fintype.card I < 2*A.card ∧ ‖e‖ = 1 ∧ (∀ i, inner ℝ (g i) e = 0) ∧
      ∀ i ∈ A, ∀ j ∈ A,
        dist i j ≤ 2*D*dist (g i) (g j) ∧
        dist (g i) (g j) ≤ (4+2*K)*dist i j := by
  classical
  let v := b-a
  have hv : 0 < ‖v‖ := by
    have ht : (H : ℝ) + 2*R ≤ ‖v‖ := by simpa only [v, dist_eq_norm] using span
    have hH' : (0 : ℝ) < H := by exact_mod_cast hH
    linarith
  let e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), hv.ne']
  have axis : inner ℝ b e - inner ℝ a e = dist b a := by
    rw [← inner_sub_left, dist_eq_norm]
    change inner ℝ v (‖v‖⁻¹ • v) = ‖v‖
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hv.ne'] <;> ring
  have ip (x y : E) : inner ℝ x e - inner ℝ y e ≤ dist x y := by
    rw [← inner_sub_left, dist_eq_norm]
    simpa only [he, mul_one] using real_inner_le_norm (x-y) e
  let t := inner ℝ a e + R
  let z (i : I) (n : ℕ) := inner ℝ (p i n) e - t
  have z0 (i : I) : z i 0 ≤ 0 := by
    dsimp only [z, t]
    linarith only [ip (p i 0) a, start i]
  have zN (i : I) : (H : ℝ) ≤ z i N := by
    have ht := ip b (p i N)
    rw [dist_comm b (p i N)] at ht
    dsimp only [z, t]
    linarith only [ht, finish i, axis, span]
  have zs (i : I) (n : ℕ) (hn : n < N) : z i (n+1) ≤ z i n + 1 := by
    dsimp only [z]
    linarith only [ip (p i (n+1)) (p i n), step i n hn]

  have lex (i j : I) : ∃ n : ℕ, dist i j ≤ (n : ℝ) := exists_nat_ge _
  let lag (i j : I) := Nat.find (lex i j)
  have lb (i j : I) : dist i j ≤ (lag i j : ℝ) := Nat.find_spec (lex i j)
  have ub (i j : I) : (lag i j : ℝ) ≤ dist i j + 1 := by
    cases eqn : lag i j with
    | zero =>
      simp only [Nat.cast_zero]
      linarith only [show 0 ≤ dist i j from dist_nonneg]
    | succ n =>
      have hn : ¬ dist i j ≤ (n : ℝ) := by
        intro h
        have hl : lag i j ≤ n := Nat.find_min' (lex i j) h
        omega
      rw [Nat.cast_succ]
      linarith
  have match' (i j : I) (n : ℕ) (hn : n ≤ N) : ∃ m ≤ N,
      clock i m ≤ clock j n + dist i j ∧ z j n - (lag i j : ℝ) ≤ z i m := by
    obtain ⟨m, hm, hd, ht⟩ := shadow i j n hn
    have hp := ip (p j n) (p i m)
    rw [dist_comm (p j n) (p i m)] at hp
    refine ⟨m, hm, ?_, ?_⟩
    · linarith only [(abs_le.mp ht).2]
    · dsimp only [z]
      linarith only [lb i j, hd, hp]
  obtain ⟨q, bad, spend, cover⟩ :=
    trackClockSelection N H K hK.le clock z hc z0 zN zs lag (fun i j => dist i j) match'
  have rare (i : I) : 2*(bad i).card < H := by
    by_contra! h
    have hh : (H : ℝ) ≤ 2*((bad i).card : ℝ) := by exact_mod_cast h
    nlinarith only [spend i, budget i, mul_le_mul_of_nonneg_right hh hK.le]
  obtain ⟨s, hs, htop, A, majority, clean⟩ := trackMajorityLevel H bad rare
  obtain ⟨hit, sync⟩ := cover s hs htop
  let x (i : I) := p i (q i s)
  let g (i : I) := x i - (inner ℝ (x i) e) • e
  have ee : inner ℝ e e = 1 := by simp [real_inner_self_eq_norm_sq, he]
  have slab (i : I) : (s : ℝ) ≤ inner ℝ (x i) e - t ∧
      inner ℝ (x i) e - t < (s : ℝ) + 1 := (hit i).2
  have time_le (i j : I) (hi : i ∈ A) (hne : i ≠ j) :
      clock i (q i s) ≤ clock j (q j s) + (1+2*K)*dist i j := by
    have hlag : (lag i j : ℝ) ≤ 2*dist i j := by
      linarith only [ub i j, mesh i j hne, hD]
    nlinarith only [sync i (clean i hi) j, mul_le_mul_of_nonneg_left hlag hK.le]

  refine ⟨A, e, g, majority, he, ?_, ?_⟩
  · intro i
    simp [g, inner_sub_left, real_inner_smul_left, ee]
  · intro i hi j hj
    by_cases hij : i = j
    · subst j
      simp
    have t₁ := time_le i j hi hij
    have t₂ := time_le j i hj hij.symm
    rw [dist_comm j i] at t₂
    obtain ⟨m, hm, hd, ht⟩ := shadow i j (q j s) (hit j).1
    have dt : |clock i (q i s) - clock i m| ≤ (2+2*K)*dist i j := by
      apply abs_le.mpr
      constructor <;> nlinarith only [t₁, t₂, (abs_le.mp ht).1, (abs_le.mp ht).2]
    have xu : dist (x i) (x j) ≤ (3+2*K)*dist i j := by
      have h₁ := (along i (q i s) m (hit i).1 hm).trans dt
      change dist (p i (q i s)) (p j (q j s)) ≤ _
      nlinarith only [h₁, hd, dist_triangle (p i (q i s)) (p i m) (p j (q j s))]
    have xl : dist i j ≤ D * dist (x i) (x j) :=
      cross i j _ _ (hit i).1 (hit j).1
    let w := (inner ℝ (x i) e - inner ℝ (x j) e) • e
    have ew : ‖w‖ ≤ 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, he, mul_one]
      apply abs_le.mpr
      constructor <;> linarith only [(slab i).1, (slab j).1, (slab i).2, (slab j).2]
    have subid : g i - g j = (x i - x j) - w := by
      dsimp only [g, w]
      rw [sub_smul]
      abel
    have plusid : g i - g j + w = x i - x j := by rw [subid]; abel
    have gu := norm_sub_le (x i - x j) w
    have gl := norm_add_le (g i - g j) w
    rw [← subid] at gu
    rw [plusid] at gl
    rw [dist_eq_norm (x i) (x j)] at xl xu
    simp only [dist_eq_norm (g i) (g j)]
    have hD₀ : 0 ≤ D := by linarith
    constructor
    · nlinarith only [xl, mesh i j hij, mul_le_mul_of_nonneg_left gl hD₀,
        mul_le_mul_of_nonneg_left ew hD₀]
    · nlinarith only [gu, ew, xu, mesh i j hij, hD]



end Problem
