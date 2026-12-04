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

namespace DensityAmplification

open scoped BigOperators

private def LabelCover {I : Type} (f : I → RealL2) (B : ℕ) : Prop :=
  ∀ x : I, ∀ r : ℝ, 0 < r →
    ∃ C : Finset I, C.card ≤ B ∧
      ∀ y : I, dist (f y) (f x) < r →
        ∃ c ∈ C, dist (f y) (f c) < r / 2

private def ContainsCopy {I : Type} (S : Set RealL2) (ε : ℝ)
    (f : I → RealL2) (A : Finset I) : Prop :=
  ∃ (g : S → I) (t : ℝ), 0 < t ∧ (∀ x, g x ∈ A) ∧
    ∀ x y : S,
      (1 - ε) * t * dist x y ≤ dist (f (g x)) (f (g y)) ∧
      dist (f (g x)) (f (g y)) ≤ (1 + ε) * t * dist x y

private theorem large_fiber_or_transversal {X Y : Type} [Fintype X] [Fintype Y]
    (A : Finset (X × Y)) (m : ℕ)
    (hA : (Fintype.card X - 1) * m < A.card) :
    (∃ (i : X) (J : Finset Y), m < J.card ∧ ∀ u ∈ J, (i, u) ∈ A) ∨
    (∃ g : X → Y, ∀ i, (i, g i) ∈ A) := by
  classical
  let J (i : X) := Finset.univ.filter (fun u : Y => (i, u) ∈ A)
  by_cases H : ∃ i, m < (J i).card
  · obtain ⟨i, hi⟩ := H
    exact Or.inl ⟨i, J i, hi, fun u hu => (Finset.mem_filter.mp hu).2⟩
  · right
    have every (i : X) : ∃ u : Y, (i, u) ∈ A := by
      by_contra hmiss
      let K := (Finset.univ : Finset X).erase i
      let pts (j : X) := (J j).image (fun u => (j, u))
      have sub : A ⊆ K.biUnion pts := by
        rintro ⟨j, u⟩ hu
        have hji : j ≠ i := by
          intro he
          subst j
          exact hmiss ⟨u, hu⟩
        have hm : u ∈ J j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        exact Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩,
            Finset.mem_image.mpr ⟨u, hm, rfl⟩⟩
      have hc : A.card ≤ (Fintype.card X - 1) * m := calc
        A.card ≤ (K.biUnion pts).card := Finset.card_le_card sub
        _ ≤ ∑ j ∈ K, (pts j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ K, m := by
          apply Finset.sum_le_sum
          intro j _
          exact Finset.card_image_le.trans (le_of_not_gt (fun h => H ⟨j, h⟩))
        _ = (Fintype.card X - 1) * m := by
          simp [K, Finset.card_erase_of_mem, nsmul_eq_mul]
      exact (not_lt_of_ge hc) hA
    choose g hg using every
    exact ⟨g, hg⟩

set_option maxHeartbeats 1500000 in
private theorem build {S : Set RealL2} [Fintype S] [Nonempty S] {b : ℕ}
    (hb : DoublingAtMost S b) {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hsep : ∀ i j : S, i ≠ j → s ≤ dist i j) (n : ℕ) :
    ∃ (I : Type) (fi : Fintype I) (_o : I) (f : I → RealL2),
      @Fintype.card I fi = (Fintype.card S)^n ∧ Function.Injective f ∧
      LabelCover f (max 1 (b^2)) ∧
      ∀ A : Finset I, (Fintype.card S - 1)^n < A.card → ContainsCopy S ε f A := by
  classical
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, (), (fun _ : Unit => (0 : RealL2)), ?_, ?_, ?_, ?_⟩
    · simp
    · intro x y _
      exact Subsingleton.elim _ _
    · intro x r hr
      refine ⟨{()}, ?_, ?_⟩
      · simpa only [Finset.card_singleton] using Nat.le_max_left 1 (b^2)
      · intro y _
        exact ⟨(), Finset.mem_singleton_self _, by simpa using half_pos hr⟩
    · intro A hA
      have h1 : A.card ≤ 1 := by simpa using Finset.card_le_univ A
      exact False.elim ((not_lt_of_ge h1) (by simpa only [pow_zero] using hA))
  | succ n ih =>
    obtain ⟨I, fi, o, f, hcI, hinj, cover, rich⟩ := ih
    letI : Fintype I := fi
    let M : ℝ := 1 + ∑ u : I, ‖f u‖
    have hsum : 0 ≤ ∑ u : I, ‖f u‖ := Finset.sum_nonneg fun u _ => norm_nonneg _
    have hM : 0 < M := by
      dsimp only [M]
      linarith only [hsum]
    have bound (u : I) : ‖f u‖ ≤ M := by
      have h : ‖f u‖ ≤ ∑ v : I, ‖f v‖ :=
        Finset.single_le_sum (fun v _ => norm_nonneg (f v)) (Finset.mem_univ u)
      dsimp only [M]
      linarith only [h]
    let η : ℝ := min (s/32) (ε*s/4)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hηs : η ≤ s/32 := min_le_left _ _
    have hηε : η ≤ ε*s/4 := min_le_right _ _
    let δ := η/M
    have hδ : 0 < δ := div_pos hη hM
    let p (u : S × I) : RealL2 := (u.1 : RealL2) + δ • f u.2
    have err (u : S × I) : dist (p u) (u.1 : RealL2) ≤ η := calc
      _ = δ * ‖f u.2‖ := by
        simp only [p, dist_eq_norm]
        rw [show (u.1 : RealL2) + δ • f u.2 - (u.1 : RealL2) = δ • f u.2 by abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      _ ≤ δ * M := mul_le_mul_of_nonneg_left (bound _) hδ.le
      _ = η := by
        dsimp only [δ]
        field_simp [hM.ne']
    have same (i : S) (u v : I) :
        dist (p (i,u)) (p (i,v)) = δ * dist (f u) (f v) := by
      simp only [dist_eq_norm]
      change ‖((i : RealL2) + δ • f u) - ((i : RealL2) + δ • f v)‖ =
        δ * ‖f u - f v‖
      rw [show ((i : RealL2) + δ • f u) - ((i : RealL2) + δ • f v) =
            δ • (f u - f v) by rw [smul_sub] <;> abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    have cmp (x y : S × I) :
        dist x.1 y.1 - 2*η ≤ dist (p x) (p y) ∧
        dist (p x) (p y) ≤ dist x.1 y.1 + 2*η := by
      change dist (x.1 : RealL2) (y.1 : RealL2) - 2*η ≤ _ ∧
        _ ≤ dist (x.1 : RealL2) (y.1 : RealL2) + 2*η
      have A := err x
      have B := err y
      have A' := A
      have B' := B
      rw [dist_comm] at A' B'
      constructor
      · linarith only [A', B, dist_triangle (x.1 : RealL2) (p x) (y.1 : RealL2),
          dist_triangle (p x) (p y) (y.1 : RealL2)]
      · linarith only [A, B', dist_triangle (p x) (x.1 : RealL2) (p y),
          dist_triangle (x.1 : RealL2) (y.1 : RealL2) (p y)]
    refine ⟨S × I, inferInstance, (Classical.choice ‹Nonempty S›, o), p, ?_, ?_, ?_, ?_⟩
    · simp only [Fintype.card_prod, hcI, pow_succ, Nat.mul_comm]
    · rintro ⟨i,u⟩ ⟨j,v⟩ H
      by_cases e : i = j
      · subst j
        have hd := same i u v
        rw [H, dist_self] at hd
        have E : f u = f v :=
          dist_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hδ.ne')
        rw [hinj E]
      · exfalso
        have L := (cmp (i,u) (j,v)).1
        rw [H, dist_self] at L
        change dist i j - 2*η ≤ 0 at L
        linarith only [L, hsep i j e, hs, hηs]
    · rintro ⟨i,u⟩ r hr
      by_cases small : r ≤ s - 2*η
      · obtain ⟨C,cC,hC⟩ := cover u (r/δ) (div_pos hr hδ)
        refine ⟨C.image (fun v => (i,v)), Finset.card_image_le.trans cC, ?_⟩
        rintro ⟨j,v⟩ hy
        have e : j = i := by
          by_contra h
          have L := (cmp (j,v) (i,u)).1
          change dist j i - 2*η ≤ _ at L
          linarith only [L, hsep j i h, small, hy]
        subst j
        rw [same] at hy
        have near : dist (f v) (f u) < r/δ :=
          (lt_div_iff₀ hδ).2 (by simpa only [mul_comm] using hy)
        obtain ⟨c,hc,hd⟩ := hC v near
        refine ⟨(i,c), Finset.mem_image.mpr ⟨c,hc,rfl⟩, ?_⟩
        rw [same]
        rw [show (r/δ)/2 = (r/2)/δ by ring] at hd
        simpa only [mul_comm] using (lt_div_iff₀ hδ).mp hd
      · have big : 16*η < r := by linarith only [lt_of_not_ge small, hηs, hη]
        obtain ⟨C,cC,hC⟩ :=
          partition_doubling_cover S b hb i (3*r/8) (by positivity) 2
        refine ⟨C.image (fun j => (j,o)),
          Finset.card_image_le.trans (cC.trans (Nat.le_max_right 1 (b^2))), ?_⟩
        rintro ⟨j,v⟩ hy
        have L := (cmp (j,v) (i,u)).1
        change dist j i - 2*η ≤ _ at L
        obtain ⟨c,hc,hd⟩ := hC j (by linarith only [L, hy, big, hr])
        refine ⟨(c,o), Finset.mem_image.mpr ⟨c,hc,rfl⟩, ?_⟩
        have U := (cmp (j,v) (c,o)).2
        change _ ≤ dist j c + 2*η at U
        linarith only [U, hd, big]
    · intro A hA
      have hA' : (Fintype.card S - 1) * (Fintype.card S - 1)^n < A.card := by
        simpa only [pow_succ, Nat.mul_comm] using hA
      rcases large_fiber_or_transversal A _ hA' with ⟨i,J,hJ,hinc⟩ | ⟨g,hg⟩
      · obtain ⟨v,t,ht,hv,hd⟩ := rich J hJ
        refine ⟨fun j => (i,v j), δ*t, mul_pos hδ ht, fun j => hinc _ (hv j), ?_⟩
        intro j k
        rw [same]
        obtain ⟨L,U⟩ := hd j k
        constructor
        · calc
            _ = δ * ((1-ε)*t*dist j k) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left L hδ.le
        · calc
            _ ≤ δ * ((1+ε)*t*dist j k) := mul_le_mul_of_nonneg_left U hδ.le
            _ = _ := by ring
      · refine ⟨fun j => (j,g j), 1, zero_lt_one, hg, ?_⟩
        intro j k
        by_cases e : j = k
        · subst k
          simp
        · obtain ⟨L,U⟩ := cmp (j,g j) (k,g k)
          change dist j k - 2*η ≤ _ at L
          change _ ≤ dist j k + 2*η at U
          have H := mul_le_mul_of_nonneg_left (hsep j k e) hε.le
          constructor <;> nlinarith only [H, hηε, L, U, hη.le]

/-- Amplifies a finite obstruction against deletion of points. For a `q`-point seed,
the fraction that can survive without an approximate similarity copy is at most
`((q-1)/q)^n`, while the doubling bound is independent of `n` and `ε`. -/
theorem finite_density_amplifier (S : Set RealL2) [Fintype S] [Nonempty S]
    {b : ℕ} (hb : DoublingAtMost S b) (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃ T : Finset RealL2, T.card = (Fintype.card S)^n ∧
      DoublingAtMost (↑T : Set RealL2) (max 1 (b^2)) ∧
      ∀ A : Finset RealL2, A ⊆ T → (Fintype.card S - 1)^n < A.card →
        ∃ (g : S → RealL2) (t : ℝ), 0 < t ∧ (∀ x, g x ∈ A) ∧
          ∀ x y : S, (1 - ε) * t * dist x y ≤ dist (g x) (g y) ∧
            dist (g x) (g y) ≤ (1 + ε) * t * dist x y := by
  classical
  let w (a : S × S) : ℝ := if a.1 = a.2 then 1 else dist a.1 a.2
  have pos (a : S × S) : 0 < w a := by
    dsimp only [w]
    split_ifs with h
    · exact zero_lt_one
    · exact dist_pos.mpr h
  let vals := Finset.univ.image w
  have hn : vals.Nonempty := by
    let i := Classical.choice ‹Nonempty S›
    exact ⟨w (i,i), Finset.mem_image.mpr ⟨(i,i), Finset.mem_univ _, rfl⟩⟩
  let s := vals.min' hn
  have hs : 0 < s := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp
      (show s ∈ Finset.univ.image w from Finset.min'_mem vals hn)
    rw [← ha]
    exact pos a
  have sep (i j : S) (h : i ≠ j) : s ≤ dist i j := by
    have he : s ≤ w (i,j) :=
      Finset.min'_le vals _ (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩)
    simpa [w, h] using he
  obtain ⟨I,fi,_,f,hcard,hf,hC,hR⟩ := build hb hε hs sep n
  letI : Fintype I := fi
  let T := Finset.univ.image f
  have inc (i : I) : f i ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let e (i : I) : (↑T : Set RealL2) := ⟨f i, inc i⟩
  have sur : Function.Surjective e := by
    rintro ⟨z,hz⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (show z ∈ Finset.univ.image f from hz)
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · calc
      T.card = (Finset.univ : Finset I).card := Finset.card_image_of_injective _ hf
      _ = _ := by simpa only [Finset.card_univ] using hcard
  · intro x r hr
    obtain ⟨i,rfl⟩ := sur x
    obtain ⟨C,hc,H⟩ := hC i r hr
    refine ⟨C.image e, Finset.card_image_le.trans hc, ?_⟩
    intro y
    obtain ⟨j,rfl⟩ := sur y
    intro hy
    obtain ⟨c,hc',hd⟩ := H j hy
    exact ⟨e c, Finset.mem_image.mpr ⟨c,hc',rfl⟩, hd⟩
  · intro A hsub hlarge
    let J := Finset.univ.filter (fun i : I => f i ∈ A)
    have sub : A ⊆ J.image f := by
      intro z hz
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (show z ∈ Finset.univ.image f from hsub hz)
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hz⟩, hi⟩
    have hcJ : A.card ≤ J.card := (Finset.card_le_card sub).trans Finset.card_image_le
    obtain ⟨g,t,ht,hg,hd⟩ := hR J (lt_of_lt_of_le hlarge hcJ)
    exact ⟨fun x => f (g x), t, ht, fun x => (Finset.mem_filter.mp (hg x)).2, hd⟩

end DensityAmplification



end Problem
