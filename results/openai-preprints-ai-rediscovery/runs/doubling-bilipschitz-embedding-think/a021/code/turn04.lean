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

namespace CylinderSlice

open scoped BigOperators

private def debt (q : ℕ → ℕ) (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => debt q K n + (q (n+1) - q n) - K

private theorem lag {q : ℕ → ℕ} (hq : Monotone q) (K t s : ℕ) (ht : t ≤ s) :
    q s ≤ q t + K * (s-t) + debt q K s := by
  induction s with
  | zero =>
    have : t = 0 := by omega
    simp [this, debt]
  | succ s ih =>
    by_cases he : t = s+1
    · subst t
      simp
    · have h := ih (by omega)
      have hd : s+1-t = (s-t)+1 := by omega
      have hm : q s ≤ q (s+1) := hq (Nat.le_succ s)
      rw [hd, Nat.mul_succ, show debt q K (s+1) =
        debt q K s + (q (s+1) - q s) - K from rfl]
      omega

private theorem spent {q : ℕ → ℕ} (hq : Monotone q) (K s : ℕ) :
    (∑ z ∈ Finset.range s, if debt q K (z+1) = 0 then 0 else K) +
      debt q K s ≤ q s := by
  have stepCost (A B U V : ℕ) (hab : A+B ≤ U) (huv : U ≤ V) :
      (A + (if B + (V-U) - K = 0 then 0 else K)) + (B + (V-U) - K) ≤ V := by
    split_ifs <;> omega
  induction s with
  | zero => simp [debt]
  | succ s ih =>
    rw [Finset.sum_range_succ]
    exact stepCost _ (debt q K s) (q s) (q (s+1)) ih (hq (Nat.le_succ s))

private theorem majority {I : Type*} [Fintype I] [Nonempty I]
    (q : I → ℕ → ℕ) (hq : ∀ i, Monotone (q i)) (H N K : ℕ)
    (hend : ∀ i, q i H ≤ N) (hbudget : 2*N < H*K) :
    ∃ z < H, ∃ A : Finset I, Fintype.card I < 2*A.card ∧
      ∀ i ∈ A, ∀ t ≤ z+1, q i (z+1) ≤ q i t + K*((z+1)-t) := by
  classical
  let G (z : ℕ) := Finset.univ.filter (fun i => debt (q i) K (z+1) = 0)
  let W (i : I) (z : ℕ) := if debt (q i) K (z+1) = 0 then 0 else K
  have total : (∑ z ∈ Finset.range H, ∑ i : I, W i z) ≤ Fintype.card I*N := calc
    _ = ∑ i : I, ∑ z ∈ Finset.range H, W i z := Finset.sum_comm
    _ ≤ ∑ _i : I, N := by
      apply Finset.sum_le_sum
      intro i _
      have h := spent (hq i) K H
      change (∑ z ∈ Finset.range H, W i z) + debt (q i) K H ≤ q i H at h
      exact (Nat.le_add_right _ _).trans (h.trans (hend i))
    _ = _ := by simp
  by_cases ex : ∃ z < H, Fintype.card I < 2*(G z).card
  · obtain ⟨z,hz,hg⟩ := ex
    refine ⟨z,hz,G z,hg,?_⟩
    intro i hi t ht
    have he := (Finset.mem_filter.mp hi).2
    simpa only [he, add_zero] using lag (hq i) K t (z+1) ht
  · have per (z : ℕ) (hz : z < H) : Fintype.card I*K ≤ 2*∑ i : I, W i z := by
      have few : 2*(G z).card ≤ Fintype.card I :=
        le_of_not_gt (fun h => ex ⟨z,hz,h⟩)
      have split : (G z).card*K + (∑ i : I, W i z) = Fintype.card I*K := calc
        _ = (∑ _i ∈ G z, K) + ∑ i : I, W i z := by simp
        _ = ∑ i : I, ((if debt (q i) K (z+1) = 0 then K else 0) + W i z) := by
          rw [Finset.sum_add_distrib]
          dsimp only [G]
          rw [Finset.sum_filter]
        _ = ∑ _i : I, K := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : debt (q i) K (z+1) = 0 <;> simp [W,h]
        _ = _ := by simp
      have h := Nat.mul_le_mul_right K few
      rw [Nat.mul_assoc] at h
      omega
    have low : H*(Fintype.card I*K) ≤ 2*(∑ z ∈ Finset.range H, ∑ i : I, W i z) := calc
      _ = ∑ _z ∈ Finset.range H, Fintype.card I*K := by simp
      _ ≤ ∑ z ∈ Finset.range H, 2*∑ i : I, W i z :=
        Finset.sum_le_sum (fun z hz => per z (Finset.mem_range.mp hz))
      _ = _ := (Finset.mul_sum ..).symm
    have contra : Fintype.card I*(H*K) ≤ Fintype.card I*(2*N) := calc
      _ = H*(Fintype.card I*K) := by ring
      _ ≤ _ := low
      _ ≤ 2*(Fintype.card I*N) := Nat.mul_le_mul_left 2 total
      _ = _ := by ring
    exact False.elim ((not_lt_of_ge contra)
      (Nat.mul_lt_mul_of_pos_left hbudget (Fintype.card_pos (α := I))))

private theorem slice_times {I : Type*} [MetricSpace I] [Fintype I] [Nonempty I]
    (h : I → ℕ → ℝ) (N H K : ℕ) (a : ℝ) (ha : a ≤ 1)
    (hmesh : ∀ i j : I, i ≠ j → 1 ≤ a*dist i j)
    (hstart : ∀ i, h i 0 < 1) (hend : ∀ i, (H : ℝ) ≤ h i N)
    (hstep : ∀ i t, t < N → h i (t+1) ≤ h i t + 1)
    (hskew : ∀ i j t, t ≤ N → h j t - h i t ≤ dist i j)
    (hbudget : 2*N < H*K) :
    ∃ (A : Finset I) (t : I → ℕ), Fintype.card I < 2*A.card ∧
      (∀ i, t i ≤ N) ∧ (∀ i j, |h i (t i) - h j (t j)| < 1) ∧
      ∀ i ∈ A, ∀ j ∈ A, |(t i : ℝ) - (t j : ℝ)| ≤ 2*(K : ℝ)*dist i j := by
  classical
  have reach (i : I) (s : ℕ) : ∃ t : ℕ, ((min s H : ℕ) : ℝ) ≤ h i t :=
    ⟨N, (show ((min s H : ℕ) : ℝ) ≤ (H : ℝ) by exact_mod_cast min_le_right s H).trans
      (hend i)⟩
  let q (i : I) (s : ℕ) := if s = 0 then 0 else Nat.find (reach i s)
  have first (i : I) (t s : ℕ) (hh : ((min s H : ℕ) : ℝ) ≤ h i t) :
      q i s ≤ t := by
    by_cases hs : s = 0
    · simp [q,hs]
    · simpa only [q,if_neg hs] using Nat.find_min' (reach i s) hh
  have hit (i : I) (s : ℕ) (hs : s ≠ 0) :
      ((min s H : ℕ) : ℝ) ≤ h i (q i s) := by
    simpa only [q,if_neg hs] using Nat.find_spec (reach i s)
  have monoQ (i : I) : Monotone (q i) := by
    intro s t hst
    by_cases ht : t = 0
    · have hs : s = 0 := by omega
      simp [hs,ht]
    · apply first
      apply le_trans _ (hit i t ht)
      exact_mod_cast min_le_min_right H hst
  obtain ⟨z,hz,A,hA,good⟩ := majority q monoQ H N K
    (fun i => first i N H (by simpa using hend i)) hbudget
  let s := z+1
  have hs : s ≤ H := hz
  have hs1 : 1 ≤ s := Nat.succ_pos z
  have byN (i : I) : q i s ≤ N :=
    first i N s ((show ((min s H : ℕ) : ℝ) ≤ (H : ℝ) by
      exact_mod_cast min_le_right s H).trans (hend i))
  have slab (i : I) : (s : ℝ) ≤ h i (q i s) ∧ h i (q i s) < (s : ℝ)+1 := by
    have L : (s : ℝ) ≤ h i (q i s) := by
      simpa only [min_eq_left hs] using hit i s (by omega)
    refine ⟨L,?_⟩
    cases e : q i s with
    | zero =>
      rw [e] at L
      have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      linarith [hstart i]
    | succ v =>
      have prev : h i v < (s : ℝ) := by
        by_contra hn
        have ht := first i v s (by simpa only [min_eq_left hs] using le_of_not_gt hn)
        omega
      have hn := byN i
      have hv : v < N := by omega
      linarith only [prev, hstep i v hv]
  have clock (i j : I) (hi : i ∈ A) (hne : i ≠ j) :
      (q i s : ℝ) - (q j s : ℝ) ≤ 2*(K : ℝ)*dist i j := by
    let m : ℕ := ⌈dist i j⌉₊
    have hd : dist i j ≤ (m : ℝ) := Nat.le_ceil _
    have near : q i (s-m) ≤ q j s := by
      by_cases hm : m ≤ s
      · apply first
        rw [min_eq_left (show s-m ≤ H by omega), Nat.cast_sub hm]
        linarith only [(slab j).1, hskew i j (q j s) (byN j), hd]
      · simp [show s-m = 0 by omega, q]
    have l := good i hi (s-m) (Nat.sub_le ..)
    change q i s ≤ q i (s-m) + K*(s-(s-m)) at l
    have hn : q i s ≤ q j s + K*m :=
      l.trans (Nat.add_le_add near (Nat.mul_le_mul_left K (by omega)))
    have hr : (q i s : ℝ) ≤ (q j s : ℝ) + (K : ℝ)*(m : ℝ) := by exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_right ha (dist_nonneg : 0 ≤ dist i j)
    rw [one_mul] at hmul
    have sep : 1 ≤ dist i j := (hmesh i j hne).trans hmul
    have round : (m : ℝ) < dist i j + 1 := Nat.ceil_lt_add_one (dist_nonneg : 0 ≤ dist i j)
    have B := mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ 2*dist i j by linarith)
      (Nat.cast_nonneg K : 0 ≤ (K : ℝ))
    linarith only [B,hr]
  refine ⟨A, fun i => q i s, hA, byN, ?_, ?_⟩
  · intro i j
    exact abs_lt.mpr ⟨by linarith only [(slab i).1,(slab j).2],
      by linarith only [(slab j).1,(slab i).2]⟩
  · intro i hi j hj
    by_cases e : i = j
    · subst j
      simp
    · have c := clock i j hi e
      have d := clock j i hj (Ne.symm e)
      rw [dist_comm j i] at d
      exact abs_le.mpr ⟨by linarith only [d], c⟩

theorem majority_dimension_drop {I Y : Type*} [MetricSpace I] [Fintype I] [Nonempty I]
    [PseudoMetricSpace Y] (h : I → ℕ → ℝ) (g : I → ℕ → Y)
    (N H K : ℕ) (a : ℝ) (ha : a ≤ 1)
    (hmesh : ∀ i j : I, i ≠ j → 1 ≤ a*dist i j)
    (hstart : ∀ i, h i 0 < 1) (hend : ∀ i, (H : ℝ) ≤ h i N)
    (hstep : ∀ i t, h i (t+1) ≤ h i t + 1)
    (hskew : ∀ i j t, h j t - h i t ≤ dist i j)
    (hupper : ∀ i j (t u : ℕ),
      dist (g i t) (g j u) ≤ dist i j + |(t : ℝ) - (u : ℝ)|)
    (hlower : ∀ i j t u, a*dist i j ≤
      max |h i t - h j u| (dist (g i t) (g j u)))
    (hbudget : 2*N < H*K) :
    ∃ A : Finset I, Fintype.card I < 2*A.card ∧ ∃ f : I → Y,
      ∀ i ∈ A, ∀ j ∈ A, a*dist i j ≤ dist (f i) (f j) ∧
        dist (f i) (f j) ≤ (1 + 2*(K : ℝ))*dist i j := by
  obtain ⟨A,t,hA,_,hthin,hclock⟩ := slice_times h N H K a ha hmesh hstart hend
    (fun i u _ => hstep i u) (fun i j u _ => hskew i j u) hbudget
  refine ⟨A,hA,fun i => g i (t i),?_⟩
  intro i hi j hj
  by_cases e : i = j
  · subst j
    simp
  · constructor
    · by_contra hn
      exact (not_lt_of_ge (hlower i j (t i) (t j)))
        (max_lt ((hthin i j).trans_le (hmesh i j e)) (lt_of_not_ge hn))
    · linarith only [hclock i hi j hj, hupper i j (t i) (t j)]

/-- A chart of a sufficiently tall finite cylinder loses one target coordinate on
a strict majority of its tracks. The coordinate and the slice are chosen after
the chart is given. Only times in `[0,N]` are used. -/
theorem finite_cylinder_loses_coordinate {I J : Type*}
    [MetricSpace I] [Fintype I] [Nonempty I]
    (F : I → ℕ → J → ℝ) (N H K : ℕ) (a R : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    (hmesh : ∀ i j : I, i ≠ j → 1 ≤ a*dist i j)
    (hdiam : ∀ i j : I, dist i j ≤ R)
    (upper : ∀ i j (t u : ℕ), t ≤ N → u ≤ N → ∀ c,
      |F i t c - F j u c| ≤ dist i j + |(t : ℝ) - (u : ℝ)|)
    (lower : ∀ i j (t u : ℕ), t ≤ N → u ≤ N → ∃ c,
      a * max (dist i j) |(t : ℝ) - (u : ℝ)| ≤ |F i t c - F j u c|)
    (hspan : (H : ℝ) + 2*R ≤ a*(N : ℝ)) (hbudget : 2*N < H*K) :
    ∃ (c : J) (A : Finset I) (t : I → ℕ), Fintype.card I < 2*A.card ∧
      (∀ i, t i ≤ N) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
        (∃ d : J, d ≠ c ∧ a*dist i j ≤ |F i (t i) d - F j (t j) d|) ∧
        ∀ d : J, |F i (t i) d - F j (t j) d| ≤ (1 + 2*(K : ℝ))*dist i j := by
  classical
  let o : I := Classical.choice ‹Nonempty I›
  obtain ⟨c,hc⟩ := lower o o N 0 le_rfl (Nat.zero_le _)
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have progress : a*(N : ℝ) ≤ |F o N c - F o 0 c| := by
    simpa only [dist_self, Nat.cast_zero, sub_zero, abs_of_nonneg hN, max_eq_right hN] using hc
  let σ : ℝ := if 0 ≤ F o N c - F o 0 c then 1 else -1
  have hσ : |σ| = 1 := by
    dsimp only [σ]
    split_ifs <;> norm_num
  have orient : σ*(F o N c - F o 0 c) = |F o N c - F o 0 c| := by
    dsimp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  let h (i : I) (t : ℕ) := σ*(F i t c - F o 0 c) - R
  have heq (i j : I) (t u : ℕ) :
      |h i t - h j u| = |F i t c - F j u c| := by
    rw [show h i t - h j u = σ*(F i t c - F j u c) by dsimp only [h]; ring,
      abs_mul, hσ, one_mul]
  have oneSide (i j : I) (t u : ℕ) (ht : t ≤ N) (hu : u ≤ N) :
      h i t - h j u ≤ dist i j + |(t : ℝ) - (u : ℝ)| :=
    (le_abs_self _).trans ((heq i j t u).le.trans (upper i j t u ht hu c))
  have root : h o 0 = -R := by simp [h]
  have top : h o N = |F o N c - F o 0 c| - R := by
    dsimp only [h]
    rw [orient]
  have start (i : I) : h i 0 < 1 := by
    have b := oneSide i o 0 0 (Nat.zero_le _) (Nat.zero_le _)
    rw [root] at b
    simp only [sub_self, abs_zero, add_zero] at b
    linarith only [b, hdiam i o]
  have finishHeight (i : I) : (H : ℝ) ≤ h i N := by
    have b := oneSide o i N N le_rfl le_rfl
    rw [top] at b
    simp only [sub_self, abs_zero, add_zero] at b
    linarith only [b, hdiam o i, hspan, progress]
  have step (i : I) (t : ℕ) (ht : t < N) : h i (t+1) ≤ h i t + 1 := by
    have b := oneSide i i (t+1) t ht ht.le
    have e : ((t+1 : ℕ) : ℝ) - (t : ℝ) = 1 := by push_cast <;> ring
    rw [dist_self, e, abs_one, zero_add] at b
    linarith only [b]
  have skew (i j : I) (t : ℕ) (ht : t ≤ N) : h j t - h i t ≤ dist i j := by
    simpa only [sub_self, abs_zero, add_zero, dist_comm j i] using oneSide j i t t ht ht
  obtain ⟨A,t,hA,ht,hthin,hclock⟩ :=
    slice_times h N H K a ha' hmesh start finishHeight step skew hbudget
  refine ⟨c,A,t,hA,ht,?_⟩
  intro i hi j hj hij
  obtain ⟨d,hd⟩ := lower i j (t i) (t j) (ht i) (ht j)
  have W : a*dist i j ≤ |F i (t i) d - F j (t j) d| :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le).trans hd
  refine ⟨⟨d, ?_, W⟩, ?_⟩
  · intro e
    subst d
    have small := hthin i j
    rw [heq] at small
    linarith only [small, W, hmesh i j hij]
  · intro v
    linarith only [hclock i hi j hj, upper i j (t i) (t j) (ht i) (ht j) v]

end CylinderSlice



end Problem
