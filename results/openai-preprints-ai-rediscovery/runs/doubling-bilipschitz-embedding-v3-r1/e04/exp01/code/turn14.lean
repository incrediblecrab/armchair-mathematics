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

namespace NetGraphPacking

structure Certificate (S G : Set RealL2) where
  scale : ℕ → ℝ
  positive : ∀ k, 0 < scale k
  growth : ∀ i j, i + 9 ≤ j → 512 * scale i ≤ scale j
  net : ℕ → Set S
  separated : ∀ k, ∀ a ∈ net k, ∀ c ∈ net k, a ≠ c → scale k ≤ dist a c
  layer : G → ℕ
  left : G → S
  right : G → S
  tag : G → Fin 3
  sites : ∀ p, left p ∈ net (layer p) ∧ right p ∈ net (layer p)
  closeLeft : ∀ p : G, dist (p : RealL2) (left p : RealL2) ≤ 14 * scale (layer p)
  closeRight : ∀ p : G, dist (p : RealL2) (right p : RealL2) ≤ 14 * scale (layer p)
  height : G → ℝ
  heightLip : ∀ p q, |height p - height q| ≤ dist p q
  heightLo : ∀ p, layer p ≠ 0 → scale (layer p) ≤ height p
  heightHi : ∀ p, height p ≤ 2 * scale (layer p)
  param : G → ℝ
  chord : ∀ p q, layer p = layer q →
    ((left p, right p), tag p) = ((left q, right q), tag q) →
    |param p - param q| ≤ dist p q ∧ dist p q ≤ (3/2 : ℝ) * |param p - param q|

private theorem fiberCap {I K : Type*} (A : Finset I) (keys : Finset K)
    (key : I → K) (N : ℕ) (hkey : ∀ i ∈ A, key i ∈ keys)
    (hf : ∀ k ∈ keys, ∀ B : Finset I, B ⊆ A →
      (∀ i ∈ B, key i = k) → B.card ≤ N) :
    A.card ≤ keys.card * N := by
  classical
  let F (k : K) := A.filter (fun i => key i = k)
  have hc : A ⊆ keys.biUnion F := by
    intro i hi
    exact Finset.mem_biUnion.mpr
      ⟨key i, hkey i hi, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  calc
    A.card ≤ (keys.biUnion F).card := Finset.card_le_card hc
    _ ≤ ∑ k ∈ keys, (F k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ keys, N := by
      apply Finset.sum_le_sum
      intro k hk
      apply hf k hk
      · exact Finset.filter_subset _ _
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
    _ = _ := by simp

private theorem intervalCap {I : Type*} (A : Finset I) (p : I → ℝ)
    (a step : ℝ) (m : ℕ)
    (hwin : ∀ i ∈ A, a ≤ p i ∧ p i < a + (m : ℝ)*step)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → step ≤ |p i - p j|) :
    A.card ≤ m := by
  classical
  induction m generalizing A with
  | zero =>
    have h : A = ∅ := by
      by_contra hn
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      obtain ⟨l,u⟩ := hwin i hi
      simp only [Nat.cast_zero, zero_mul, add_zero] at u
      exact (not_lt_of_ge l) u
    simp [h]
  | succ m ih =>
    let L := A.filter (fun i => p i < a + (m : ℝ)*step)
    let R := A.filter (fun i => a + (m : ℝ)*step ≤ p i)
    have hL : L.card ≤ m := by
      apply ih
      · intro i hi
        obtain ⟨hi',hlt⟩ := Finset.mem_filter.mp hi
        exact ⟨(hwin i hi').1, hlt⟩
      · intro i hi j hj
        exact hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
    have hR : R.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hij
      obtain ⟨hi', hil⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj', hjl⟩ := Finset.mem_filter.mp hj
      have tiu := (hwin i hi').2
      have tju := (hwin j hj').2
      rw [Nat.cast_succ, add_mul, one_mul] at tiu tju
      exact (not_lt_of_ge (hsep i hi' j hj' hij))
        (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hc : A ⊆ L ∪ R := by
      intro i hi
      by_cases h : p i < a + (m : ℝ)*step
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi,h⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,le_of_not_gt h⟩))
    exact (Finset.card_le_card hc).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hL hR))

private theorem arcCap {X : Type*} [PseudoMetricSpace X]
    (A : Finset X) (τ : X → ℝ) (x : X) (r : ℝ)
    (hball : ∀ i ∈ A, dist i x < r)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r/2 ≤ dist i j)
    (hedge : ∀ i ∈ A, ∀ j ∈ A, |τ i - τ j| ≤ dist i j ∧
      dist i j ≤ (3/2 : ℝ)*|τ i - τ j|) :
    A.card ≤ 12 := by
  classical
  by_cases hA : A = ∅
  · simp [hA]
  obtain ⟨o, ho⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  apply intervalCap A τ (τ o - 2*r) (r/3) 12
  · intro i hi
    have T := dist_triangle i x o
    rw [dist_comm x o] at T
    have H : |τ i - τ o| < 2*r := by
      linarith only [(hedge i hi o ho).1, T, hball i hi, hball o ho]
    obtain ⟨l,u⟩ := abs_lt.mp H
    constructor <;> norm_num <;> linarith
  · intro i hi j hj hij
    linarith only [hsep i hi j hj hij, (hedge i hi j hj).2]

private theorem doublingOfCap {G : Set RealL2} (N : ℕ)
    (cap : ∀ x : G, ∀ r : ℝ, 0 < r → ∀ A : Finset G,
      (∀ y ∈ A, dist y x < r) →
      (∀ y ∈ A, ∀ z ∈ A, y ≠ z → r/2 ≤ dist y z) → A.card ≤ N) :
    DoublingAtMost G N := by
  classical
  intro x r hr
  by_contra hno
  have grow (n : ℕ) (hn : n ≤ N+1) : ∃ A : Finset G, A.card = n ∧
      (∀ y ∈ A, dist y x < r) ∧
      (∀ y ∈ A, ∀ z ∈ A, y ≠ z → r/2 ≤ dist y z) := by
    induction n with
    | zero => exact ⟨∅, by simp, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨A, hcard, hball, hsep⟩ := ih (by omega)
      have hbad : ∃ y : G, dist y x < r ∧ ∀ z ∈ A, r/2 ≤ dist y z := by
        by_contra! h
        exact hno ⟨A, by omega, h⟩
      obtain ⟨y, hy, hfar⟩ := hbad
      have hyA : y ∉ A := by
        intro h
        have H := hfar y h
        rw [dist_self] at H
        linarith
      refine ⟨insert y A, by rw [Finset.card_insert_of_notMem hyA, hcard], ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with he | ha
        · simpa only [he] using (show dist z x < r from he ▸ hy)
        · exact hball z ha
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with eu | ua
        · rcases Finset.mem_insert.mp hv with ev | va
          · exact (huv (eu.trans ev.symm)).elim
          · simpa only [eu] using hfar v va
        · rcases Finset.mem_insert.mp hv with ev | va
          · rw [ev, dist_comm]
            exact hfar u ua
          · exact hsep u ua v va huv
  obtain ⟨A, hc, hb, hs⟩ := grow (N+1) le_rfl
  have := cap x r hr A hb hs
  omega

theorem Certificate.doubling {S G : Set RealL2} {b : ℕ}
    (d : Certificate S G) (hb : DoublingAtMost S b) :
    DoublingAtMost G (b^5 + 9*(b^10*b^10*3*12)) := by
  classical
  apply doublingOfCap
  intro x r hr A hball hsep
  let F := A.filter (fun p => 128*d.scale (d.layer p) ≤ r)
  let C := A.filter (fun p => r < 128*d.scale (d.layer p))
  have hFA : F ⊆ A := Finset.filter_subset _ _
  have hCA : C ⊆ A := Finset.filter_subset _ _
  have hfine : F.card ≤ b^5 := by
    by_cases hem : F = ∅
    · simp [hem]
    obtain ⟨o, ho⟩ := Finset.nonempty_iff_ne_empty.mpr hem
    have near (p : G) (hp : p ∈ F) : dist (p : RealL2) (d.left p : RealL2) ≤ r/8 := by
      have H : 128*d.scale (d.layer p) ≤ r := (Finset.mem_filter.mp hp).2
      linarith only [H, d.closeLeft p, d.positive (d.layer p)]
    have ball (p : G) (hp : p ∈ F) : dist (d.left p : RealL2) (x : RealL2) < 9*r/8 := by
      have T := dist_triangle (d.left p : RealL2) (p : RealL2) (x : RealL2)
      rw [dist_comm (d.left p : RealL2) (p : RealL2)] at T
      have H : dist (p : RealL2) (x : RealL2) < r := hball p (hFA hp)
      linarith only [T, H, near p hp]
    apply prism_pack_labels hb d.left (r/8) (by positivity) 5 (d.left o) F
    · intro p hp
      change dist (d.left p : RealL2) (d.left o : RealL2) < _
      have T := dist_triangle (d.left p : RealL2) (x : RealL2) (d.left o : RealL2)
      rw [dist_comm (x : RealL2) (d.left o : RealL2)] at T
      linarith only [T, ball p hp, ball o ho, hr]
    · intro i hi j hj hij
      change 2*(r/8) ≤ dist (d.left i : RealL2) (d.left j : RealL2)
      have T := dist_triangle (d.left i : RealL2) (d.left j : RealL2) (j : RealL2)
      rw [dist_comm (d.left j : RealL2) (j : RealL2)] at T
      have H : r/2 ≤ dist (i : RealL2) (j : RealL2) := hsep i (hFA hi) j (hFA hj) hij
      linarith only [H, T, dist_triangle (i : RealL2) (d.left i : RealL2) (j : RealL2),
        near i hi, near j hj]
  let J := C.image d.layer
  have levelBounds (k : ℕ) (hk : k ∈ J) :
      r < 128*d.scale k ∧ d.height x-r < 2*d.scale k ∧
      (k ≠ 0 → d.scale k < d.height x+r) := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨lo,hi⟩ := abs_lt.mp ((d.heightLip p x).trans_lt (hball p (hCA hp)))
    refine ⟨(Finset.mem_filter.mp hp).2, ?_, ?_⟩
    · linarith only [lo, d.heightHi p]
    · intro h
      linarith only [hi, d.heightLo p h]
  have hJ : J.card ≤ 9 := by
    by_cases he : J = ∅
    · simp [he]
    let i := J.min' (Finset.nonempty_iff_ne_empty.mpr he)
    have hi : i ∈ J := Finset.min'_mem _ _
    have sub : J ⊆ Finset.Ico i (i+9) := by
      intro j hj
      apply Finset.mem_Ico.mpr
      refine ⟨Finset.min'_le _ _ hj, ?_⟩
      by_contra! h
      have hu := (levelBounds j hj).2.2 (by omega)
      linarith only [hu, (levelBounds i hi).1, (levelBounds i hi).2.1,
        d.growth i j h, d.positive i]
    simpa using Finset.card_le_card sub
  have layerCap (k : ℕ) (B : Finset G) (hB : B ⊆ C)
      (hk : ∀ p ∈ B, d.layer p = k) : B.card ≤ b^10*b^10*3*12 := by
    have siteCap (w : G → S)
        (close : ∀ p : G, dist (p : RealL2) (w p : RealL2) ≤ 14*d.scale (d.layer p))
        (mem : ∀ p, w p ∈ d.net (d.layer p)) : (B.image w).card ≤ b^10 := by
      by_cases hem : B = ∅
      · simp [hem]
      obtain ⟨o,ho⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      have ball (p : G) (hp : p ∈ B) : dist (w p : RealL2) (x : RealL2) < 256*d.scale k := by
        have large : r < 128*d.scale (d.layer p) := (Finset.mem_filter.mp (hB hp)).2
        have near := close p
        rw [hk p hp] at large near
        have T := dist_triangle (w p : RealL2) (p : RealL2) (x : RealL2)
        rw [dist_comm (w p : RealL2) (p : RealL2)] at T
        have H : dist (p : RealL2) (x : RealL2) < r := hball p (hCA (hB hp))
        linarith only [T, H, near, large, d.positive k]
      apply prism_pack_labels hb id (d.scale k/2) (half_pos (d.positive k)) 10 (w o) (B.image w)
      · intro a ha
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
        change dist (w p : RealL2) (w o : RealL2) < _
        have T := dist_triangle (w p : RealL2) (x : RealL2) (w o : RealL2)
        rw [dist_comm (x : RealL2) (w o : RealL2)] at T
        linarith only [T, ball p hp, ball o ho]
      · intro a ha c hc hac
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
        have mp : w p ∈ d.net k := by simpa only [hk p hp] using mem p
        have mq : w q ∈ d.net k := by simpa only [hk q hq] using mem q
        change 2*(d.scale k/2) ≤ dist (w p) (w q)
        linarith only [d.separated k _ mp _ mq hac]
    let keys := (B.image d.left ×ˢ B.image d.right) ×ˢ (Finset.univ : Finset (Fin 3))
    let key (p : G) := ((d.left p, d.right p), d.tag p)
    have count : B.card ≤ keys.card * 12 := by
      apply fiberCap B keys key 12
      · intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩, Finset.mem_univ _⟩
      · intro e _ T hT he
        apply arcCap T d.param x r
        · intro p hp
          exact hball p (hCA (hB (hT hp)))
        · intro p hp q hq
          exact hsep p (hCA (hB (hT hp))) q (hCA (hB (hT hq)))
        · intro p hp q hq
          exact d.chord p q ((hk p (hT hp)).trans (hk q (hT hq)).symm)
            ((he p hp).trans (he q hq).symm)
    apply count.trans
    have hl := siteCap d.left d.closeLeft (fun p => (d.sites p).1)
    have hv := siteCap d.right d.closeRight (fun p => (d.sites p).2)
    simpa [keys] using Nat.mul_le_mul_right 12
      (Nat.mul_le_mul_right 3 (Nat.mul_le_mul hl hv))
  have hcoarse : C.card ≤ 9*(b^10*b^10*3*12) := by
    have bound := fiberCap C J d.layer (b^10*b^10*3*12)
      (fun p hp => Finset.mem_image_of_mem _ hp) (fun k _ B hB hk => layerCap k B hB hk)
    exact bound.trans (Nat.mul_le_mul_right _ hJ)
  have sub : A ⊆ F ∪ C := by
    intro p hp
    by_cases h : 128*d.scale (d.layer p) ≤ r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,lt_of_not_ge h⟩)
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hfine hcoarse))

def arcSet {I : Type*} (point : I → ℝ → RealL2) : Set RealL2 :=
  {x | ∃ i t, t ∈ Set.Icc (0 : ℝ) 1 ∧ x = point i t}

theorem arcSet_doubling {I : Type*} {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (h : ℕ → ℝ) (hp : ∀ k, 0 < h k)
    (grow : ∀ i j, i+9 ≤ j → 512*h i ≤ h j)
    (N : ℕ → Set S)
    (sep : ∀ k, ∀ a ∈ N k, ∀ c ∈ N k, a ≠ c → h k ≤ dist a c)
    (k : I → ℕ) (u v : I → S) (tag : I → Fin 3)
    (uniqueKey : ∀ i j, k i = k j →
      ((u i,v i),tag i) = ((u j,v j),tag j) → i = j)
    (sites : ∀ i, u i ∈ N (k i) ∧ v i ∈ N (k i))
    (point : I → ℝ → RealL2) (len : I → ℝ) (H : RealL2) (hH : ‖H‖ = 1)
    (close : ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
      dist (point i t) (u i : RealL2) ≤ 14*h (k i) ∧
      dist (point i t) (v i : RealL2) ≤ 14*h (k i))
    (height : ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
      (k i ≠ 0 → h (k i) ≤ inner ℝ (point i t) H) ∧
      inner ℝ (point i t) H ≤ 2*h (k i))
    (chord : ∀ i t s, t ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 →
      |t * len i - s * len i| ≤ dist (point i t) (point i s) ∧
      dist (point i t) (point i s) ≤ (3/2 : ℝ)*|t * len i - s * len i|) :
    DoublingAtMost (arcSet point) (b^5 + 9*(b^10*b^10*3*12)) := by
  classical
  let G := arcSet point
  have represent (p : G) : ∃ i t, t ∈ Set.Icc (0:ℝ) 1 ∧ (p : RealL2) = point i t :=
    p.property
  choose e τ hτ he using represent
  apply Certificate.doubling (S := S) (G := G) _ hb
  refine {
    scale := h, positive := hp, growth := grow, net := N, separated := sep
    layer := fun p => k (e p), left := fun p => u (e p), right := fun p => v (e p)
    tag := fun p => tag (e p), sites := fun p => sites (e p)
    closeLeft := ?_, closeRight := ?_, height := fun p => inner ℝ (p : RealL2) H
    heightLip := ?_, heightLo := ?_, heightHi := ?_
    param := fun p => τ p * len (e p), chord := ?_ }
  · intro p
    rw [he p]
    exact (close _ _ (hτ p)).1
  · intro p
    rw [he p]
    exact (close _ _ (hτ p)).2
  · intro p q
    change |inner ℝ (p : RealL2) H - inner ℝ (q : RealL2) H| ≤
      dist (p : RealL2) (q : RealL2)
    rw [← inner_sub_left, dist_eq_norm]
    simpa only [hH, mul_one] using abs_real_inner_le_norm ((p : RealL2) - q) H
  · intro p hk
    rw [he p]
    exact (height _ _ (hτ p)).1 hk
  · intro p
    rw [he p]
    exact (height _ _ (hτ p)).2
  · intro p q hk hkey
    have eq := uniqueKey _ _ hk hkey
    change |τ p * len (e p) - τ q * len (e q)| ≤ dist (p : RealL2) (q : RealL2) ∧
      dist (p : RealL2) (q : RealL2) ≤ (3/2 : ℝ)*|τ p * len (e p) - τ q * len (e q)|
    rw [he p, he q, ← eq]
    exact chord _ _ _ (hτ p) (hτ q)

end NetGraphPacking



end Problem
