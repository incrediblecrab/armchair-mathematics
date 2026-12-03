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

namespace NetGraphBuild

structure Tower (S : Set RealL2) where
  h : ℕ → ℝ
  L : ℕ
  N : ℕ → Finset S
  bottom : ∀ x : S, x ∈ N 0
  pos : ∀ k, 0 < h k
  twice : ∀ k, h (k+1) = 2*h k
  grow : ∀ i j, i+9 ≤ j → 512*h i ≤ h j
  top : ∀ x y : S, dist x y ≤ h L
  nested : ∀ k, N (k+1) ⊆ N k
  sep : ∀ k, ∀ x ∈ N k, ∀ y ∈ N k, x ≠ y → h k ≤ dist x y
  parent : ∀ k, ∀ x ∈ N k, ∃ y ∈ N (k+1), dist x y < 2*h k

namespace Tower
variable {S : Set RealL2} (T : Tower S)

abbrev Key := Fin (T.L+1) × ((S × S) × Fin 3)

def Legal (e : T.Key) : Prop :=
  let k := e.1.val
  let x := e.2.1.1
  let y := e.2.1.2
  x ∈ T.N k ∧
    ((e.2.2 = 0 ∧ y ∈ T.N k ∧ dist x y ≤ 8*T.h k) ∨
     (e.2.2 = 1 ∧ k < T.L ∧ y ∈ T.N (k+1) ∧ dist x y ≤ 2*T.h k))

abbrev Edge := {e : T.Key // T.Legal e}

abbrev k (e : T.Edge) := e.val.1.val
abbrev a (e : T.Edge) := e.val.2.1.1
abbrev b (e : T.Edge) := e.val.2.1.2
abbrev tag (e : T.Edge) := e.val.2.2
def dest (e : T.Edge) := if T.tag e = 0 then T.k e else T.k e + 1
def z (k : ℕ) : ℝ := if k = 0 then 0 else T.h k

theorem key_unique (e f : T.Edge) (hk : T.k e = T.k f)
    (ht : ((T.a e,T.b e),T.tag e) = ((T.a f,T.b f),T.tag f)) : e = f := by
  apply Subtype.ext
  exact Prod.ext (Fin.ext hk) ht

theorem z_bounds (k : ℕ) : 0 ≤ T.z k ∧ T.z k ≤ T.h k := by
  by_cases hk : k = 0
  · simp [z, hk, (T.pos 0).le]
  · simp [z, hk, (T.pos k).le]

theorem data (e : T.Edge) :
    T.k e ≤ T.L ∧ T.dest e ≤ T.L ∧
    T.a e ∈ T.N (T.k e) ∧ T.b e ∈ T.N (T.k e) ∧ T.b e ∈ T.N (T.dest e) ∧
    T.z (T.k e) ≤ T.z (T.dest e) ∧ T.z (T.dest e) ≤ 2*T.h (T.k e) ∧
    dist (T.a e) (T.b e) + |T.z (T.k e) - T.z (T.dest e)| ≤ 8*T.h (T.k e) ∧
    (T.tag e ≠ 0 →
      dist (T.a e) (T.b e) + |T.z (T.k e) - T.z (T.dest e)| ≤ 4*T.h (T.k e)) := by
  have hk : T.k e ≤ T.L := Nat.le_of_lt_succ e.val.1.isLt
  have p := T.pos (T.k e)
  have ⟨zl,zu⟩ := T.z_bounds (T.k e)
  obtain ⟨ha, he⟩ := e.property
  rcases he with ⟨ht, hb, hd⟩ | ⟨ht, hlt, hb, hd⟩
  · have eq : T.dest e = T.k e := if_pos ht
    rw [eq, sub_self, abs_zero, add_zero]
    exact ⟨hk,hk,ha,hb,hb,le_rfl,by linarith,hd,fun h => (h ht).elim⟩
  · have hn : T.tag e ≠ 0 := by change e.val.2.2 ≠ 0; rw [ht]; decide
    have eq : T.dest e = T.k e + 1 := if_neg hn
    have hZ : T.z (T.k e+1) = 2*T.h (T.k e) := by
      simpa only [z, Nat.succ_ne_zero, if_false] using T.twice (T.k e)
    have hle : T.z (T.k e) ≤ 2*T.h (T.k e) := by linarith
    have hd' : dist (T.a e) (T.b e) ≤ 2*T.h (T.k e) := hd
    rw [eq, hZ, abs_of_nonpos (sub_nonpos.mpr hle)]
    exact ⟨hk, hlt, ha, T.nested _ hb, hb, hle, le_rfl, by linarith,
      fun _ => by linarith⟩

def horizontal (i : ℕ) (hi : i ≤ T.L) (x y : S) (hx : x ∈ T.N i) (hy : y ∈ T.N i)
    (hd : dist x y ≤ 8*T.h i) : T.Edge :=
  ⟨(⟨i, by omega⟩, ((x,y),0)), hx, Or.inl ⟨rfl,hy,hd⟩⟩

def vertical (i : ℕ) (hi : i < T.L) (x y : S) (hx : x ∈ T.N i) (hy : y ∈ T.N (i+1))
    (hd : dist x y ≤ 2*T.h i) : T.Edge :=
  ⟨(⟨i, by omega⟩, ((x,y),1)), hx, Or.inr ⟨rfl,hi,hy,hd⟩⟩

theorem horizontal_ends (i : ℕ) (hi : i ≤ T.L) (x y : S) (hx : x ∈ T.N i)
    (hy : y ∈ T.N i) (hd : dist x y ≤ 8*T.h i) :
    ∃ e : T.Edge, T.k e = i ∧ T.dest e = i ∧ T.a e = x ∧ T.b e = y :=
  ⟨T.horizontal i hi x y hx hy hd, rfl,rfl,rfl,rfl⟩

theorem parent_ends (i : ℕ) (hi : i < T.L) (x : S) (hx : x ∈ T.N i) :
    ∃ y ∈ T.N (i+1), dist x y ≤ 2*T.h i ∧
      ∃ e : T.Edge, T.k e = i ∧ T.dest e = i+1 ∧ T.a e = x ∧ T.b e = y ∧
        T.tag e ≠ 0 := by
  obtain ⟨y,hy,hd⟩ := T.parent i x hx
  refine ⟨y,hy,hd.le,T.vertical i hi x y hx hy hd.le,rfl,rfl,rfl,rfl,?_⟩
  change (1 : Fin 3) ≠ 0
  decide

structure Frame where
  H : RealL2
  d : T.Edge → RealL2
  unitH : ‖H‖ = 1
  baseH : ∀ x : S, inner ℝ (x : RealL2) H = 0
  unitD : ∀ e, ‖d e‖ = 1
  heightD : ∀ e, inner ℝ H (d e) = 0
  vertexD : ∀ e (x : S) (c : ℝ), inner ℝ ((x : RealL2) + c • H) (d e) = 0
  privateD : ∀ e f, e ≠ f → inner ℝ (d e) (d f) = 0

theorem frame_from_axes [Fintype S]
    (axes : ∀ (A : Finset RealL2) (edges : Finset T.Edge),
      ∃ (H : RealL2) (d : T.Edge → RealL2),
        ‖H‖ = 1 ∧ (∀ u ∈ A, inner ℝ u H = 0) ∧
        (∀ i ∈ edges, ‖d i‖ = 1 ∧ inner ℝ H (d i) = 0 ∧
          ∀ u ∈ A, ∀ a : ℝ, inner ℝ (u + a • H) (d i) = 0) ∧
        ∀ i ∈ edges, ∀ j ∈ edges, i ≠ j → inner ℝ (d i) (d j) = 0) :
    Nonempty T.Frame := by
  classical
  let A : Finset RealL2 := Finset.univ.image (Subtype.val : S → RealL2)
  have hA (x : S) : (x : RealL2) ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨H,d,hh,horth,hn,hp⟩ := axes A Finset.univ
  have h (e : T.Edge) := hn e (Finset.mem_univ _)
  exact ⟨⟨H,d,hh,fun x => horth _ (hA x), fun e => (h e).1,fun e => (h e).2.1,
    fun e x c => (h e).2.2 _ (hA x) c,
    fun e f => hp e (Finset.mem_univ _) f (Finset.mem_univ _)⟩⟩

end Tower

namespace Tower.Frame
variable {S : Set RealL2} {T : Tower S} (F : T.Frame)

noncomputable def vertex (i : ℕ) (x : S) : RealL2 :=
  (x : RealL2) + T.z i • F.H

noncomputable def len (e : T.Edge) : ℝ :=
  dist (F.vertex (T.dest e) (T.b e)) (F.vertex (T.k e) (T.a e))

noncomputable def point (e : T.Edge) (t : ℝ) : RealL2 :=
  let U := F.vertex (T.k e) (T.a e)
  let V := F.vertex (T.dest e) (T.b e)
  U + t • (V-U) + ((F.len e / 2) * min t (1-t)) • F.d e

def graph : Set RealL2 := {x | ∃ e t, t ∈ Set.Icc (0:ℝ) 1 ∧ x = F.point e t}

theorem point_zero (e : T.Edge) : F.point e 0 = F.vertex (T.k e) (T.a e) := by
  simp [point]

theorem point_one (e : T.Edge) : F.point e 1 = F.vertex (T.dest e) (T.b e) := by
  simp [point]

theorem vertex_mem (i : ℕ) (hi : i ≤ T.L) (x : S) (hx : x ∈ T.N i) :
    F.vertex i x ∈ F.graph := by
  have hd : dist x x ≤ 8*T.h i := by rw [dist_self]; linarith only [T.pos i]
  obtain ⟨e,hk,_,ha,_⟩ := T.horizontal_ends i hi x x hx hx hd
  exact ⟨e,0,⟨le_rfl,zero_le_one⟩,by rw [F.point_zero, hk, ha]⟩

theorem subset_graph : S ⊆ F.graph := by
  intro x hx
  have H := F.vertex_mem 0 (Nat.zero_le _) ⟨x,hx⟩ (T.bottom ⟨x,hx⟩)
  simpa only [vertex, Tower.z, if_pos rfl, zero_smul, add_zero] using H

theorem point_off_axis (e f : T.Edge) (hne : e ≠ f) (t : ℝ) :
    inner ℝ (F.point e t) (F.d f) = 0 := by
  simp only [point, vertex, inner_add_left, inner_sub_left, real_inner_smul_left,
    F.privateD e f hne, F.baseH, F.heightD, mul_zero, add_zero, sub_zero,
    F.vertexD]

theorem vertex_height (i : ℕ) (x : S) : inner ℝ (F.vertex i x) F.H = T.z i := by
  simp [vertex, inner_add_left, real_inner_smul_left, F.baseH, F.unitH,
    real_inner_self_eq_norm_sq]

theorem height_slab (e : T.Edge) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (T.k e ≠ 0 → T.h (T.k e) ≤ inner ℝ (F.point e t) F.H) ∧
      inner ℝ (F.point e t) F.H ≤ 2*T.h (T.k e) := by
  obtain ⟨_,_,_,_,_,hl,hu,_,_⟩ := T.data e
  have ho : inner ℝ (F.d e) F.H = 0 := by rw [real_inner_comm]; exact F.heightD e
  have he : inner ℝ (F.point e t) F.H =
      T.z (T.k e) + t*(T.z (T.dest e)-T.z (T.k e)) := by
    simp only [point, inner_add_left, inner_sub_left, real_inner_smul_left,
      F.vertex_height, ho, mul_zero, add_zero]
  have low : T.z (T.k e) ≤ inner ℝ (F.point e t) F.H := by
    linarith only [he, mul_nonneg ht.1 (sub_nonneg.mpr hl)]
  refine ⟨fun hk => ?_, ?_⟩
  · simpa only [Tower.z, if_neg hk] using low
  · nlinarith only [he, hu, mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hl)]

theorem vertex_bounds (m n : ℕ) (x y : S) :
    let δ := dist (F.vertex m x) (F.vertex n y)
    dist x y ≤ δ ∧ |T.z m-T.z n| ≤ δ ∧ δ ≤ dist x y + |T.z m-T.z n| := by
  dsimp only
  let X := (x : RealL2)
  let Y := (y : RealL2)
  have hd : F.vertex m x - F.vertex n y = (X-Y) + (T.z m-T.z n) • F.H := by
    rw [sub_smul]
    dsimp [vertex,X,Y]
    abel
  have ho : inner ℝ (X-Y) ((T.z m-T.z n) • F.H) = 0 := by
    simp only [X,Y,real_inner_smul_right,inner_sub_left,F.baseH,sub_zero,mul_zero]
  have hs : dist (F.vertex m x) (F.vertex n y)^2 = dist x y ^ 2 + (T.z m-T.z n)^2 := by
    change dist (F.vertex m x) (F.vertex n y)^2 = dist X Y ^ 2 + _
    rw [dist_eq_norm, hd, norm_add_sq_real, ho, norm_smul, F.unitH, Real.norm_eq_abs,
      mul_one, sq_abs, dist_eq_norm X Y]
    ring
  refine ⟨(sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_,
    (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp ?_,
    (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg (abs_nonneg _))).mp ?_⟩
  · linarith only [hs, sq_nonneg (T.z m-T.z n)]
  · linarith only [hs, sq_abs (T.z m-T.z n), sq_nonneg (dist x y)]
  · nlinarith only [hs, sq_abs (T.z m-T.z n),
      mul_nonneg (dist_nonneg : 0 ≤ dist x y) (abs_nonneg (T.z m-T.z n))]

theorem edge_length (e : T.Edge) :
    F.len e ≤ 8*T.h (T.k e) ∧ (T.tag e ≠ 0 → F.len e ≤ 4*T.h (T.k e)) := by
  obtain ⟨_,_,_,_,_,_,_,hu,hp⟩ := T.data e
  have H : F.len e ≤ dist (T.a e) (T.b e) + |T.z (T.k e)-T.z (T.dest e)| := by
    unfold len
    rw [dist_comm]
    exact (F.vertex_bounds _ _ _ _).2.2
  exact ⟨H.trans hu, fun ht => H.trans (hp ht)⟩

theorem vertex_scale (m n : ℕ) (x y : S) (hx : x ∈ T.N m) (hy : y ∈ T.N n)
    (hne : F.vertex m x ≠ F.vertex n y) :
    T.h (max m n) ≤ 2 * dist (F.vertex m x) (F.vertex n y) := by
  have H := F.vertex_bounds m n x y
  have same (he : m = n) : T.h m ≤ dist (F.vertex m x) (F.vertex n y) := by
    subst n
    have ne : x ≠ y := by rintro rfl; exact hne rfl
    exact (T.sep m x hx y hy ne).trans H.1
  have mono : Monotone T.h := monotone_nat_of_le_succ (fun i => by
    linarith only [T.twice i, T.pos i])
  have jump {i j : ℕ} (hij : i < j) : T.h j ≤ 2*(T.z j-T.z i) := by
    have hj : T.z j = T.h j := if_neg (by omega)
    rw [hj]
    linarith only [(T.z_bounds i).2, T.twice i, mono (show i+1 ≤ j from hij)]
  rcases lt_trichotomy m n with hl | he | hg
  · rw [max_eq_right hl.le]
    linarith only [jump hl, (abs_le.mp H.2.1).1]
  · rw [max_eq_left he.ge]
    linarith only [same he, T.pos m]
  · rw [max_eq_left hg.le]
    linarith only [jump hg, (abs_le.mp H.2.1).2]

theorem sites_close
    (upper : ∀ (e : T.Edge) (t s : ℝ), dist (F.point e t) (F.point e s) ≤
      (3/2 : ℝ) * |t-s| * F.len e)
    (e : T.Edge) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (F.point e t) (T.a e : RealL2) ≤ 14*T.h (T.k e) ∧
    dist (F.point e t) (T.b e : RealL2) ≤ 14*T.h (T.k e) := by
  have offset (i : ℕ) (x : S) : dist (F.vertex i x) (x : RealL2) = T.z i := by
    rw [vertex, dist_eq_norm, add_sub_cancel_left, norm_smul, F.unitH, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (T.z_bounds i).1]
  have U := upper e t 0
  have V := upper e t 1
  rw [F.point_zero, sub_zero, abs_of_nonneg ht.1] at U
  rw [F.point_one, abs_of_nonpos (sub_nonpos.mpr ht.2)] at V
  have L := (F.edge_length e).1
  have hL : 0 ≤ F.len e := dist_nonneg
  have ha := dist_triangle (F.point e t) (F.vertex (T.k e) (T.a e)) (T.a e : RealL2)
  have hb := dist_triangle (F.point e t) (F.vertex (T.dest e) (T.b e)) (T.b e : RealL2)
  rw [offset] at ha hb
  obtain ⟨_,_,_,_,_,_,hz,_,_⟩ := T.data e
  constructor
  · linarith only [ha,U,L,mul_le_mul_of_nonneg_right ht.2 hL,(T.z_bounds (T.k e)).2,T.pos (T.k e)]
  · linarith only [hb,V,L,mul_nonneg ht.1 hL,hz]

theorem local_routes
    (W : RealL2 → RealL2 → ℝ → Prop)
    (budget : ∀ {x y : RealL2} {c d : ℝ}, W x y c → c ≤ d → W x y d)
    (edge : ∀ e, W (F.point e 0) (F.point e 1) ((3/2 : ℝ)*F.len e)) :
    (∀ i < T.L, ∀ x ∈ T.N i, ∃ y ∈ T.N (i+1), dist x y ≤ 2*T.h i ∧
      W (F.vertex i x) (F.vertex (i+1) y) (6*T.h i)) ∧
    (∀ i ≤ T.L, ∀ x ∈ T.N i, ∀ y ∈ T.N i, dist x y ≤ 8*T.h i →
      W (F.vertex i x) (F.vertex i y) (12*T.h i)) := by
  have along (e : T.Edge) :
      W (F.vertex (T.k e) (T.a e)) (F.vertex (T.dest e) (T.b e)) ((3/2 : ℝ)*F.len e) := by
    simpa only [F.point_zero, F.point_one] using edge e
  constructor
  · intro i hi x hx
    obtain ⟨y,hy,hd,e,hk,hdest,ha,hb,ht⟩ := T.parent_ends i hi x hx
    have w := along e
    have c := (F.edge_length e).2 ht
    rw [hk, hdest, ha, hb] at w
    rw [hk] at c
    exact ⟨y,hy,hd,budget w (by linarith only [c])⟩
  · intro i hi x hx y hy hd
    obtain ⟨e,hk,hdest,ha,hb⟩ := T.horizontal_ends i hi x y hx hy hd
    have w := along e
    have c := (F.edge_length e).1
    rw [hk, hdest, ha, hb] at w
    rw [hk] at c
    exact budget w (by linarith only [c])

end Tower.Frame
end NetGraphBuild



end Problem
