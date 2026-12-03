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

namespace SparseTests

private theorem thin {X : Type*} [MetricSpace X] (A : Finset X) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ B : Finset X, B ⊆ A ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y) ∧
      ∀ x ∈ A, ∃ z ∈ B, dist x z ≤ δ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert x A hx ih =>
    obtain ⟨B, hBA, hsep, hcov⟩ := ih
    by_cases hn : ∃ z ∈ B, dist x z ≤ δ
    · refine ⟨B, fun z hz => Finset.mem_insert_of_mem (hBA hz), hsep, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with he | hy
      · simpa only [he] using hn
      · exact hcov y hy
    · have far (z : X) (hz : z ∈ B) : δ ≤ dist x z :=
        (lt_of_not_ge (fun h => hn ⟨z, hz, h⟩)).le
      refine ⟨insert x B, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with he | hz
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert_of_mem (hBA hz)
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with he | hu
        · subst u
          rcases Finset.mem_insert.mp hv with he | hv
          · exact (huv he.symm).elim
          · exact far v hv
        · rcases Finset.mem_insert.mp hv with he | hv
          · subst v
            rw [dist_comm]
            exact far u hu
          · exact hsep u hu v hv huv
      · intro y hy
        rcases Finset.mem_insert.mp hy with he | hy
        · exact ⟨x, Finset.mem_insert_self .., by simpa only [he, dist_self] using hδ⟩
        · obtain ⟨z, hz, hd⟩ := hcov y hy
          exact ⟨z, Finset.mem_insert_of_mem hz, hd⟩

private theorem nets (X : Type*) [MetricSpace X] [Fintype X]
    (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hbase : ∀ x y : X, x ≠ y → r 0 ≤ dist x y) :
    ∃ net : ℕ → Finset X, (∀ x, x ∈ net 0) ∧ Antitone net ∧
      (∀ i, ∀ x ∈ net i, ∀ y ∈ net i, x ≠ y → r i ≤ dist x y) ∧
      ∀ i, ∀ x ∈ net i, ∃ z ∈ net (i+1), dist x z ≤ r (i+1) := by
  classical
  let next (i : ℕ) (A : Finset X) := Classical.choose (thin A (r (i+1)) (hr _))
  let net : ℕ → Finset X := Nat.rec Finset.univ (fun i A => next i A)
  have spec (i : ℕ) : net (i+1) ⊆ net i ∧
      (∀ x ∈ net (i+1), ∀ y ∈ net (i+1), x ≠ y → r (i+1) ≤ dist x y) ∧
      ∀ x ∈ net i, ∃ z ∈ net (i+1), dist x z ≤ r (i+1) :=
    Classical.choose_spec (thin (net i) (r (i+1)) (hr _))
  refine ⟨net, fun x => Finset.mem_univ x,
    antitone_nat_of_succ_le (fun i => (spec i).1), ?_, fun i => (spec i).2.2⟩
  intro i
  cases i with
  | zero => exact fun x _ y _ h => hbase x y h
  | succ i => exact (spec i).2.1

private theorem bracket (r : ℕ → ℝ) (dbl : ∀ i, r (i+1) = 2*r i) (L d : ℝ)
    (h0 : L*r 0 ≤ d) (m : ℕ) (htop : d < 2*L*r m) :
    ∃ i ≤ m, L*r i ≤ d ∧ d < 2*L*r i := by
  induction m with
  | zero => exact ⟨0, le_rfl, h0, htop⟩
  | succ m ih =>
    by_cases hd : d < 2*L*r m
    · obtain ⟨i, hi, hl, hu⟩ := ih hd
      exact ⟨i, hi.trans (Nat.le_succ m), hl, hu⟩
    · refine ⟨m+1, le_rfl, ?_, htop⟩
      rw [dbl m]
      linarith only [le_of_not_gt hd]

private theorem scales (X : Type*) [MetricSpace X] [Fintype X] (L : ℝ) (hL : 1 ≤ L) :
    ∃ (r : ℕ → ℝ) (m : ℕ), (∀ i, 0 < r i) ∧ (∀ i, r (i+1) = 2*r i) ∧
      (∀ x y : X, x ≠ y → r 0 ≤ dist x y) ∧
      ∀ x y : X, x ≠ y → ∃ i ≤ m, L*r i ≤ dist x y ∧ dist x y < 2*L*r i := by
  classical
  let A : Finset ℝ := insert 1 (Finset.univ.image (fun p : X × X => dist p.1 p.2))
  let B := A.filter (fun t => 0 < t)
  have hone : (1 : ℝ) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., by norm_num⟩
  have hB : B.Nonempty := ⟨1, hone⟩
  let lo := B.min' hB
  let hi := B.max' hB
  have hlo : 0 < lo := (Finset.mem_filter.mp (B.min'_mem hB)).2
  have hit {x y : X} (h : x ≠ y) : dist x y ∈ B := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(x,y), Finset.mem_univ _, rfl⟩), dist_pos.mpr h⟩
  have hL0 : 0 < L := by linarith only [hL]
  let r (i : ℕ) := (2 : ℝ)^i * (lo/L)
  have pos (i : ℕ) : 0 < r i := by dsimp only [r]; positivity
  have dbl (i : ℕ) : r (i+1) = 2*r i := by dsimp only [r]; rw [pow_succ]; ring
  have val (i : ℕ) : L*r i = (2 : ℝ)^i * lo := by dsimp only [r]; field_simp [ne_of_gt hL0]
  have rz : L*r 0 = lo := by simpa only [pow_zero, one_mul] using val 0
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (hi/lo) (by norm_num : (1:ℝ) < 2)
  have ht : hi < L*r m := by rw [val]; exact (div_lt_iff₀ hlo).mp hm
  refine ⟨r, m, pos, dbl, ?_, ?_⟩
  · intro x y h
    have hv := mul_le_mul_of_nonneg_right hL (pos 0).le
    have hd : lo ≤ dist x y := B.min'_le _ (hit h)
    linarith only [hv, rz, hd]
  · intro x y h
    refine bracket r dbl L (dist x y) ?_ m ?_
    · rw [rz]
      exact B.min'_le _ (hit h)
    · have hd : dist x y ≤ hi := B.le_max' _ (hit h)
      linarith only [hd, ht, mul_pos hL0 (pos m)]

private theorem charge {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (net : ℕ → Finset S) (start : ∀ x, x ∈ net 0) (down : Antitone net)
    (r : ℕ → ℝ) (mono : Monotone r) (pos : ∀ i, 0 < r i)
    (sep : ∀ i, ∀ x ∈ net i, ∀ y ∈ net i, x ≠ y → r i ≤ dist x y)
    (m n : ℕ) (R : ℝ) (hR : 0 ≤ R) (hn : 2*R < (2 : ℝ)^n) :
    ∃ test : S → Finset S, (∀ x, (test x).card ≤ b^n) ∧
      ∀ i ≤ m, ∀ x ∈ net i, ∀ y ∈ net i, dist x y ≤ R*r i →
        y ∈ test x ∨ x ∈ test y := by
  classical
  let I (x : S) := (Finset.range (m+1)).filter (fun i => x ∈ net i)
  have nz (x : S) : (I x).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), start x⟩⟩
  let h (x : S) := (I x).max' (nz x)
  have last (x : S) : x ∈ net (h x) ∧ ∀ i ≤ m, x ∈ net i → i ≤ h x := by
    refine ⟨(Finset.mem_filter.mp ((I x).max'_mem (nz x))).2, ?_⟩
    intro i hi hx
    exact (I x).le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx⟩)
  let test (x : S) := (net (h x)).filter (fun y => dist y x ≤ R*r (h x))
  refine ⟨test, ?_, ?_⟩
  · intro x
    have hr := pos (h x)
    apply prism_pack_labels hb (fun y : S => y) (r (h x)/2) (by positivity) n x (test x)
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      have strict := mul_lt_mul_of_pos_right hn hr
      change dist y x < (2 : ℝ)^n * (r (h x)/2)
      linarith only [hy', strict]
    · intro y hy z hz hyz
      have hs := sep (h x) y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 hyz
      change 2*(r (h x)/2) ≤ dist y z
      linarith only [hs]
  · have includeAt (x y : S) (i : ℕ) (hi : i ≤ m) (hx : x ∈ net i)
        (hxy : h x ≤ h y) (hd : dist y x ≤ R*r i) : y ∈ test x := by
      apply Finset.mem_filter.mpr
      refine ⟨down hxy (last y).1, hd.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (mono ((last x).2 i hi hx)) hR
    intro i hi x hx y hy hd
    rcases le_total (h x) (h y) with hxy | hyx
    · exact Or.inl (includeAt x y i hi hx hxy (by simpa only [dist_comm y x] using hd))
    · exact Or.inr (includeAt y x i hi hy hyx hd)

private theorem via {Z : Type*} [PseudoMetricSpace Z] (x y p q : Z) :
    dist x y ≤ dist x p + dist p q + dist y q := by
  have h := dist_triangle p q y
  rw [dist_comm q y] at h
  linarith only [h, dist_triangle x p y]

universe u

theorem finite_sparse_tests {S : Set RealL2} [Fintype S] {b : ℕ} (hb : DoublingAtMost S b)
    (T : ℝ) (hT : 1 ≤ T) (n : ℕ) (hn : 64*(T+1)+8 < (2:ℝ)^n) :
    ∃ test : S → Finset S, (∀ x, (test x).card ≤ b^n) ∧
      ∀ (Y : Type u) [PseudoMetricSpace Y] (f : S → Y),
        (∀ x, ∀ y ∈ test x, dist x y ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ T * dist x y) →
        ∀ x y, (3/4:ℝ)*dist x y ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ (5/4:ℝ)*T*dist x y := by
  classical
  let L : ℝ := 16*(T+1)
  let R : ℝ := 2*L+4
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hR : 2 ≤ R := by dsimp only [R]; linarith
  have hn' : 2*R < (2:ℝ)^n := by dsimp only [R,L]; linarith only [hn]
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨r,m,pos,dbl,base,levels⟩ := scales S L hL
  obtain ⟨net,start,down,sep,cover⟩ := nets S r (fun i => (pos i).le) base
  have mono : Monotone r := monotone_nat_of_le_succ (fun i => by rw [dbl i]; linarith [pos i])
  obtain ⟨test,count,covers⟩ := charge hb net start down r mono pos sep m n R (by linarith) hn'
  refine ⟨test,count,?_⟩
  intro Y inst f hf
  have edge (i : ℕ) (hi : i ≤ m) (p q : S) (hp : p ∈ net i) (hq : q ∈ net i)
      (hd : dist p q ≤ R*r i) :
      dist p q ≤ dist (f p) (f q) ∧ dist (f p) (f q) ≤ T*dist p q := by
    rcases covers i hi p hp q hq hd with h | h
    · exact hf p q h
    · simpa only [dist_comm q p, dist_comm (f q) (f p)] using hf q p h
  have route (x : S) (i : ℕ) (hi : i ≤ m) : ∃ p ∈ net i,
      dist x p ≤ 2*r i ∧ dist (f x) (f p) ≤ 2*T*r i := by
    induction i with
    | zero =>
      have hr := pos 0
      exact ⟨x,start x, by rw [dist_self]; positivity, by rw [dist_self]; positivity⟩
    | succ i ih =>
      have him : i ≤ m := by omega
      obtain ⟨p,hp,hxp,hfxp⟩ := ih him
      obtain ⟨q,hq,hpq⟩ := cover i p hp
      have short : dist p q ≤ R*r i := calc
        dist p q ≤ r (i+1) := hpq
        _ = 2*r i := dbl i
        _ ≤ R*r i := mul_le_mul_of_nonneg_right hR (pos i).le
      have ht := (edge i him p q hp (down (Nat.le_succ i) hq) short).2.trans
        (mul_le_mul_of_nonneg_left hpq hT0)
      rw [dbl i] at hpq ht
      refine ⟨q,hq,?_,?_⟩ <;> rw [dbl i]
      · linarith only [dist_triangle x p q,hxp,hpq]
      · linarith only [dist_triangle (f x) (f p) (f q),hfxp,ht]
  intro x y
  by_cases he : x = y
  · subst y
    simp
  obtain ⟨i,hi,hl,hu⟩ := levels x y he
  obtain ⟨p,hp,hx,hfx⟩ := route x i hi
  obtain ⟨q,hq,hy,hfy⟩ := route y i hi
  have back := via p q x y
  rw [dist_comm p x, dist_comm q y] at back
  have short : dist p q ≤ R*r i := by dsimp only [R]; linarith only [back,hx,hy,hu]
  obtain ⟨slo,shi⟩ := edge i hi p q hp hq short
  have fback := via (f p) (f q) (f x) (f y)
  rw [dist_comm (f p) (f x), dist_comm (f q) (f y)] at fback
  have tu := mul_le_mul_of_nonneg_left
    (show dist p q ≤ dist x y + 4*r i by linarith only [back,hx,hy]) hT0
  dsimp only [L] at hl
  have h32 : 32*r i ≤ dist x y := by
    nlinarith only [hl, mul_nonneg (sub_nonneg.mpr hT) (pos i).le]
  have budget := mul_le_mul_of_nonneg_left h32 hT0
  constructor
  · linarith only [via x y p q,hx,hy,slo,fback,hfx,hfy,hl]
  · linarith only [via (f x) (f y) (f p) (f q),hfx,hfy,shi,tu,budget]

end SparseTests



end Problem
