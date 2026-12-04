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

namespace AbelianOrbit

variable {G : Type*} [NormedAddCommGroup G]

def Covers (G : Type*) [NormedAddCommGroup G] (b : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : Finset G, C.card ≤ b ∧
    ∀ x : G, ‖x‖ < 2*r → ∃ c ∈ C, ‖x-c‖ < r

def orbitK (b q : ℕ) : ℝ := 1 + 3 * ((q-1 : ℕ) : ℝ) * b

private theorem increment_coeff (q : ℕ) (hq : 0 < q) (hexp : ∀ x : G, q • x = 0)
    (C : Finset G) (f : G → ℕ) (hf : ∀ i ∈ C, f i < q) (c : G) (hc : c ∈ C) :
    ∃ g : G → ℕ, (∀ i ∈ C, g i < q) ∧
      (∑ i ∈ C, g i • i) = (∑ i ∈ C, f i • i) + c := by
  classical
  let m := if f c + 1 = q then 0 else f c + 1
  have hm : m < q := by
    have := hf c hc
    dsimp [m]
    split <;> omega
  have he : m • c = f c • c + c := by
    dsimp [m]
    split
    · rename_i h
      rw [← succ_nsmul, h, hexp, zero_nsmul]
    · exact succ_nsmul _ _
  let g := Function.update f c m
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    by_cases h : i = c
    · simpa [g, h] using hm
    · simpa [g, Function.update_of_ne h] using hf i hi
  · have H : (∑ i ∈ C.erase c, g i • i) = ∑ i ∈ C.erase c, f i • i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [g, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    calc
      _ = (∑ i ∈ C.erase c, g i • i) + g c • c :=
        (Finset.sum_erase_add C _ hc).symm
      _ = (∑ i ∈ C.erase c, f i • i) + (f c • c + c) := by simp [H, g, he]
      _ = _ := by rw [← add_assoc, Finset.sum_erase_add C _ hc]

theorem ball_closure_bound {b q : ℕ} (hcov : Covers G b)
    (hq : 0 < q) (hexp : ∀ x : G, q • x = 0) (r : ℝ) (hr : 0 < r) :
    ∀ x ∈ AddSubgroup.closure {a : G | ‖a‖ < r}, ‖x‖ < orbitK b q * r := by
  classical
  unfold orbitK
  obtain ⟨C₀, hcard₀, cover⟩ := hcov r hr
  let C := C₀.filter (fun c => ‖c‖ < 3*r)
  have hcard : C.card ≤ b := (Finset.card_filter_le ..).trans hcard₀
  have step (a z : G) (ha : ‖a‖ < r) (hz : ‖z‖ < r) :
      ∃ c ∈ C, ∃ w : G, ‖w‖ < r ∧ a+z = c+w := by
    obtain ⟨c, hc, hw⟩ := cover (a+z) ((norm_add_le ..).trans_lt (by linarith))
    have hc' : ‖c‖ < 3*r := by
      have htriangle := norm_add_le (a+z) (-(a+z-c))
      have he : a+z + -(a+z-c) = c := by abel
      rw [he, norm_neg] at htriangle
      linarith [norm_add_le a z]
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, hc'⟩, a+z-c, hw, by abel⟩
  let T : Set G := {t | ∃ f : G → ℕ, (∀ i ∈ C, f i < q) ∧
    ∃ z : G, ‖z‖ < r ∧ t = (∑ i ∈ C, f i • i) + z}
  have T0 : (0 : G) ∈ T := ⟨fun _ => 0, fun _ _ => hq, 0, by simpa using hr, by simp⟩
  have stable (a : G) (ha : ‖a‖ < r) (t : G) (ht : t ∈ T) : a+t ∈ T := by
    obtain ⟨f, hf, z, hz, rfl⟩ := ht
    obtain ⟨c, hc, w, hw, he⟩ := step a z ha hz
    obtain ⟨g, hg, hsum⟩ := increment_coeff q hq hexp C f hf c hc
    refine ⟨g, hg, w, hw, ?_⟩
    rw [hsum]
    calc
      _ = (∑ i ∈ C, f i • i) + (a+z) := by abel
      _ = _ := by rw [he]; abel
  let H : AddSubgroup G := {
    carrier := {a | ∀ t ∈ T, a+t ∈ T ∧ -a+t ∈ T}
    zero_mem' := by intro t ht; simpa using And.intro ht ht
    add_mem' := by
      intro a b ha hb t ht
      exact ⟨by simpa [add_assoc] using (ha _ (hb t ht).1).1,
        by simpa [add_assoc, add_comm, add_left_comm] using (ha _ (hb t ht).2).2⟩
    neg_mem' := by
      intro a ha t ht
      simpa using And.intro (ha t ht).2 (ha t ht).1 }
  have hgen : {a : G | ‖a‖ < r} ⊆ (H : Set G) := by
    intro a ha t ht
    exact ⟨stable a ha t ht, stable (-a) (by simpa using ha) t ht⟩
  have hsub : AddSubgroup.closure {a : G | ‖a‖ < r} ≤ H := sInf_le hgen
  intro x hx
  have hT : x ∈ T := by simpa using ((hsub hx) 0 T0).1
  obtain ⟨f, hf, z, hz, rfl⟩ := hT
  have hn (n : ℕ) (i : G) : ‖n • i‖ ≤ (n : ℝ) * ‖i‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
      exact (norm_add_le ..).trans (add_le_add ih le_rfl)
  have hsum : ‖∑ i ∈ C, f i • i‖ ≤ (b : ℝ) * (((q-1 : ℕ) : ℝ) * (3*r)) := calc
    _ ≤ ∑ i ∈ C, ‖f i • i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ C, (((q-1 : ℕ) : ℝ) * (3*r)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hfi := hf i hi
      have hle : f i ≤ q-1 := by omega
      exact (hn ..).trans (mul_le_mul (by exact_mod_cast hle)
        (Finset.mem_filter.mp hi).2.le (norm_nonneg _) (by positivity))
    _ = (C.card : ℝ) * (((q-1 : ℕ) : ℝ) * (3*r)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  linarith only [norm_add_le (∑ i ∈ C, f i • i) z, hsum, hz]

theorem power_cover {b : ℕ} (hc : Covers G b) (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ C : Finset G, C.card ≤ b^n ∧
      ∀ x : G, ‖x‖ < (2:ℝ)^n*r → ∃ c ∈ C, ‖x-c‖ < r := by
  classical
  induction n with
  | zero =>
    exact ⟨{0}, by simp, fun x hx => ⟨0, by simp, by simpa using hx⟩⟩
  | succ n ih =>
    obtain ⟨A, hA, ha⟩ := ih
    obtain ⟨D, hD, hd⟩ := hc ((2:ℝ)^n*r) (by positivity)
    let T (d : G) := A.image (fun a => d+a)
    refine ⟨D.biUnion T, ?_, ?_⟩
    · calc
        _ ≤ ∑ d ∈ D, (T d).card := Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ D, b^n := Finset.sum_le_sum fun d _ =>
          (Finset.card_image_le : (T d).card ≤ A.card).trans hA
        _ = D.card * b^n := by simp
        _ ≤ b * b^n := Nat.mul_le_mul_right _ hD
        _ = b^(n+1) := by rw [pow_succ, mul_comm]
    · intro x hx
      obtain ⟨d, hdD, hxd⟩ := hd x (by rw [pow_succ] at hx; linarith only [hx])
      obtain ⟨a, haA, hxa⟩ := ha (x-d) hxd
      exact ⟨d+a, Finset.mem_biUnion.mpr ⟨d, hdD, Finset.mem_image.mpr ⟨a, haA, rfl⟩⟩,
        by simpa [sub_sub] using hxa⟩

theorem parent_digits {b : ℕ} (hc : Covers G b) (n : ℕ) (r : ℝ) (hr : 0 < r)
    (H J : AddSubgroup G) (hin : ∀ x : G, ‖x‖ < r → x ∈ H)
    (hout : ∀ x ∈ J, ‖x‖ < (2:ℝ)^n*r) :
    ∃ p : J → Fin (b^n), ∀ x y : J, p x = p y ↔ (x:G)-(y:G) ∈ H := by
  classical
  obtain ⟨C, hC, cover⟩ := power_cover hc n r hr
  let A (x : G) : Set C := {c | x - (c : G) ∈ H}
  have occupied (x : J) : (A x).Nonempty := by
    obtain ⟨c, hc', hxc⟩ := cover x (hout x x.property)
    exact ⟨⟨c,hc'⟩, hin _ hxc⟩
  let pick (s : Set C) : C :=
    if hs : s.Nonempty then hs.choose else (occupied 0).choose
  let p (x : J) := pick (A x)
  have hp (x : J) : (x : G) - (p x : G) ∈ H := by
    have hs := occupied x
    change pick (A x) ∈ A x
    simpa [pick, hs] using hs.choose_spec
  let tag (c : C) : Fin (b^n) :=
    ⟨(Fintype.equivFin C c).val, (Fintype.equivFin C c).isLt.trans_le (by simpa using hC)⟩
  have htag : Function.Injective tag := by
    intro c d h
    apply (Fintype.equivFin C).injective
    apply Fin.ext
    exact congrArg (fun i : Fin (b^n) => i.val) h
  refine ⟨fun x => tag (p x), fun x y => ⟨?_, ?_⟩⟩
  · intro he
    have hx := hp x
    rw [htag he] at hx
    convert H.sub_mem hx (hp y) using 1 <;> abel
  · intro hxy
    apply congrArg tag
    apply congrArg pick
    ext c
    change (x:G) - (c : G) ∈ H ↔ (y:G) - (c : G) ∈ H
    constructor
    · intro h
      convert H.sub_mem h hxy using 1 <;> abel
    · intro h
      convert H.add_mem hxy h using 1 <;> abel

def ChartAt (H : AddSubgroup G) (E : Type*) [NormedAddCommGroup E] (r K : ℝ) : Prop :=
  ∃ f : H → E, ∀ x y : H,
    ‖(x : G) - (y : G)‖ ≤ 2*K*‖f x-f y‖ ∧
    ‖f x-f y‖ ≤ 4*‖(x : G) - (y : G)‖ ∧ ‖f x-f y‖ ≤ r

theorem simplex_tags (k : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ v : Fin k → EuclideanSpace ℝ (Fin k),
      ∀ i j, i ≠ j → ‖v i-v j‖ = 3*r := by
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  refine ⟨fun i => (3*r / Real.sqrt 2) • e i, ?_⟩
  intro i j hij
  have hi : ‖e i‖ = 1 := e.orthonormal.1 i
  have hj : ‖e j‖ = 1 := e.orthonormal.1 j
  have ho : inner ℝ (e i) (e j) = 0 := e.orthonormal.2 hij
  have hs : ‖e i-e j‖^2 = 2 := by
    rw [norm_sub_sq_real, hi, hj, ho]
    norm_num
  have hlen : ‖e i-e j‖ = Real.sqrt 2 := by
    rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 3*r / Real.sqrt 2), hlen]
  exact div_mul_cancel₀ _ (by positivity)

theorem enlarge {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (H J : AddSubgroup G) {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hin : ∀ x : G, ‖x‖ < r → x ∈ H)
    (hout : ∀ x ∈ J, ‖x‖ ≤ K*(4*r))
    (p : J → Fin k) (hp : ∀ x y : J, p x = p y ↔ (x:G)-(y:G) ∈ H)
    (v : Fin k → E) (hv : ∀ i j, i ≠ j → ‖v i-v j‖ = 3*r)
    (prev : ChartAt H E r K) : ChartAt J E (4*r) K := by
  classical
  obtain ⟨f,hf⟩ := prev
  let rep (i : Fin k) : J := if h : ∃ x : J, p x = i then h.choose else 0
  have tag (x : J) : p (rep (p x)) = p x := by
    have h : ∃ y : J, p y = p x := ⟨x,rfl⟩
    simpa only [rep, dif_pos h] using h.choose_spec
  let loc (x : J) : H := ⟨(x:G) - (rep (p x) : G), (hp x _).mp (tag x).symm⟩
  refine ⟨fun x => v (p x) + f (loc x), ?_⟩
  intro x y
  have he : v (p x) + f (loc x) - (v (p y) + f (loc y)) =
      (v (p x) - v (p y)) + (f (loc x) - f (loc y)) := by abel
  rw [he]
  obtain ⟨lo,up,diam⟩ := hf (loc x) (loc y)
  by_cases h : p x = p y
  · rw [h, sub_self, zero_add]
    have hsub : (loc x : G) - (loc y : G) = (x:G) - (y:G) := by
      change ((x:G) - (rep (p x) : G)) - ((y:G) - (rep (p y) : G)) = _
      rw [h]
      abel
    rw [hsub] at lo up
    exact ⟨lo, up, by linarith only [diam,hr]⟩
  · have hd : r ≤ ‖(x:G)-(y:G)‖ :=
      le_of_not_gt fun hlt => h ((hp x y).mpr (hin _ hlt))
    let a := v (p x) - v (p y)
    let z := f (loc x) - f (loc y)
    have hl : ‖a‖ ≤ ‖a+z‖+‖z‖ := by simpa using norm_sub_le (a+z) z
    have hu := norm_add_le a z
    have hz : ‖z‖ ≤ r := diam
    have ha : ‖a‖ = 3*r := hv _ _ h
    have low : 2*r ≤ ‖a+z‖ := by linarith only [hl,hz,ha]
    have high : ‖a+z‖ ≤ 4*r := by linarith only [hu,hz,ha]
    have hg := hout _ (J.sub_mem x.property y.property)
    change ‖(x:G)-(y:G)‖ ≤ 2*K*‖a+z‖ ∧ ‖a+z‖ ≤ 4*‖(x:G)-(y:G)‖ ∧ ‖a+z‖ ≤ 4*r
    exact ⟨by linarith only [hg, mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 2*K)],
      by linarith only [hd,high], high⟩

theorem finite_norm_window [Finite G] :
    ∃ t M : ℝ, 0 < t ∧ (∀ x : G, ‖x‖ < t → x = 0) ∧ ∀ x : G, ‖x‖ ≤ M := by
  classical
  letI := Fintype.ofFinite G
  have aux (A : Finset G) : ∃ t M : ℝ, 0 < t ∧
      (∀ x ∈ A, ‖x‖ < t → x = 0) ∧ ∀ x ∈ A, ‖x‖ ≤ M := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1,0,by norm_num,by simp,by simp⟩
    | insert x A hx ih =>
      obtain ⟨t,M,ht,hs,hb⟩ := ih
      let w : ℝ := if x = 0 then 1 else ‖x‖
      have hw : 0 < w := by by_cases h : x=0 <;> simp [w,h,norm_pos_iff]
      refine ⟨min t w, max M ‖x‖, lt_min ht hw, ?_, ?_⟩
      · intro y hy hy'
        rcases Finset.mem_insert.mp hy with he | hy
        · subst y
          by_contra hn
          have hxw := hy'.trans_le (min_le_right t w)
          simpa [w,hn] using hxw
        · exact hs _ hy (hy'.trans_le (min_le_left ..))
      · intro y hy
        rcases Finset.mem_insert.mp hy with he | hy
        · subst y
          exact le_max_right ..
        · exact (hb _ hy).trans (le_max_left ..)
  obtain ⟨t,M,ht,hs,hb⟩ := aux Finset.univ
  exact ⟨t,M,ht,fun x => hs x (Finset.mem_univ _),fun x => hb x (Finset.mem_univ _)⟩

theorem chart_from_filtration [Finite G] (k : ℕ) (K : ℝ) (hK : 0 < K)
    (H : ℝ → AddSubgroup G)
    (hin : ∀ r : ℝ, 0 < r → ∀ x : G, ‖x‖ < r → x ∈ H r)
    (hout : ∀ r : ℝ, 0 < r → ∀ x ∈ H r, ‖x‖ < K*r)
    (digits : ∀ r : ℝ, 0 < r → ∃ p : H (4*r) → Fin k,
      ∀ x y : H (4*r), p x = p y ↔ (x:G)-(y:G) ∈ H r) :
    ∃ f : G → EuclideanSpace ℝ (Fin k), ∀ x y : G,
      ‖x-y‖ ≤ 2*K*‖f x-f y‖ ∧ ‖f x-f y‖ ≤ 4*‖x-y‖ := by
  obtain ⟨t,M,ht,hs,hb⟩ := finite_norm_window (G := G)
  let r := t / K
  have hr : 0 < r := div_pos ht hK
  have hKr : K*r = t := by dsimp [r]; field_simp
  have base (x : H r) : (x:G) = 0 := hs _ (by simpa only [hKr] using hout r hr x x.property)
  have charts (n : ℕ) : ChartAt (H ((4:ℝ)^n*r)) (EuclideanSpace ℝ (Fin k)) ((4:ℝ)^n*r) K := by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      refine ⟨fun _ => 0, ?_⟩
      intro x y
      simp [base x, base y, hr.le]
    | succ n ih =>
      let s := (4:ℝ)^n*r
      have hs' : 0 < s := by dsimp [s]; positivity
      have he : (4:ℝ)^(n+1)*r = 4*s := by rw [pow_succ]; dsimp [s]; ring
      rw [he]
      obtain ⟨p,hp⟩ := digits s hs'
      obtain ⟨v,hv⟩ := simplex_tags k s hs'
      exact enlarge (H s) (H (4*s)) hs' hK.le (hin s hs')
        (fun x hx => (hout (4*s) (by positivity) x hx).le) p hp v hv ih
  obtain ⟨n,hn⟩ : ∃ n : ℕ, M/r < (4:ℝ)^n := pow_unbounded_of_one_lt _ (by norm_num)
  have hall (x : G) : x ∈ H ((4:ℝ)^n*r) :=
    hin _ (by positivity) x ((hb x).trans_lt ((div_lt_iff₀ hr).mp hn))
  obtain ⟨f,hf⟩ := charts n
  refine ⟨fun x => f ⟨x,hall x⟩, fun x y => ?_⟩
  obtain ⟨lo,up,_⟩ := hf ⟨x,hall x⟩ ⟨y,hall y⟩
  exact ⟨lo,up⟩

theorem finite_group_chart [Finite G] {b q n : ℕ} (hc : Covers G b)
    (hq : 0 < q) (hexp : ∀ x : G, q • x = 0) (hn : 4 * orbitK b q ≤ (2:ℝ)^n) :
    ∃ f : G → EuclideanSpace ℝ (Fin (b^n)), ∀ x y : G,
      ‖x-y‖ ≤ 2 * orbitK b q * ‖f x-f y‖ ∧ ‖f x-f y‖ ≤ 4*‖x-y‖ := by
  let H (r : ℝ) : AddSubgroup G := AddSubgroup.closure {a : G | ‖a‖ < r}
  have hin (r : ℝ) (_ : 0 < r) (x : G) (hx : ‖x‖ < r) : x ∈ H r :=
    AddSubgroup.subset_closure hx
  have hout (r : ℝ) (hr : 0 < r) (x : G) (hx : x ∈ H r) : ‖x‖ < orbitK b q * r :=
    ball_closure_bound hc hq hexp r hr x hx
  apply chart_from_filtration (b^n) (orbitK b q) (by unfold orbitK; positivity) H hin hout
  intro r hr
  apply parent_digits hc n r hr (H r) (H (4*r)) (hin r hr)
  intro x hx
  calc
    ‖x‖ < orbitK b q * (4*r) := hout _ (by positivity) x hx
    _ = (4 * orbitK b q) * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hr.le

theorem finite_orbit_embedding [Finite G] {S : Set RealL2} {b q n : ℕ}
    (hd : DoublingAtMost S b) (e : G ≃ S)
    (he : ∀ x y : G, dist (e x) (e y) = dist x y)
    (hq : 0 < q) (hexp : ∀ x : G, q • x = 0) (hn : 4 * orbitK b q ≤ (2:ℝ)^n) :
    AdmitsBiLipschitzEmbedding S (b^n) := by
  classical
  have hc : Covers G b := by
    intro r hr
    obtain ⟨C,hC,hcover⟩ := hd (e 0) (2*r) (by positivity)
    refine ⟨C.image e.symm, Finset.card_image_le.trans hC, ?_⟩
    intro x hx
    obtain ⟨c,hc',hxc⟩ := hcover (e x) (by simpa only [he, dist_zero_right] using hx)
    refine ⟨e.symm c, Finset.mem_image.mpr ⟨c,hc',rfl⟩, ?_⟩
    have hx' : ‖x-e.symm c‖ = dist (e x) c := by
      simpa only [Equiv.apply_symm_apply, dist_eq_norm] using (he x (e.symm c)).symm
    rw [hx']
    linarith only [hxc]
  obtain ⟨f,hf⟩ := finite_group_chart hc hq hexp hn
  let K := orbitK b q
  have hK1 : 1 ≤ K := by
    dsimp [K,orbitK]
    exact le_add_of_nonneg_right (by positivity)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  refine ⟨fun x => f (e.symm x), 1/(2*K), by positivity, 8*K, by linarith, ?_⟩
  intro x y
  obtain ⟨lo,up⟩ := hf (e.symm x) (e.symm y)
  have hxy : dist x y = ‖e.symm x - e.symm y‖ := by
    simpa only [Equiv.apply_symm_apply, dist_eq_norm] using he (e.symm x) (e.symm y)
  have hscale : 8*K*(1/(2*K)) = 4 := by field_simp [ne_of_gt hK] <;> ring
  rw [hxy, hscale, dist_eq_norm]
  constructor
  · change ‖e.symm x - e.symm y‖ ≤ 2*K*‖f (e.symm x)-f (e.symm y)‖ at lo
    calc
      _ = ‖e.symm x - e.symm y‖ / (2*K) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity : 0 < 2*K)).mpr (by linarith only [lo])
  · exact up

end AbelianOrbit



end Problem
