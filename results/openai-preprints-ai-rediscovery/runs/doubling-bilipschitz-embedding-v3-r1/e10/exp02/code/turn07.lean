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

namespace PlanarSquared.Full

def Cell {X : Type*} (p q : X → ℝ) (a b h : ℝ) (x : X) : Prop :=
  a ≤ p x ∧ p x < a+h ∧ b ≤ q x ∧ q x < b+h

theorem row_has_gap {X : Type*} [PseudoMetricSpace X]
    (p q : X → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (lo : ∀ x y, dist x y ≤ (p x-p y)^2 + (q x-q y)^2)
    (hi : ∀ x y, (p x-p y)^2 + (q x-q y)^2 ≤ L * dist x y)
    (n : ℕ) (hn : 5*L+2 ≤ (n : ℝ)) (a b h : ℝ) (hh : 0 < h) :
    ∃ i : Fin (n+1), ¬ ∃ x, Cell p q (a+(i.val : ℝ)*h) b h x := by
  classical
  by_contra H
  have filled (i : Fin (n+1)) : ∃ x, Cell p q (a+(i.val : ℝ)*h) b h x := by
    by_contra hi'
    exact H ⟨i, hi'⟩
  choose v hv using filled
  let w (i : ℕ) := v ⟨min i n, by omega⟩
  have loc (i : ℕ) (hi' : i ≤ n) : Cell p q (a+(i : ℝ)*h) b h (w i) := by
    simpa [w, min_eq_left hi'] using hv ⟨min i n, by omega⟩
  have cap {t B : ℝ} (ht : -B ≤ t) (ht' : t ≤ B) : t^2 ≤ B^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ B+t by linarith only [ht])]
  have step (i : ℕ) (hi' : i < n) : dist (w (i+1)) (w i) ≤ 5*h^2 := by
    obtain ⟨A,B,C,D⟩ := loc i hi'.le
    obtain ⟨E,F,G,J⟩ := loc (i+1) hi'
    push_cast at E F
    have U := cap (t := p (w (i+1))-p (w i)) (B := 2*h)
      (by linarith only [B,E,hh]) (by linarith only [A,F])
    have V := cap (t := q (w (i+1))-q (w i)) (B := h)
      (by linarith only [D,G]) (by linarith only [C,J])
    linarith only [lo (w (i+1)) (w i), U, V]
  have walk (j : ℕ) (hj : j ≤ n) : dist (w j) (w 0) ≤ (j : ℝ)*(5*h^2) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have T := dist_triangle (w (j+1)) (w j) (w 0)
      have I := ih (by omega)
      have S := step j (by omega)
      push_cast
      linarith only [T,I,S]
  obtain ⟨_,B,_,_⟩ := loc 0 (Nat.zero_le n)
  obtain ⟨E,_,_,_⟩ := loc n le_rfl
  simp only [Nat.cast_zero, zero_mul, add_zero] at B
  have Hx : ((n : ℝ)-1)*h ≤ p (w n)-p (w 0) := by linarith only [B,E]
  have H0 : 0 ≤ ((n : ℝ)-1)*h := mul_nonneg (by linarith only [hn,hL]) hh.le
  have lb := pow_le_pow_left₀ H0 Hx 2
  have ub := (hi (w n) (w 0)).trans (mul_le_mul_of_nonneg_left (walk n le_rfl) hL)
  have both : ((n : ℝ)-1)^2*h^2 ≤ (5*L*(n : ℝ))*h^2 := by
    nlinarith only [lb,ub,sq_nonneg (q (w n)-q (w 0))]
  have strict : 5*L*(n : ℝ) < ((n : ℝ)-1)^2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sub_nonneg.mpr hn)]
  exact (not_lt_of_ge both) (mul_lt_mul_of_pos_right strict (by positivity))

private theorem slab {a h x : ℝ} (m : ℕ) (hl : a ≤ x) (hu : x < a + (m : ℝ)*h) :
    ∃ i : Fin m, a + (i.val : ℝ)*h ≤ x ∧ x < a + (i.val : ℝ)*h + h := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hu
    exact False.elim ((not_lt_of_ge hl) hu)
  | succ m ih =>
    by_cases H : x < a + (m : ℝ)*h
    · obtain ⟨i, hi, hi'⟩ := ih H
      exact ⟨i.castSucc, hi, hi'⟩
    · refine ⟨Fin.last m, le_of_not_gt H, ?_⟩
      change x < a + (m : ℝ)*h + h
      push_cast at hu
      linarith only [hu]

theorem grid_packing {X ι : Type*} [PseudoMetricSpace X]
    (p q : X → ℝ)
    (lo : ∀ x y, dist x y ≤ (p x-p y)^2 + (q x-q y)^2)
    (m : ℕ) (hm : 0 < m)
    (gap : ∀ a b h : ℝ, 0 < h →
      ∃ j : Fin m, ¬ ∃ x, Cell p q (a+(j.val : ℝ)*h) b h x)
    (w : ι → X) (h : ℝ) (hh : 0 < h)
    (t : ℕ) (a b : ℝ) (A : Finset ι)
    (loc : ∀ i ∈ A, Cell p q a b ((m : ℝ)^t*h) (w i))
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2*h^2 < dist (w i) (w j)) :
    A.card ≤ (m*m-1)^t := by
  classical
  induction t generalizing a b A with
  | zero =>
    simp only [pow_zero, one_mul] at loc
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    obtain ⟨P,Q,R,T⟩ := loc i hi
    obtain ⟨P',Q',R',T'⟩ := loc j hj
    have coord {u v c : ℝ} (hu : c ≤ u) (hu' : u < c+h)
        (hv : c ≤ v) (hv' : v < c+h) : (u-v)^2 ≤ h^2 := by
      have H : 0 ≤ (h-(u-v))*(h+(u-v)) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [H]
    linarith only [sep i hi j hj hij, lo (w i) (w j),
      coord P Q P' Q', coord R T R' T']
  | succ t ih =>
    let s := (m : ℝ)^t*h
    have hs : 0 < s := by dsimp [s]; positivity
    have H : (m : ℝ)^(t+1)*h = (m : ℝ)*s := by dsimp [s]; rw [pow_succ]; ring
    let x0 (j : Fin m) := a + (j.val : ℝ)*s
    let y0 (j : Fin m) := b + (j.val : ℝ)*s
    obtain ⟨j, hgap⟩ := gap a b s hs
    let z : Fin m := ⟨0, hm⟩
    let C : Finset (Fin m × Fin m) := Finset.univ.erase (j,z)
    let B (c : Fin m × Fin m) := A.filter
      (fun i => Cell p q (x0 c.1) (y0 c.2) s (w i))
    have cnt : C.card = m*m-1 := by simp [C, Finset.card_erase_of_mem]
    have sub : A ⊆ C.biUnion B := by
      intro i hi
      have hl := loc i hi
      rw [H] at hl
      obtain ⟨P,Q,R,T⟩ := hl
      obtain ⟨u, hu, hu'⟩ := slab m P Q
      obtain ⟨v, hv, hv'⟩ := slab m R T
      have hne : (u,v) ≠ (j,z) := by
        intro he
        have e₁ : u = j := congrArg Prod.fst he
        have e₂ : v = z := congrArg Prod.snd he
        subst u
        subst v
        exact hgap ⟨w i, hu, hu', by simpa [z] using hv, by simpa [z] using hv'⟩
      exact Finset.mem_biUnion.mpr ⟨(u,v),
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨hi, hu, hu', hv, hv'⟩⟩
    have hc (c : Fin m × Fin m) : (B c).card ≤ (m*m-1)^t :=
      ih (x0 c.1) (y0 c.2) (B c) (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i hi j hj hne => sep i (Finset.mem_filter.mp hi).1
          j (Finset.mem_filter.mp hj).1 hne)
    calc
      A.card ≤ (C.biUnion B).card := Finset.card_le_card sub
      _ ≤ ∑ c ∈ C, (B c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, (m*m-1)^t := Finset.sum_le_sum (fun c _ => hc c)
      _ = (m*m-1)^(t+1) := by simp [cnt, pow_succ, Nat.mul_comm]

private theorem first_passage {X : Type*} [PseudoMetricSpace X] (w : ℕ → X)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (n : ℕ)
    (step : ∀ i < n, dist (w (i+1)) (w i) ≤ r)
    (reach : s ≤ dist (w n) (w 0)) :
    ∃ x : X, s ≤ dist x (w 0) ∧ dist x (w 0) ≤ s+r := by
  induction n with
  | zero => exact ⟨w 0, reach, by simpa using add_nonneg hs hr⟩
  | succ n ih =>
    by_cases H : s ≤ dist (w n) (w 0)
    · exact ih (fun i hi => step i (Nat.lt_succ_of_lt hi)) H
    · refine ⟨w (n+1), reach, ?_⟩
      linarith only [lt_of_not_ge H, dist_triangle (w (n+1)) (w n) (w 0),
        step n (Nat.lt_succ_self n)]

private theorem coord_bound {s z : ℝ} (hs : 0 < s) (hz : 4*z^2 < s^2) :
    -(s/2) < z ∧ z < s/2 := by
  constructor
  · by_contra! hn
    have T := pow_le_pow_left₀ (by positivity : 0 ≤ s/2)
      (show s/2 ≤ -z by linarith only [hn]) 2
    nlinarith only [T,hz]
  · by_contra! hn
    have T := pow_le_pow_left₀ (by positivity : 0 ≤ s/2) hn 2
    nlinarith only [T,hz]

theorem chain_barrier {X : Type*} [PseudoMetricSpace X]
    (p q : X → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (lo : ∀ x y, dist x y ≤ (p x-p y)^2 + (q x-q y)^2)
    (hi : ∀ x y, (p x-p y)^2 + (q x-q y)^2 ≤ L * dist x y)
    (m : ℕ) (hm : 0 < m)
    (gap : ∀ a b h : ℝ, 0 < h →
      ∃ j : Fin m, ¬ ∃ x, Cell p q (a+(j.val : ℝ)*h) b h x)
    (t K : ℕ) (hK : K = (m*m-1)^t)
    (fit : 4*L*(4*(K : ℝ)+1) < ((m : ℝ)^t)^2)
    (w : ℕ → X) (h : ℝ) (hh : 0 < h) (n : ℕ)
    (step : ∀ i < n, dist (w (i+1)) (w i) ≤ h^2) :
    dist (w n) (w 0) < 4*(K : ℝ)*h^2 := by
  classical
  by_contra! H
  have hit (j : Fin (K+1)) : ∃ x : X,
      4*(j.val : ℝ)*h^2 ≤ dist x (w 0) ∧
        dist x (w 0) ≤ 4*(j.val : ℝ)*h^2 + h^2 := by
    have hj : (j.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    apply first_passage w (sq_nonneg h) (by positivity) n step
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg h)) H
  choose v lb ub using hit
  let s := (m : ℝ)^t*h
  have hs : 0 < s := by dsimp [s]; positivity
  have box (j : Fin (K+1)) : Cell p q (p (w 0)-s/2) (q (w 0)-s/2) s (v j) := by
    have hj : (j.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have D : dist (v j) (w 0) ≤ (4*(K : ℝ)+1)*h^2 := by
      have T := mul_le_mul_of_nonneg_right hj (sq_nonneg h)
      linarith only [T, ub j]
    have E := (hi (v j) (w 0)).trans (mul_le_mul_of_nonneg_left D hL)
    have F := mul_lt_mul_of_pos_right fit (sq_pos_of_pos hh)
    have P := coord_bound (z := p (v j)-p (w 0)) hs (by
      dsimp [s]; nlinarith only [F,E,sq_nonneg (q (v j)-q (w 0))])
    have Q := coord_bound (z := q (v j)-q (w 0)) hs (by
      dsimp [s]; nlinarith only [F,E,sq_nonneg (p (v j)-p (w 0))])
    exact ⟨by linarith only [P.1], by linarith only [P.2],
      by linarith only [Q.1], by linarith only [Q.2]⟩
  have forward (i j : Fin (K+1)) (hij : i < j) : 2*h^2 < dist (v i) (v j) := by
    have hij' : (i.val : ℝ)+1 ≤ j.val := by
      exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have T := mul_le_mul_of_nonneg_right hij' (sq_nonneg h)
    have U := dist_triangle (v j) (v i) (w 0)
    rw [dist_comm (v j) (v i)] at U
    nlinarith only [T, U, ub i, lb j, sq_pos_of_pos hh]
  have pack := grid_packing p q lo m hm gap v h hh t _ _ Finset.univ
    (fun j _ => box j) (fun i _ j _ hij => by
      rcases lt_or_gt_of_ne hij with h' | h'
      · exact forward i j h'
      · rw [dist_comm]; exact forward j i h')
  simpa [← hK] using pack

private theorem scale_surplus (m : ℕ) (hm : 2 ≤ m) (M : ℝ) :
    ∃ t K : ℕ, K = (m*m-1)^t ∧ 1 ≤ K ∧ M*(K : ℝ) < ((m : ℝ)^t)^2 := by
  let b := m*m-1
  have large : 1 < m*m := lt_of_lt_of_le (by decide : 1 < 2*2) (Nat.mul_le_mul hm hm)
  have hb : 0 < b := by dsimp [b]; omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have he : (b : ℝ)+1 = (m : ℝ)^2 := by
    rw [sq]
    exact_mod_cast (show b+1 = m*m by dsimp [b]; omega)
  have base : 1 < (m : ℝ)^2 / (b : ℝ) :=
    (lt_div_iff₀ hb').mpr (by linarith only [he])
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt M base
  rw [div_pow] at ht
  have H := (lt_div_iff₀ (pow_pos hb' t)).mp ht
  refine ⟨t, b^t, rfl, pow_pos hb t, ?_⟩
  simpa only [Nat.cast_pow, ← pow_mul, Nat.mul_comm 2 t] using H

def chainClasses (X : Type*) [PseudoMetricSpace X] (r : ℝ) : Setoid X where
  r x y := Relation.ReflTransGen (fun u v : X => dist v u ≤ r) x y ∧
    Relation.ReflTransGen (fun u v : X => dist v u ≤ r) y x
  iseqv := ⟨fun _ => ⟨.refl, .refl⟩, fun h => ⟨h.2,h.1⟩,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

private theorem chainClasses_near {X : Type*} [PseudoMetricSpace X] (r : ℝ)
    (x y : X) (H : dist x y ≤ r) : (chainClasses X r).r x y :=
  ⟨.single (by rwa [dist_comm y x]), .single H⟩

private theorem chain_rep {X : Type*} [PseudoMetricSpace X] {r : ℝ} {x y : X}
    (H : Relation.ReflTransGen (fun u v : X => dist v u ≤ r) x y) :
    ∃ (n : ℕ) (w : ℕ → X), w 0 = x ∧ w n = y ∧
      ∀ i < n, dist (w (i+1)) (w i) ≤ r := by
  induction H with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, by simp⟩
  | @tail y z _ hz ih =>
    obtain ⟨n,w,h0,hn,step⟩ := ih
    refine ⟨n+1, fun i => if i ≤ n then w i else z, by simp [h0], by simp, ?_⟩
    intro i hi
    by_cases hj : i < n
    · simpa only [if_pos (show i+1 ≤ n from hj), if_pos hj.le] using step i hj
    · have he : i = n := by omega
      subst i
      simpa [hn] using hz

theorem planar_scale_parameters {X : Type*} [PseudoMetricSpace X]
    (p q : X → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (lo : ∀ x y, dist x y ≤ (p x-p y)^2 + (q x-q y)^2)
    (hi : ∀ x y, (p x-p y)^2 + (q x-q y)^2 ≤ L * dist x y) :
    ∃ (C B : ℝ) (N : ℕ), 0 < C ∧ 1 < B ∧ 2*(N : ℝ) ≤ B ∧
      (∀ r > 0, ∀ x y, (chainClasses X r).r x y → dist x y ≤ C*r) ∧
      (∀ r > 0, ∀ k : ℕ, ∀ v : Fin k → X,
        (∀ i j, dist (v i) (v j) ≤ C*(B*r)) →
        (∀ i j, i ≠ j → r < dist (v i) (v j)) → k ≤ N) := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_ge (5*L+2)
  let m := n+2+1
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hm0 : 0 < m := by omega
  have hn' : 5*L+2 ≤ ((n+2 : ℕ) : ℝ) := by push_cast; linarith only [hn]
  have gap := row_has_gap p q L hL lo hi (n+2) hn'
  obtain ⟨t,K,hK,hK1,fit⟩ := scale_surplus m hm (20*L)
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have fit' : 4*L*(4*(K : ℝ)+1) < ((m : ℝ)^t)^2 := by
    nlinarith only [fit, mul_nonneg hL (sub_nonneg.mpr hk)]
  let C := 4*(K : ℝ)
  have hC : 0 < C := by dsimp [C]; linarith only [hk]
  obtain ⟨u,N,hN,hN1,wide⟩ := scale_surplus m hm (16*L*C)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  let B := 2*(N : ℝ)
  refine ⟨C,B,N,hC,by dsimp [B]; linarith only [hN'],le_rfl,?_,?_⟩
  · intro r hr x y he
    obtain ⟨l,w,h0,hl,steps⟩ := chain_rep he.1
    have hs := Real.sq_sqrt hr.le
    have H := chain_barrier p q L hL lo hi m hm0 gap t K hK fit'
      w (Real.sqrt r) (Real.sqrt_pos.mpr hr) l
      (fun i hi' => by rw [hs]; exact steps i hi')
    rw [hs,hl,h0,dist_comm y x] at H
    exact H.le
  · intro r hr k v hd sep
    by_cases hk0 : k = 0
    · simp [hk0]
    let o := v ⟨0,Nat.pos_of_ne_zero hk0⟩
    let h := Real.sqrt (r/2)
    have hh : 0 < h := Real.sqrt_pos.mpr (by positivity)
    have hh2 : h^2 = r/2 := Real.sq_sqrt (by positivity)
    let s := (m : ℝ)^u*h
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    have hs : 0 < s := by dsimp [s]; positivity
    have width : 4*L*(C*(B*r)) < s^2 := by
      have W := mul_lt_mul_of_pos_right wide hr
      dsimp [s,B]
      rw [mul_pow, hh2]
      nlinarith only [W]
    have box (i : Fin k) : Cell p q (p o-s/2) (q o-s/2) s (v i) := by
      have E := (hi (v i) o).trans (mul_le_mul_of_nonneg_left (hd i ⟨0,_⟩) hL)
      have P := coord_bound (z := p (v i)-p o) hs (by
        nlinarith only [E,width,sq_nonneg (q (v i)-q o)])
      have Q := coord_bound (z := q (v i)-q o) hs (by
        nlinarith only [E,width,sq_nonneg (p (v i)-p o)])
      exact ⟨by linarith only [P.1], by linarith only [P.2],
        by linarith only [Q.1], by linarith only [Q.2]⟩
    have pack := grid_packing p q lo m hm0 gap v h hh u (p o-s/2) (q o-s/2)
      Finset.univ (fun i _ => box i) (fun i _ j _ hij => by
        rw [hh2]; linarith only [sep i j hij])
    simpa only [Finset.card_univ, Fintype.card_fin, ← hN] using pack

theorem scalar_chart_at_scale {X : Type*} [MetricSpace X]
    (E : ℝ → Setoid X) (C B : ℝ) (N : ℕ)
    (hC : 0 < C) (hB : 0 < B) (room : 2*(N : ℝ) ≤ B)
    (near : ∀ r > 0, ∀ x y, dist x y ≤ r → (E r).r x y)
    (diam : ∀ r > 0, ∀ x y, (E r).r x y → dist x y ≤ C*r)
    (pack : ∀ r > 0, ∀ k : ℕ, ∀ v : Fin k → X,
      (∀ i j, dist (v i) (v j) ≤ C*(B*r)) →
      (∀ i j, i ≠ j → r < dist (v i) (v j)) → k ≤ N)
    (s : ℝ) (hs : 0 < s) (n : ℕ) (A : Finset X)
    (tiny : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → C*s < dist x y)
    (size : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ C*(B^n*s)) :
    ∃ f : X → ℝ,
      (∀ x ∈ A, 0 ≤ f x ∧ f x ≤ B^n*s) ∧
      ∀ x ∈ A, ∀ y ∈ A,
        dist x y ≤ C*B*|f x-f y| ∧ |f x-f y| ≤ B*dist x y := by
  classical
  induction n generalizing A with
  | zero =>
    simp only [pow_zero, one_mul] at size ⊢
    refine ⟨fun _ => 0, fun _ _ => ⟨le_rfl, hs.le⟩, ?_⟩
    intro x hx y hy
    have e : x = y := by
      by_contra hn
      exact (not_lt_of_ge (size x hx y hy)) (tiny x hx y hy hn)
    simp [e]
  | succ n ih =>
    let r := B^n*s
    have hr : 0 < r := by dsimp [r]; positivity
    have scale : B^(n+1)*s = B*r := by dsimp [r]; rw [pow_succ]; ring
    rw [scale] at size ⊢
    let Q := Quotient (E r)
    let c : X → Q := fun x => Quotient.mk (E r) x
    let I := A.image c
    let label := Fintype.equivFin I
    have get (i : I) : ∃ x ∈ A, c x = i.val := Finset.mem_image.mp i.property
    choose v hv hcv using get
    have neq (i j : I) (hn : i ≠ j) : r < dist (v i) (v j) := by
      by_contra! h
      have eqc : c (v i) = c (v j) := Quotient.sound (near r hr _ _ h)
      exact hn (Subtype.ext ((hcv i).symm.trans (eqc.trans (hcv j))))
    have card : Fintype.card I ≤ N := by
      apply pack r hr _ (fun j => v (label.symm j))
      · intro i j
        exact size _ (hv _) _ (hv _)
      · intro i j h
        exact neq _ _ (fun e => h (label.symm.injective e))
    let part (i : I) := A.filter (fun x => c x = i.val)
    have sub (i : I) {x : X} (hx : x ∈ part i) : x ∈ A := (Finset.mem_filter.mp hx).1
    have localSize (i : I) : ∀ x ∈ part i, ∀ y ∈ part i, dist x y ≤ C*(B^n*s) := by
      intro x hx y hy
      apply diam r hr
      have H : c x = c y :=
        (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      exact Quotient.exact H
    have localChart (i : I) := ih (part i)
      (fun x hx y hy => tiny x (sub i hx) y (sub i hy)) (localSize i)
    choose g bounds lip using localChart
    let idx (x : X) (hx : x ∈ A) : I := ⟨c x, Finset.mem_image_of_mem c hx⟩
    have mem (x : X) (hx : x ∈ A) : x ∈ part (idx x hx) :=
      Finset.mem_filter.mpr ⟨hx, rfl⟩
    let off (i : I) := 2*((label i).val : ℝ)*r
    let f (x : X) := if hx : x ∈ A then off (idx x hx) + g (idx x hx) x else 0
    have val (x : X) (hx : x ∈ A) : f x = off (idx x hx) + g (idx x hx) x := by
      simp only [f, dif_pos hx]
    have rangeF (x : X) (hx : x ∈ A) : 0 ≤ f x ∧ f x ≤ B*r := by
      let i := idx x hx
      obtain ⟨l,u⟩ := bounds i x (mem x hx)
      have ilt : (label i).val + 1 ≤ N := (label i).isLt.trans_le card
      have ir : ((label i).val : ℝ)+1 ≤ N := by exact_mod_cast ilt
      have T := mul_le_mul_of_nonneg_right ir hr.le
      have U := mul_le_mul_of_nonneg_right room hr.le
      rw [val x hx]
      change 0 ≤ 2*((label i).val : ℝ)*r + g i x ∧
        2*((label i).val : ℝ)*r + g i x ≤ B*r
      change g i x ≤ r at u
      constructor
      · positivity
      · linarith only [T,U,u,hr]
    refine ⟨f, rangeF, ?_⟩
    intro x hx y hy
    let i := idx x hx
    let j := idx y hy
    have vx : f x = off i + g i x := val x hx
    have vy : f y = off j + g j y := val y hy
    by_cases eq : i = j
    · have hmy : y ∈ part i := eq.symm ▸ mem y hy
      rw [vx, vy, ← eq, add_sub_add_left_eq_sub]
      exact lip i x (mem x hx) y hmy
    have sep : r < dist x y := by
      by_contra! hn
      exact eq (Subtype.ext (Quotient.sound (near r hr _ _ hn)))
    have spread (i j : I) (x y : X) (hx : x ∈ part i) (hy : y ∈ part j)
        (lt : label i < label j) : r ≤ (off j + g j y) - (off i + g i x) := by
      have H : ((label i).val : ℝ)+1 ≤ (label j).val := by
        exact_mod_cast (show (label i).val+1 ≤ (label j).val from lt)
      have T := mul_le_mul_of_nonneg_right H hr.le
      have U : g i x ≤ r := (bounds i x hx).2
      have V := (bounds j y hy).1
      dsimp [off]
      linarith only [T,U,V]
    have lower : r ≤ |f x-f y| := by
      rcases lt_or_gt_of_ne (fun he => eq (label.injective he)) with H | H
      · have T := spread i j x y (mem x hx) (mem y hy) H
        rw [vx,vy]
        linarith only [T, neg_abs_le ((off i + g i x)-(off j + g j y))]
      · have T := spread j i y x (mem y hy) (mem x hx) H
        rw [vx,vy]
        exact T.trans (le_abs_self _)
    have upper : |f x-f y| ≤ B*r := by
      have ⟨lx,ux⟩ := rangeF x hx
      have ⟨ly,uy⟩ := rangeF y hy
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨(size x hx y hy).trans ?_, upper.trans (mul_le_mul_of_nonneg_left sep.le hB.le)⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left lower (mul_nonneg hC.le hB.le)

private theorem finite_window {X : Type*} [MetricSpace X] (A : Finset X)
    {C B : ℝ} (hC : 0 < C) (hB : 1 < B) :
    ∃ s : ℝ, 0 < s ∧ ∃ n : ℕ,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → C*s < dist x y) ∧
      (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ C*(B^n*s)) := by
  classical
  have bounds (T : Finset (X × X)) : ∃ l : ℝ, 0 < l ∧ ∃ u : ℝ,
      ∀ z ∈ T, (z.1 ≠ z.2 → l ≤ dist z.1 z.2) ∧ dist z.1 z.2 ≤ u := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, 0, by simp⟩
    | insert z T hz ih =>
      obtain ⟨l, hl, u, H⟩ := ih
      let d := dist z.1 z.2
      let l' := if z.1 = z.2 then l else min l d
      have hl' : 0 < l' := by
        by_cases e : z.1 = z.2
        · simpa only [l', if_pos e] using hl
        · simpa only [l', if_neg e] using lt_min hl (dist_pos.mpr e)
      have small : l' ≤ l := by by_cases e : z.1 = z.2 <;> simp [l',e]
      refine ⟨l', hl', max d u, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with he | he
      · subst w
        refine ⟨fun h => ?_, le_max_left ..⟩
        simp [l',h,d]
      · exact ⟨fun h => small.trans ((H w he).1 h), (H w he).2.trans (le_max_right ..)⟩
  obtain ⟨l, hl, u, H⟩ := bounds (A.product A)
  let s := l/(2*C)
  have hs : 0 < s := by dsimp [s]; positivity
  have hCs : C*s = l/2 := by dsimp [s]; field_simp [hC.ne'] <;> ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (u/(C*s)) hB
  have upper := (div_lt_iff₀ (mul_pos hC hs)).mp hn
  refine ⟨s,hs,n,?_,?_⟩
  · intro x hx y hy hne
    have h : l ≤ dist x y := (H (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)).1 hne
    rw [hCs]
    linarith
  · intro x hx y hy
    calc
      dist x y ≤ u := (H (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)).2
      _ ≤ C*(B^n*s) := by linarith only [upper]

theorem scalar_compactness {X : Type*} [PseudoMetricSpace X] (U V : ℝ) (hV : 0 ≤ V)
    (localCharts : ∀ A : Finset X, ∃ g : X → ℝ, ∀ x ∈ A, ∀ y ∈ A,
      dist x y ≤ U*|g x-g y| ∧ |g x-g y| ≤ V*dist x y) :
    ∃ g : X → ℝ, ∀ x y, dist x y ≤ U*|g x-g y| ∧ |g x-g y| ≤ V*dist x y := by
  classical
  by_cases hn : Nonempty X
  case neg => exact ⟨fun _ => 0, fun x => (hn ⟨x⟩).elim⟩
  let o := Classical.choice hn
  let K (x : X) : Set ℝ := Set.Icc (-(V*dist x o)) (V*dist x o)
  letI (x : X) : CompactSpace ↥(K x) := by dsimp [K]; infer_instance
  let Z := (x : X) → ↥(K x)
  let val (f : Z) (x : X) : ℝ := (f x).val
  let good (z : X × X) : Set Z := {f |
    dist z.1 z.2 ≤ U*|val f z.1-val f z.2| ∧
      |val f z.1-val f z.2| ≤ V*dist z.1 z.2}
  have ev (x : X) : Continuous (fun f : Z => val f x) :=
    continuous_subtype_val.comp (continuous_apply x)
  have closed (z : X × X) : IsClosed (good z) := by
    have D := ((ev z.1).sub (ev z.2)).abs
    exact (isClosed_le continuous_const (continuous_const.mul D)).inter
      (isClosed_le D continuous_const)
  have simultaneous (T : Finset (X × X)) : ∃ f : Z, ∀ z ∈ T, f ∈ good z := by
    let A := insert o (T.image Prod.fst ∪ T.image Prod.snd)
    have ho : o ∈ A := Finset.mem_insert_self ..
    obtain ⟨g,H⟩ := localCharts A
    let g' (x : X) := if x ∈ A then g x - g o else 0
    have bd (x : X) : g' x ∈ K x := by
      change -(V*dist x o) ≤ g' x ∧ g' x ≤ V*dist x o
      by_cases hx : x ∈ A
      · simpa only [g',if_pos hx] using abs_le.mp (H x hx o ho).2
      · have h := mul_nonneg hV (dist_nonneg : 0 ≤ dist x o)
        simp only [g',if_neg hx]
        exact ⟨neg_nonpos.mpr h,h⟩
    refine ⟨fun x => ⟨g' x,bd x⟩, ?_⟩
    intro z hz
    have hx : z.1 ∈ A := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz))
    have hy : z.2 ∈ A := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hz))
    have diff : g' z.1 - g' z.2 = g z.1-g z.2 := by
      simp only [g',if_pos hx,if_pos hy] <;> ring
    change dist z.1 z.2 ≤ U*|g' z.1-g' z.2| ∧ |g' z.1-g' z.2| ≤ V*dist z.1 z.2
    rw [diff]
    exact H _ hx _ hy
  have common : ∃ f : Z, ∀ z, f ∈ good z := by
    by_contra he
    have cover : (Set.univ : Set Z) ⊆ ⋃ z, (good z)ᶜ := by
      intro f _
      by_contra h
      apply he
      refine ⟨f, fun z => ?_⟩
      by_contra hz
      exact h (Set.mem_iUnion.mpr ⟨z,hz⟩)
    obtain ⟨T,ht⟩ := isCompact_univ.elim_finite_subcover
      (fun z => (good z)ᶜ) (fun z => (closed z).isOpen_compl) cover
    obtain ⟨f,hf⟩ := simultaneous T
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ f))
    obtain ⟨hzT,hbad⟩ := Set.mem_iUnion.mp hz
    exact hbad (hf z hzT)
  obtain ⟨f,hf⟩ := common
  exact ⟨val f, fun x y => hf (x,y)⟩

theorem planar_squared_chart_line (S : Set RealL2) (p q : S → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (lo : ∀ x y, dist x y ≤ (p x-p y)^2 + (q x-q y)^2)
    (hi : ∀ x y, (p x-p y)^2 + (q x-q y)^2 ≤ L * dist x y) :
    AdmitsBiLipschitzEmbedding S 1 := by
  obtain ⟨C,B,N,hC,hB,room,diam,pack⟩ := planar_scale_parameters p q L hL lo hi
  have hB' : 0 < B := lt_trans zero_lt_one hB
  obtain ⟨g,hg⟩ := scalar_compactness (X := S) (C*B) B hB'.le (by
    intro A
    obtain ⟨s,hs,n,small,big⟩ := finite_window A hC hB
    obtain ⟨f,_,H⟩ := scalar_chart_at_scale (chainClasses S) C B N hC hB' room
      (fun r _ => chainClasses_near r) diam pack s hs n A small big
    exact ⟨f,H⟩)
  let U := C*B
  have hU : 0 < U := mul_pos hC hB'
  let f (x : S) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => g x)
  have he (x y : S) : dist (f x) (f y) = |g x-g y| := by
    simp [EuclideanSpace.dist_eq, f, Real.dist_eq, Real.sqrt_sq_eq_abs]
  refine ⟨f,U⁻¹,inv_pos.mpr hU,max 1 (B*U),le_max_left ..,?_⟩
  intro x y
  rw [he]
  constructor
  · calc
      U⁻¹ * dist x y ≤ U⁻¹ * (U*|g x-g y|) :=
        mul_le_mul_of_nonneg_left (hg x y).1 (inv_nonneg.mpr hU.le)
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hU.ne',one_mul]
  · calc
      |g x-g y| ≤ B*dist x y := (hg x y).2
      _ = (B*U)*U⁻¹*dist x y := by rw [mul_assoc B U, mul_inv_cancel₀ hU.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (inv_nonneg.mpr hU.le)) dist_nonneg

end PlanarSquared.Full



end Problem
