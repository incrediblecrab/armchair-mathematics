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

namespace CyclicSpectralBudget

private theorem scale_budget (n : ℕ) (e v : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ve : ∀ j, 0 ≤ v j)
    (he : ∀ j ≤ n, 0 ≤ e j ∧ e j ≤ M)
    (half : ∀ j, 2 * v (j+1) = v j)
    (cap : ∀ j < n, e j ≤ 4 * v j)
    (grow : ∀ j < n, M ≤ v j → 3 * e j ≤ 2 * e (j+1)) :
    ∑ j ∈ Finset.range n, e j ≤ 11*M := by
  let R (j : ℕ) := if M ≤ v j then 11*M - 2*e j else 8*v j
  have step (j : ℕ) (hj : j < n) : e j + R (j+1) ≤ R j := by
    by_cases h : M ≤ v j
    · by_cases h' : M ≤ v (j+1)
      · simp only [R, if_pos h, if_pos h']
        linarith only [grow j hj h]
      · simp only [R, if_pos h, if_neg h']
        linarith only [h', (he j hj.le).2]
    · have h' : ¬ M ≤ v (j+1) := by
        linarith only [h, half j, ve (j+1)]
      simp only [R, if_neg h, if_neg h']
      linarith only [half j, cap j hj]
  have pay (k : ℕ) (hk : k ≤ n) :
      (∑ j ∈ Finset.range k, e j) + R k ≤ R 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih (by omega), step k (by omega)]
  have first : R 0 ≤ 11*M := by
    dsimp only [R]
    split_ifs with h
    · linarith only [(he 0 (Nat.zero_le n)).1]
    · linarith only [h, hM]
  have last : 0 ≤ R n := by
    dsimp only [R]
    split_ifs <;> linarith only [hM, (he n le_rfl).2, ve n]
  linarith only [pay n le_rfl, first, last]

theorem sparse_dyadic_lower_bound {I : Type*} (s : Finset I)
    (a : I → ℝ) (z : I → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1)
    (n : ℕ) (U : ℝ)
    (fit : ∀ j ≤ n,
      (2 : ℝ)^j ≤ ∑ i ∈ s, (a i * ‖z i ^ (2^j : ℕ) - 1‖)^2 ∧
      (∑ i ∈ s, (a i * ‖z i ^ (2^j : ℕ) - 1‖)^2) ≤ U * (2 : ℝ)^j) :
    (n : ℝ) ≤ 11 * U * s.card := by
  let p (i : I) (j : ℕ) := z i ^ (2^j : ℕ)
  let v (i : I) (j : ℕ) := (a i)^2 / (2 : ℝ)^j
  let e (i : I) (j : ℕ) := v i j * ‖p i j - 1‖^2
  have v0 (i : I) (j : ℕ) : 0 ≤ v i j := by dsimp [v]; positivity
  have e0 (i : I) (j : ℕ) : 0 ≤ e i j := mul_nonneg (v0 i j) (sq_nonneg _)
  have total (j : ℕ) (hj : j ≤ n) :
      1 ≤ ∑ i ∈ s, e i j ∧ (∑ i ∈ s, e i j) ≤ U := by
    have H : (∑ i ∈ s, e i j) =
        (∑ i ∈ s, (a i * ‖z i ^ (2^j : ℕ) - 1‖)^2) / (2 : ℝ)^j := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [e, v, p]
      ring
    rw [H]
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      simpa only [one_mul] using (fit j hj).1
    · exact (div_le_iff₀ (by positivity)).mpr (fit j hj).2
  have hU : 0 < U := by
    obtain ⟨L, R⟩ := total 0 (Nat.zero_le n)
    linarith only [L, R]
  have per (i : I) (hi : i ∈ s) (j : ℕ) (hj : j ≤ n) : e i j ≤ U :=
    (Finset.single_le_sum (f := fun t => e t j) (fun t _ => e0 t j) hi).trans
      (total j hj).2
  have budget (i : I) (hi : i ∈ s) : ∑ j ∈ Finset.range n, e i j ≤ 11*U := by
    have half (j : ℕ) : 2 * v i (j+1) = v i j := by
      dsimp only [v]
      rw [pow_succ]
      field_simp <;> ring
    have para (j : ℕ) : ‖p i j - 1‖^2 + ‖p i j + 1‖^2 = 4 := by
      have unit : ‖p i j‖ = 1 := by simp [p, norm_pow, hz i hi]
      rw [norm_sub_sq_real, norm_add_sq_real, unit, norm_one]
      ring
    apply scale_budget n (e i) (v i) U hU.le (v0 i)
      (fun j hj => ⟨e0 i j, per i hi j hj⟩) half
    · intro j _
      calc
        e i j ≤ v i j * 4 := mul_le_mul_of_nonneg_left
          (by linarith only [para j, sq_nonneg ‖p i j + 1‖]) (v0 i j)
        _ = _ := mul_comm ..
    · intro j hj large
      have small : ‖p i j - 1‖^2 ≤ 1 := by
        apply (le_of_mul_le_mul_left ?_ (hU.trans_le large) : _ ≤ _)
        simpa only [mul_one] using (per i hi j hj.le).trans large
      have q : p i (j+1) = p i j ^ 2 := by
        dsimp only [p]
        rw [pow_succ (2 : ℕ) j, pow_mul]
      have factor : ‖p i (j+1) - 1‖^2 = ‖p i j - 1‖^2 * ‖p i j + 1‖^2 := by
        rw [q, show p i j ^ 2 - 1 = (p i j - 1)*(p i j + 1) by ring,
          norm_mul, mul_pow]
      have next : 2 * e i (j+1) = e i j * ‖p i j + 1‖^2 := calc
        _ = (2*v i (j+1)) * (‖p i j - 1‖^2 * ‖p i j + 1‖^2) := by
          rw [← factor]
          dsimp only [e]
          ring
        _ = _ := by rw [half]; dsimp only [e]; ring
      rw [next, mul_comm 3]
      exact mul_le_mul_of_nonneg_left (by linarith only [para j, small]) (e0 i j)
  calc
    (n : ℝ) = ∑ _j ∈ Finset.range n, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ Finset.range n, ∑ i ∈ s, e i j :=
      Finset.sum_le_sum fun j hj => (total j (Finset.mem_range.mp hj).le).1
    _ = ∑ i ∈ s, ∑ j ∈ Finset.range n, e i j := Finset.sum_comm
    _ ≤ ∑ _i ∈ s, 11*U := Finset.sum_le_sum budget
    _ = _ := by simp [mul_comm]

end CyclicSpectralBudget

namespace CyclicAnnularFold

theorem tent_kernel {G : Type*} [Fintype G] [AddCommGroup G]
    (l : G → ℝ) (hl : ∀ x, 0 ≤ l x)
    (revTri : ∀ y h, |l (y-h) - l y| ≤ l h)
    (u C : ℝ) (hu : 0 < u) (hC : 0 ≤ C)
    (A B : Finset G) (hne : A.Nonempty)
    (innerBall : ∀ y ∈ A, l y ≤ u/2)
    (outerBall : ∀ y, l y < 2*u → y ∈ B)
    (volumeRatio : (B.card : ℝ) ≤ C * A.card) :
    ∃ p : G → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1 ∧
      (∀ y, p y ≠ 0 → l y < u) ∧
      ∀ h, l h ≤ u →
        (∀ y, p (y-h) ≠ p y → l y < 2*u) ∧
          (∑ y, |p (y-h) - p y|) ≤ (2*C/u) * l h := by
  classical
  let w (y : G) := max (u - l y) 0
  let Z := ∑ y, w y
  have hw (y : G) : 0 ≤ w y := le_max_right ..
  have van (y : G) (hy : u ≤ l y) : w y = 0 :=
    max_eq_right (sub_nonpos.mpr hy)
  have mass : (A.card : ℝ) * (u/2) ≤ Z := calc
    _ = ∑ _y ∈ A, u/2 := by simp
    _ ≤ ∑ y ∈ A, w y := by
      apply Finset.sum_le_sum
      intro y hy
      exact (show u/2 ≤ u - l y by linarith [innerBall y hy]).trans (le_max_left ..)
    _ ≤ Z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun y _ _ => hw y)
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hZ : 0 < Z := lt_of_lt_of_le (mul_pos hc (by positivity)) mass
  refine ⟨fun y => w y / Z, fun y => div_nonneg (hw y) hZ.le, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hZ.ne'
  · intro y hy
    by_contra! h
    exact hy (by simp [van y h])
  · intro h hh
    have supp (y : G) (hd : w (y-h) ≠ w y) : l y < 2*u := by
      by_contra! hout
      have hb := (abs_le.mp (revTri y h)).1
      exact hd ((van _ (by linarith)).trans (van _ (by linarith)).symm)
    have diff (y : G) : |w (y-h) - w y| ≤ l h := by
      obtain ⟨L, R⟩ := abs_le.mp (revTri y h)
      have N := hl h
      simp only [w, max_def]
      split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have tv : (∑ y, |w (y-h) - w y|) ≤ (B.card : ℝ) * l h := calc
      _ = ∑ y ∈ B, |w (y-h) - w y| := by
        symm
        apply Finset.sum_subset (Finset.subset_univ B)
        intro y _ hy
        have eqw : w (y-h) = w y := by
          by_contra hd
          exact hy (outerBall y (supp y hd))
        simp [eqw]
      _ ≤ ∑ _y ∈ B, l h := Finset.sum_le_sum (fun y _ => diff y)
      _ = _ := by simp
    constructor
    · intro y hd
      exact supp y (fun he => hd (congrArg (fun t : ℝ => t / Z) he))
    · simp_rw [← sub_div, abs_div, abs_of_pos hZ]
      rw [← Finset.sum_div]
      apply (div_le_iff₀ hZ).mpr
      calc
        _ ≤ (B.card : ℝ) * l h := tv
        _ ≤ (C * A.card) * l h := mul_le_mul_of_nonneg_right volumeRatio (hl h)
        _ = (2*C/u * l h) * ((A.card : ℝ) * (u/2)) := by field_simp [hu.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left mass
          (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hC) hu.le) (hl h))

variable {G E : Type*} [Fintype G] [AddCommGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def avg (p : G → ℝ) (F : G → E) (x : G) : E :=
  ∑ y, p y • F (x+y)

private theorem shift_sum {V : Type*} [AddCommMonoid V] (f : G → V) (h : G) :
    (∑ y, f (y+h)) = ∑ y, f y := by
  let e : G ≃ G := ⟨fun y => y+h, fun y => y-h, fun y => by simp, fun y => by simp⟩
  exact e.sum_comp f

private theorem delta (p : G → ℝ) (F : G → E) (x h : G) (M : ℝ)
    (localBound : ∀ y, p (y-h) ≠ p y → dist (F (x+y)) (F x) ≤ M) :
    dist (avg p F (x+h)) (avg p F x) ≤ (∑ y, |p (y-h) - p y|) * M := by
  have reindex : avg p F (x+h) = ∑ y, p (y-h) • F (x+y) := by
    calc
      _ = ∑ y, p ((y+h)-h) • F (x+(y+h)) := by
        simp [avg, add_comm, add_left_comm]
      _ = _ := shift_sum (fun y => p (y-h) • F (x+y)) h
  have mass : (∑ y, (p (y-h) - p y)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simpa only [sub_eq_add_neg] using shift_sum p (-h)
  have id' : avg p F (x+h) - avg p F x =
      ∑ y, (p (y-h) - p y) • (F (x+y) - F x) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, mass, zero_smul, sub_zero, reindex]
    unfold avg
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => (sub_smul ..).symm
  rw [dist_eq_norm, id', Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro y _
  rw [norm_smul, Real.norm_eq_abs]
  by_cases he : p (y-h) = p y
  · simp [he]
  · have H : ‖F (x+y) - F x‖ ≤ M := by
      simpa only [dist_eq_norm] using localBound y he
    exact mul_le_mul_of_nonneg_left H (abs_nonneg _)

private theorem near_avg (p : G → ℝ) (F : G → E) (x : G) (M : ℝ)
    (hp : ∀ y, 0 ≤ p y) (mass : ∑ y, p y = 1)
    (guard : ∀ y, p y ≠ 0 → dist (F (x+y)) (F x) ≤ M) :
    dist (avg p F x) (F x) ≤ M := by
  have id' : avg p F x - F x = ∑ y, p y • (F (x+y) - F x) := by
    simp only [avg, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, mass, one_smul]
  rw [dist_eq_norm, id']
  calc
    _ ≤ ∑ y, ‖p y • (F (x+y) - F x)‖ := norm_sum_le ..
    _ ≤ ∑ y, p y * M := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp y)]
      by_cases hy : p y = 0
      · simp [hy]
      · have H : ‖F (x+y) - F x‖ ≤ M := by
          simpa only [dist_eq_norm] using guard y hy
        exact mul_le_mul_of_nonneg_left H (hp y)
    _ = M := by rw [← Finset.sum_mul, mass, one_mul]

theorem smooth_annulus (l : G → ℝ) (hl : ∀ x, 0 ≤ l x)
    (revTri : ∀ y h, |l (y-h) - l y| ≤ l h)
    (r u C K : ℝ) (hu : 0 < u) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (A B : Finset G) (hne : A.Nonempty)
    (innerBall : ∀ y ∈ A, l y ≤ u/2)
    (outerBall : ∀ y, l y < 2*u → y ∈ B)
    (volumeRatio : (B.card : ℝ) ≤ C * A.card)
    (F : G → E)
    (guard : ∀ x y, l y < 2*u → dist (F (x+y)) (F x) ≤ K*u)
    (net : ∀ h, l h < r → ∃ c, l (h-c) < u ∧
      ∀ x, dist (F (x+c)) (F x) = l c) :
    ∃ p : G → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1 ∧
      (∀ x h, l h ≤ u → dist (avg p F (x+h)) (avg p F x) ≤ 2*C*K*l h) ∧
      ∀ x h, l h < r → |dist (avg p F (x+h)) (avg p F x) - l h| ≤ (1+3*K)*u := by
  obtain ⟨p, hp, hm, hs, hd⟩ :=
    tent_kernel l hl revTri u C hu hC A B hne innerBall outerBall volumeRatio
  let Y := avg p F
  have near (x : G) : dist (Y x) (F x) ≤ K*u :=
    near_avg p F x _ hp hm (fun y hy => guard x y (by linarith [hs y hy]))
  refine ⟨p, hp, hm, ?_, ?_⟩
  · intro x h hh
    obtain ⟨hs', htv⟩ := hd h hh
    calc
      _ ≤ (∑ y, |p (y-h) - p y|) * (K*u) :=
        delta p F x h _ (fun y hy => guard x y (hs' y hy))
      _ ≤ (2*C/u * l h) * (K*u) :=
        mul_le_mul_of_nonneg_right htv (mul_nonneg hK hu.le)
      _ = _ := by field_simp [hu.ne']
  · intro x h hh
    obtain ⟨c, hsc, exactC⟩ := net h hh
    have snap := guard (x+c) (h-c) (by linarith : l (h-c) < 2*u)
    rw [show x+c+(h-c) = x+h by abel] at snap
    have rev := revTri h (h-c)
    rw [show h-(h-c) = c by abel] at rev
    obtain ⟨cl, cr⟩ := abs_le.mp rev
    have path (a b c d e : E) : dist a e ≤ dist a b + dist b c + dist c d + dist d e := by
      linarith only [dist_triangle a b e, dist_triangle b c e, dist_triangle c d e]
    have up := path (Y (x+h)) (F (x+h)) (F (x+c)) (F x) (Y x)
    have lo := path (F (x+c)) (F (x+h)) (Y (x+h)) (Y x) (F x)
    rw [dist_comm (F x) (Y x), exactC x] at up
    rw [dist_comm (F (x+c)) (F (x+h)), dist_comm (F (x+h)) (Y (x+h)), exactC x] at lo
    change |dist (Y (x+h)) (Y x) - l h| ≤ _
    exact abs_le.mpr ⟨by linarith only [lo, near x, near (x+h), snap, cl, hsc],
      by linarith only [up, near x, near (x+h), snap, cr, hsc]⟩

end CyclicAnnularFold



end Problem
