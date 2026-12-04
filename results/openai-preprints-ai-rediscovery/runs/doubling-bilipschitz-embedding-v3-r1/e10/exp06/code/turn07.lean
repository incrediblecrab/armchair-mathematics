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

namespace ProductFold

def toggle {q : ℕ} (A B : Finset (Fin q)) : Finset (Fin q) :=
  Finset.univ.filter (fun i => if i ∈ A then i ∉ B else i ∈ B)

theorem toggle_twice {q : ℕ} (A B : Finset (Fin q)) :
    toggle A (toggle A B) = B := by
  ext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [toggle, ha, hb]

theorem mixed_cover_count {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (q h n : ℕ) (p : Finset (Fin q) → S) (o : S) (r : ℝ) (hr : 0 < r)
    (hball : ∀ A, dist (p A) o < (2 : ℝ)^n * r)
    (hsep : ∀ A B, h < (toggle A B).card → 2*r ≤ dist (p A) (p B)) :
    2^q ≤ b^n * ∑ j ∈ Finset.range (h+1), q.choose j := by
  classical
  obtain ⟨C, hC, hcov⟩ := partition_doubling_cover S b hb o r hr n
  let cell (c : S) := Finset.univ.filter (fun A : Finset (Fin q) => dist (p A) c < r)
  let layer (j : ℕ) := (Finset.univ : Finset (Fin q)).powersetCard j
  have bound (c : S) : (cell c).card ≤ ∑ j ∈ Finset.range (h+1), q.choose j := by
    by_cases hem : (cell c).Nonempty
    · obtain ⟨A, hA⟩ := hem
      have inj : Function.Injective (toggle A) := fun X Y e => by
        simpa only [toggle_twice] using congrArg (toggle A) e
      have sub : (cell c).image (toggle A) ⊆ (Finset.range (h+1)).biUnion layer := by
        intro Z hZ
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hZ
        have hdist : dist (p A) (p B) < 2*r := by
          have ha : dist (p A) c < r := (Finset.mem_filter.mp hA).2
          have hb' : dist (p B) c < r := (Finset.mem_filter.mp hB).2
          have ht := dist_triangle (p A) c (p B)
          rw [dist_comm c (p B)] at ht
          linarith
        have hm : (toggle A B).card ≤ h := by
          by_contra! hn
          exact (not_le_of_gt hdist) (hsep A B hn)
        exact Finset.mem_biUnion.mpr ⟨(toggle A B).card, Finset.mem_range.mpr (by omega),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
      calc
        (cell c).card = ((cell c).image (toggle A)).card :=
          (Finset.card_image_of_injective _ inj).symm
        _ ≤ ((Finset.range (h+1)).biUnion layer).card := Finset.card_le_card sub
        _ ≤ ∑ j ∈ Finset.range (h+1), (layer j).card := Finset.card_biUnion_le
        _ = _ := by simp [layer, Finset.card_powersetCard]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hem]
  have sub : (Finset.univ : Finset (Finset (Fin q))) ⊆ C.biUnion cell := by
    intro A _
    obtain ⟨c, hc, hpc⟩ := hcov (p A) (hball A)
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩⟩
  calc
    2^q = (Finset.univ : Finset (Finset (Fin q))).card := by simp
    _ ≤ (C.biUnion cell).card := Finset.card_le_card sub
    _ ≤ ∑ c ∈ C, (cell c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, ∑ j ∈ Finset.range (h+1), q.choose j :=
      Finset.sum_le_sum (fun c _ => bound c)
    _ = C.card * ∑ j ∈ Finset.range (h+1), q.choose j := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hC

theorem binomial_quarter_weight (q h : ℕ) (hh : h ≤ q) :
    (∑ j ∈ Finset.range (h+1), q.choose j) * 3^(q-h) ≤ 4^q := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range (h+1), 3^(q-j) * q.choose j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ ∑ j ∈ Finset.range (q+1), 3^(q-j) * q.choose j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intros
      exact Nat.zero_le _
    _ = 4^q := by simpa using (add_pow (1 : ℕ) 3 q).symm

theorem quarter_entropy_cap (q L : ℕ)
    (H : 2^q ≤ 2^L * ∑ j ∈ Finset.range (q/4+1), q.choose j) : q ≤ 6*L := by
  let V := ∑ j ∈ Finset.range (q/4+1), q.choose j
  have hw : V * 3^(q-q/4) ≤ 4^q := binomial_quarter_weight q (q/4) (by omega)
  have hc : 2^q * 3^(q-q/4) ≤ 2^L * 4^q := calc
    _ ≤ (2^L * V) * 3^(q-q/4) := Nat.mul_le_mul_right _ H
    _ = 2^L * (V * 3^(q-q/4)) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ hw
  have swap (a i j : ℕ) : (a^i)^j = (a^j)^i := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm i j]
  by_contra! hg
  have hl : ((2 : ℕ)^L)^24 < 16^q := calc
    _ = 2^(L*24) := (pow_mul ..).symm
    _ < 2^(4*q) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_mul]; rfl
  have ht : ((3 : ℕ)^18)^q ≤ (3^(q-q/4))^24 := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have bad : (2^L * 4^q)^24 < (2^q * 3^(q-q/4))^24 := calc
    _ = ((2:ℕ)^L)^24 * (4^24)^q := by rw [mul_pow, swap 4 q 24]
    _ < 16^q * (4^24)^q := Nat.mul_lt_mul_of_pos_right hl (by positivity)
    _ = (16*4^24)^q := (mul_pow ..).symm
    _ ≤ (2^24*3^18)^q := Nat.pow_le_pow_left (by decide) _
    _ = (2^q)^24 * (3^18)^q := by rw [mul_pow, swap 2 24 q]
    _ ≤ (2^q)^24 * (3^(q-q/4))^24 := Nat.mul_le_mul_left _ ht
    _ = _ := (mul_pow ..).symm
  exact bad.not_ge (Nat.pow_le_pow_left hc _)

theorem mixed_scale_cap {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (q n B : ℕ) (hB : b ≤ 2^B) (p : Finset (Fin q) → S) (o : S)
    (s D : ℝ) (hs : 0 < s) (hD : 0 < D) (hn : 16*D < (2:ℝ)^n)
    (upper : ∀ A, dist (p A) o ^ 2 ≤ (q:ℝ)*s^2)
    (lower : ∀ A C, q/4 < (toggle A C).card →
      ((toggle A C).card:ℝ)*(s/(4*D))^2 ≤ dist (p A) (p C)^2) :
    q ≤ 6*(B*n) := by
  by_cases hq : q = 0
  · simp [hq]
  have hqr : (0:ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero hq)
  have hroot := Real.sqrt_pos.2 hqr
  let r := Real.sqrt q * s / (16*D)
  have hr : 0 < r := by dsimp [r]; positivity
  have hball (A) : dist (p A) o < (2:ℝ)^n * r := by
    have H : dist (p A) o ^ 2 ≤ (Real.sqrt q * s)^2 := by
      rw [mul_pow, Real.sq_sqrt hqr.le]
      exact upper A
    have H' : dist (p A) o ≤ Real.sqrt q * s := by
      simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (mul_pos hroot hs).le]
        using Real.sqrt_le_sqrt H
    apply H'.trans_lt
    dsimp [r]
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right hn (mul_pos hroot hs)]
  have hsep (A C) (h : q/4 < (toggle A C).card) : 2*r ≤ dist (p A) (p C) := by
    have hc : (q:ℝ) ≤ 4*((toggle A C).card:ℝ) := by
      exact_mod_cast (show q ≤ 4*(toggle A C).card by omega)
    have he : 2*r = (Real.sqrt q / 2)*(s/(4*D)) := by
      dsimp [r]
      field_simp [ne_of_gt hD] <;> ring
    have H : (2*r)^2 ≤ dist (p A) (p C)^2 := by
      apply le_trans _ (lower A C h)
      rw [he, mul_pow, div_pow, Real.sq_sqrt hqr.le]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 2*r), Real.sqrt_sq dist_nonneg]
      using Real.sqrt_le_sqrt H
  apply quarter_entropy_cap
  calc
    _ ≤ b^n * _ := mixed_cover_count hb q (q/4) n p o r hr hball hsep
    _ ≤ (2^B)^n * _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB n)
    _ = _ := by rw [← pow_mul]

theorem scale_witness (v : ℕ → ℝ) (N : ℕ) (a T s : ℝ)
    (hstart : v 0 = a) (ha : a ≤ s) (hT : 2*T ≤ s)
    (hstep : ∀ i < N, v (i+1) ≤ v i + a) (hend : T ≤ v N) :
    ∃ i ≤ N, T ≤ v i ∧ v i ≤ s := by
  by_cases h : T ≤ a
  · exact ⟨0, Nat.zero_le _, hstart.symm ▸ h, hstart.symm ▸ ha⟩
  induction N with
  | zero => exact ⟨0, le_rfl, hend, hstart.trans_le ha⟩
  | succ N ih =>
    by_cases hp : T ≤ v N
    · obtain ⟨i, hi, hl, hu⟩ := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj)) hp
      exact ⟨i, hi.trans (Nat.le_succ _), hl, hu⟩
    · exact ⟨N+1, le_rfl, hend, by linarith [hstep N (Nat.lt_succ_self N)]⟩

theorem full_product_mixed_sq {S : Set RealL2}
    {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, PseudoMetricSpace (Y i)]
    (put : ((i : ι) → Y i) → S)
    (hsq : ∀ x y, dist (put x) (put y)^2 = ∑ i, dist (x i) (y i)^2)
    (u v : (i : ι) → Y i) {q : ℕ} (e : Fin q ↪ ι) :
    ∃ p : Finset (Fin q) → S, ∀ A C, dist (p A) (p C)^2 =
      ∑ k ∈ toggle A C, dist (u (e k)) (v (e k))^2 := by
  classical
  let g (A : Finset (Fin q)) (i : ι) : Y i := if i ∈ A.map e then v i else u i
  refine ⟨fun A => put (g A), ?_⟩
  intro A C
  let J := (Finset.univ : Finset (Fin q)).map e
  have hsum : (∑ i ∈ J, dist (g A i) (g C i)^2) = ∑ i, dist (g A i) (g C i)^2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hn (T : Finset (Fin q)) : i ∉ T.map e := by
      intro h
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp h
      exact hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    simp [g, hn]
  rw [hsq (g A) (g C), ← hsum]
  simp only [J, Finset.sum_map, Function.comp_apply, toggle, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  have mem (T : Finset (Fin q)) : e k ∈ T.map e ↔ k ∈ T := by
    constructor
    · intro h
      obtain ⟨j, hj, hje⟩ := Finset.mem_map.mp h
      exact e.injective hje ▸ hj
    · intro h
      exact Finset.mem_map.mpr ⟨k, h, rfl⟩
  by_cases ha : k ∈ A <;> by_cases hc : k ∈ C <;> simp [g, mem, ha, hc, dist_comm]

theorem product_interval_cap {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, PseudoMetricSpace (Y i)]
    (put : ((i : ι) → Y i) → S)
    (hsq : ∀ x y, dist (put x) (put y)^2 = ∑ i, dist (x i) (y i)^2)
    (u : (i : ι) → Y i) (leg : (i : ι) → ℕ → Y i) (N : ι → ℕ)
    (a diam : ι → ℝ) (ha : ∀ i, 0 < a i)
    (start : ∀ i, dist (u i) (leg i 0) = a i)
    (step : ∀ i j, j < N i →
      dist (u i) (leg i (j+1)) ≤ dist (u i) (leg i j) + a i)
    (finish : ∀ i, diam i ≤ dist (u i) (leg i (N i)))
    (s D : ℝ) (hD : 1 ≤ D) (n B : ℕ) (hn : 16*D < (2:ℝ)^n) (hB : b ≤ 2^B)
    (I : Finset ι) (active : ∀ i ∈ I, a i ≤ s ∧ s ≤ 4*D*diam i) :
    I.card ≤ 6*(B*n) := by
  classical
  by_cases h0 : I = ∅
  · simp [h0]
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  have hs : 0 < s := (ha j).trans_le (active j hj).1
  have hden : 0 < 4*D := by linarith
  have half : 2*(s/(4*D)) ≤ s := by
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith only [mul_le_mul_of_nonneg_left hD hs.le, hs.le]
  have witness (i : ι) (hi : i ∈ I) :
      ∃ t ≤ N i, s/(4*D) ≤ dist (u i) (leg i t) ∧ dist (u i) (leg i t) ≤ s := by
    have hdia : s/(4*D) ≤ diam i := (div_le_iff₀ hden).mpr (by
      simpa only [mul_comm (diam i) (4*D)] using (active i hi).2)
    exact scale_witness (fun t => dist (u i) (leg i t)) (N i) (a i) (s/(4*D)) s
      (start i) (active i hi).1 half (step i) (hdia.trans (finish i))
  let t : Fin I.card ≃ ↥I := by simpa using (Fintype.equivFin ↥I).symm
  let e : Fin I.card ↪ ι := t.toEmbedding.trans
    ⟨fun i => i.val, fun _ _ he => Subtype.ext he⟩
  have he (k : Fin I.card) : e k ∈ I := (t k).property
  let v (i : ι) : Y i := if hi : i ∈ I then leg i (witness i hi).choose else u i
  have hleg (k : Fin I.card) : s/(4*D) ≤ dist (u (e k)) (v (e k)) ∧
      dist (u (e k)) (v (e k)) ≤ s := by
    simpa only [v, dif_pos (he k)] using (witness (e k) (he k)).choose_spec.2
  obtain ⟨p, hp⟩ := full_product_mixed_sq put hsq u v e
  apply mixed_scale_cap hb I.card n B hB p (p ∅) s D hs (by linarith) hn
  · intro A
    rw [hp]
    calc
      _ ≤ ∑ _k ∈ toggle A ∅, s^2 := Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ dist_nonneg (hleg k).2 2
      _ = ((toggle A ∅).card : ℝ)*s^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast (show (toggle A ∅).card ≤ I.card by
          simpa using Finset.card_le_card (Finset.subset_univ (toggle A ∅)))
  · intro A C _
    rw [hp]
    calc
      _ = ∑ _k ∈ toggle A C, (s/(4*D))^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (div_nonneg hs.le hden.le) (hleg k).1 2

theorem factor_cover_of_retract {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {Y : Type*} [PseudoMetricSpace Y] (j : Y → S) (p : S → Y)
    (hj : ∀ x y, dist (j x) (j y) = dist x y)
    (hp : ∀ u v, dist (p u) (p v) ≤ dist u v) (hid : ∀ y, p (j y) = y)
    (x : Y) (r : ℝ) (hr : 0 < r) :
    ∃ C : Finset Y, C.card ≤ b ∧
      ∀ y : Y, dist y x < r → ∃ z ∈ C, dist y z < r/2 := by
  classical
  obtain ⟨A, hA, hc⟩ := hb (j x) r hr
  refine ⟨A.image p, Finset.card_image_le.trans hA, ?_⟩
  intro y hy
  obtain ⟨c, hcA, hdist⟩ := hc (j y) (by rwa [hj])
  refine ⟨p c, Finset.mem_image.mpr ⟨c, hcA, rfl⟩, ?_⟩
  simpa only [hid] using (hp (j y) c).trans_lt hdist

end ProductFold



end Problem
