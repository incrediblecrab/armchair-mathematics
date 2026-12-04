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

namespace SpineAssembly

private def conflict {X : Type*} [PseudoMetricSpace X] (h : X → ℝ) (p q : X) : Prop :=
  h p ≤ 8*h q ∧ h q ≤ 8*h p ∧ dist p q < 20*h p ∧ dist p q < 20*h q

private theorem adaptive_net {X : Type*} [PseudoMetricSpace X] (h : X → ℝ)
    (hh : ∀ x, 0 ≤ h x) (w : ℝ) (hw : 0 ≤ w) (A : Finset X) :
    ∃ N : Finset X, N ⊆ A ∧
      (∀ x ∈ A, ∃ p ∈ N, dist x p ≤ w*h x) ∧
      (∀ p ∈ N, ∀ q ∈ N, p ≠ q → w * min (h p) (h q) ≤ dist p q) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert x A hx ih =>
    obtain ⟨N, hNA, hcov, hsep⟩ := ih
    by_cases H : ∃ p ∈ N, dist x p < w * min (h x) (h p)
    · refine ⟨N, fun p hp => Finset.mem_insert_of_mem (hNA hp), ?_, hsep⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with he | hy'
      · subst y
        obtain ⟨p, hp, hd⟩ := H
        exact ⟨p, hp, hd.le.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hw)⟩
      · exact hcov y hy'
    · have hfar (q : X) (hq : q ∈ N) : w * min (h x) (h q) ≤ dist x q :=
        le_of_not_gt (fun hd => H ⟨q, hq, hd⟩)
      refine ⟨insert x N, ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with he | hy'
        · simp [he]
        · exact Finset.mem_insert_of_mem (hNA hy')
      · intro y hy
        rcases Finset.mem_insert.mp hy with he | hy'
        · subst y
          exact ⟨x, by simp, by simpa using mul_nonneg hw (hh x)⟩
        · obtain ⟨p, hp, hd⟩ := hcov y hy'
          exact ⟨p, Finset.mem_insert_of_mem hp, hd⟩
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with he | hp'
        · subst p
          exact hfar q ((Finset.mem_insert.mp hq).resolve_left hpq.symm)
        · rcases Finset.mem_insert.mp hq with he | hq'
          · subst q
            rw [min_comm, dist_comm]
            exact hfar p hp'
          · exact hsep p hp' q hq' hpq

private theorem color_relation {X : Type*} (R : X → X → Prop)
    (hsym : ∀ x y, R x y → R y x) (B : ℕ) (N : Finset X)
    (cap : ∀ x ∈ N, ∀ T : Finset X, T ⊆ N → (∀ y ∈ T, R y x) → T.card ≤ B) :
    ∃ col : X → ℕ, (∀ p ∈ N, col p < B+1) ∧
      ∀ p ∈ N, ∀ q ∈ N, p ≠ q → R p q → col p ≠ col q := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert x N hx ih =>
    obtain ⟨f, hf, hdiff⟩ := ih (fun y hy T hT hd =>
      cap y (Finset.mem_insert_of_mem hy) T (fun z hz => Finset.mem_insert_of_mem (hT hz)) hd)
    let T := N.filter (fun y => R y x)
    have hc : T.card ≤ B := cap x (by simp) T
      (fun z hz => Finset.mem_insert_of_mem (Finset.mem_filter.mp hz).1)
      (fun z hz => (Finset.mem_filter.mp hz).2)
    have hci : (T.image f).card ≤ T.card := Finset.card_image_le
    have hex : ∃ t ∈ Finset.range (B+1), t ∉ T.image f := by
      by_contra hno
      have hsub : Finset.range (B+1) ⊆ T.image f := by
        intro t ht
        by_contra hnot
        exact hno ⟨t, ht, hnot⟩
      have hc' := Finset.card_le_card hsub
      rw [Finset.card_range] at hc'
      omega
    obtain ⟨t, ht, hnot⟩ := hex
    have fresh (y : X) (hy : y ∈ N) (hd : R y x) : t ≠ f y := by
      intro he
      exact hnot (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hd⟩, he.symm⟩)
    refine ⟨fun y => if y = x then t else f y, ?_, ?_⟩
    · intro y hy
      by_cases he : y = x
      · simpa [he] using Finset.mem_range.mp ht
      · simpa [he] using hf y ((Finset.mem_insert.mp hy).resolve_left he)
    · intro p hp q hq hpq hd
      by_cases hpx : p = x
      · subst p
        have hqx : q ≠ x := hpq.symm
        have hq' := (Finset.mem_insert.mp hq).resolve_left hqx
        simpa [hqx] using fresh q hq' (hsym _ _ hd)
      · have hp' := (Finset.mem_insert.mp hp).resolve_left hpx
        by_cases hqx : q = x
        · subst q
          simpa [hpx] using (fresh p hp' hd).symm
        · have hq' := (Finset.mem_insert.mp hq).resolve_left hqx
          simpa [hpx, hqx] using hdiff p hp' q hq' hpq hd

private theorem colored_sites {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (h : S → ℝ) (hh : ∀ x, 0 ≤ h x) (A : Finset S) (hA : ∀ x ∈ A, 0 < h x)
    (w : ℝ) (hw : 0 < w) (n : ℕ) (hn : 320 ≤ (2 : ℝ)^n * w) :
    ∃ (N : Finset S) (col : S → ℕ), N ⊆ A ∧
      (∀ x ∈ A, ∃ p ∈ N, dist x p ≤ w*h x) ∧
      (∀ p ∈ N, col p < b^n+1) ∧
      ∀ p ∈ N, ∀ q ∈ N, col p = col q → conflict h p q → p = q := by
  obtain ⟨N, hNA, hcov, hsep⟩ := adaptive_net h hh w hw.le A
  have cap (x : S) (hx : x ∈ N) (T : Finset S) (hT : T ⊆ N)
      (hd : ∀ y ∈ T, conflict h y x) : T.card ≤ b^n := by
    have hpos := hA x (hNA hx)
    apply prism_pack_labels hb (fun z : S => z) (w*h x/16) (by positivity) n x T
    · intro p hp
      exact (hd p hp).2.2.2.trans_le (by
        linarith only [mul_le_mul_of_nonneg_right hn hpos.le])
    · intro p hp q hq hpq
      have lo : h x / 8 ≤ min (h p) (h q) :=
        le_min (by linarith only [(hd p hp).2.1]) (by linarith only [(hd q hq).2.1])
      have J := mul_le_mul_of_nonneg_left lo hw.le
      change 2*(w*h x/16) ≤ dist p q
      linarith only [J, hsep p (hT hp) q (hT hq) hpq]
  have symm (p q : S) (H : conflict h p q) : conflict h q p := by
    obtain ⟨a, b', c, d⟩ := H
    exact ⟨b', a, by rwa [dist_comm], by rwa [dist_comm]⟩
  obtain ⟨col, hc, hdiff⟩ := color_relation (conflict h) symm (b^n) N cap
  refine ⟨N, col, hNA, hcov, hc, ?_⟩
  intro p hp q hq he H
  by_contra hpq
  exact hdiff p hp q hq hpq H he

private noncomputable def peaks {X : Type*} [PseudoMetricSpace X]
    (w : ℝ) (h : X → ℝ) : List X → X → ℝ
  | [], _ => 0
  | p :: ps, x => max (4*w*h p - dist x p) (peaks w h ps x)

private theorem peaks_move {X : Type*} [PseudoMetricSpace X] (w : ℝ)
    (h : X → ℝ) (ps : List X) (x y : X) :
    peaks w h ps x ≤ peaks w h ps y + dist x y := by
  induction ps with
  | nil => simp [peaks]
  | cons p ps ih =>
    simp only [peaks]
    apply max_le
    · have ht := dist_triangle y x p
      rw [dist_comm y x] at ht
      linarith only [ht, le_max_left (4*w*h p - dist y p) (peaks w h ps y)]
    · linarith only [ih, le_max_right (4*w*h p - dist y p) (peaks w h ps y)]

private theorem peaks_ge {X : Type*} [PseudoMetricSpace X] (w : ℝ)
    (h : X → ℝ) (ps : List X) (p : X) (hp : p ∈ ps) (x : X) :
    4*w*h p - dist x p ≤ peaks w h ps x := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    rcases List.mem_cons.mp hp with he | hm
    · subst p
      exact le_max_left ..
    · exact (ih hm).trans (le_max_right ..)

private theorem peaks_zero {X : Type*} [PseudoMetricSpace X] (w : ℝ)
    (h : X → ℝ) (ps : List X) (y : X) (hout : ∀ q ∈ ps, 4*w*h q ≤ dist y q) :
    peaks w h ps y = 0 := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    have hz := hout q (by simp)
    have ht := ih (fun p hm => hout p (List.mem_cons_of_mem _ hm))
    rw [peaks, ht, max_eq_right (sub_nonpos.mpr hz)]

theorem finite_detector {S : Set RealL2} [Fintype S] {b : ℕ} (hb : DoublingAtMost S b)
    (h : S → ℝ) (hh : ∀ x, 0 ≤ h x) (hlip : ∀ x y, h x - h y ≤ 2 * dist x y)
    (w : ℝ) (hw : 0 < w) (hsmall : w ≤ 1/32) (n : ℕ)
    (hn : 320 ≤ (2 : ℝ)^n * w) :
    ∃ u : S → Fin (b^n+1) → ℝ, (∀ x y j, dist (u x j) (u y j) ≤ dist x y) ∧
      ∀ x y, 0 < h x → h y ≤ h x → h x ≤ 2*h y →
        16*w*h x ≤ dist x y → dist x y ≤ 4*h x →
        ∃ j, w * dist x y ≤ 2 * dist (u x j) (u y j) := by
  classical
  let A := Finset.univ.filter (fun x : S => 0 < h x)
  have hA (x : S) (hx : x ∈ A) : 0 < h x := (Finset.mem_filter.mp hx).2
  obtain ⟨N, col, sub, cover, range_col, color⟩ := colored_sites hb h hh A hA w hw n hn
  let sites (t : Fin (b^n+1)) := (N.filter (fun p => col p = t.val)).toList
  have mem (q : S) (t : Fin (b^n+1)) : q ∈ sites t ↔ q ∈ N ∧ col q = t.val := by
    simp [sites]
  let u (x : S) (t : Fin (b^n+1)) := peaks w h (sites t) x
  refine ⟨u, ?_, ?_⟩
  · intro x y t
    rw [Real.dist_eq]
    have H := peaks_move w h (sites t) x y
    have K := peaks_move w h (sites t) y x
    rw [dist_comm y x] at K
    change |peaks w h (sites t) x - peaks w h (sites t) y| ≤ dist x y
    exact abs_le.mpr ⟨by linarith only [K], by linarith only [H]⟩
  intro x y hx hy hcomp hdlo hdhi
  obtain ⟨p, hp, hnear⟩ := cover x (by simp [A, hx])
  let t : Fin (b^n+1) := ⟨col p, range_col p hp⟩
  have hpt : p ∈ sites t := (mem p t).mpr ⟨hp, rfl⟩
  have wx := mul_le_mul_of_nonneg_right hsmall hx.le
  have hpup := hlip p x
  rw [dist_comm p x] at hpup
  have pl : 3*h x/4 ≤ h p := by linarith only [hlip x p, hnear, wx, hx]
  have pu : h p ≤ 2*h x := by linarith only [hpup, hnear, wx, hx]
  have zeroY : u y t = 0 := by
    apply peaks_zero
    intro q hqt
    obtain ⟨hq, hcol⟩ := (mem q t).mp hqt
    have qp := hA q (sub hq)
    have wq := mul_le_mul_of_nonneg_right hsmall qp.le
    by_contra! close
    have hqy := hlip q y
    rw [dist_comm q y] at hqy
    have ql : h x ≤ 3*h q := by linarith only [hlip y q, close, wq, hcomp, qp]
    have qu : h q ≤ 2*h x := by linarith only [hqy, close, wq, hy, hx]
    have tri := dist_triangle p x q
    rw [dist_comm p x] at tri
    have dpq : dist p q ≤ 5*h x := by
      linarith only [tri, dist_triangle x y q, hnear, wx, hdhi, close, wq, qu, hx]
    have epq : p = q := color p hp q hq hcol.symm
      ⟨by linarith only [pu, ql, hx], by linarith only [qu, pl, hx],
       by linarith only [dpq, pl, hx], by linarith only [dpq, ql, hx]⟩
    subst q
    have ht := dist_triangle x p y
    rw [dist_comm p y] at ht
    linarith only [ht, hnear, close, hdlo, mul_le_mul_of_nonneg_left pu hw.le,
      mul_pos hw hx]
  have large := peaks_ge w h (sites t) p hpt x
  change 4*w*h p - dist x p ≤ u x t at large
  refine ⟨t, ?_⟩
  rw [Real.dist_eq, zeroY, sub_zero]
  linarith only [le_abs_self (u x t), large, hnear,
    mul_le_mul_of_nonneg_left pl hw.le, mul_le_mul_of_nonneg_left hdhi hw.le]

noncomputable def height {E : Type*} [PseudoMetricSpace E] {S : Set E}
    (π : S → E) (x : S) : ℝ := dist (x : E) (π x)

noncomputable def residual {E V I : Type*} [Sub V] {S : Set E}
    (π : S → E) (i : S → I) (F : I → E → V) (x : S) : V :=
  F (i x) x - F (i x) (π x)

private theorem four_vectors {V : Type*} [NormedAddCommGroup V] (a b c d : V) :
    dist (a-b) (c-d) ≤ dist a c + dist b d ∧
    dist a c ≤ dist (a-b) (c-d) + dist b d := by
  simp only [dist_eq_norm]
  constructor
  · calc
      _ = ‖(a-c) - (b-d)‖ := by congr 1 <;> abel
      _ ≤ _ := norm_sub_le ..
  · calc
      _ = ‖((a-b)-(c-d)) + (b-d)‖ := by congr 1 <;> abel
      _ ≤ _ := norm_add_le ..

theorem own_extension_bounds {E V I : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup V] {S : Set E}
    (π : S → E) (i : S → I) (F : I → E → V) (C D : ℝ)
    (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hp : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hext : ∀ j u v, dist (F j u) (F j v) ≤ D * dist u v)
    (hchart : ∀ x y : S, i x = i y → dist x y ≤ dist (F (i x) x) (F (i x) y))
    (hsep : ∀ x y, i x ≠ i y → max (height π x) (height π y) ≤ C * dist x y) :
    (∀ x y, height π x - height π y ≤ 2 * dist x y) ∧
    (∀ x y, dist x y ≤ height π x + dist (π x) (π y) + height π y) ∧
    (∀ x, ‖residual π i F x‖ ≤ D * height π x) ∧
    (∀ x y, i x = i y → dist x y ≤
      dist (residual π i F x) (residual π i F y) + D * dist (π x) (π y)) ∧
    (∀ x y, dist (residual π i F x) (residual π i F y) ≤ 2*D*C * dist x y) := by
  have size (x : S) : ‖residual π i F x‖ ≤ D * height π x := by
    simpa only [residual, height, dist_eq_norm] using hext (i x) (x : E) (π x)
  have same (x y : S) (he : i x = i y) :
      dist (residual π i F x) (residual π i F y) ≤
          dist (F (i x) x) (F (i x) y) + dist (F (i x) (π x)) (F (i x) (π y)) ∧
      dist (F (i x) x) (F (i x) y) ≤
          dist (residual π i F x) (residual π i F y) + dist (F (i x) (π x)) (F (i x) (π y)) := by
    simpa only [residual, ← he] using
      four_vectors (F (i x) x) (F (i x) (π x)) (F (i x) y) (F (i x) (π y))
  refine ⟨?_, ?_, size, ?_, ?_⟩
  · intro x y
    have H := dist_triangle (x : E) (y : E) (π x)
    have J := dist_triangle (y : E) (π y) (π x)
    rw [dist_comm (π y) (π x)] at J
    change dist (x : E) (π x) - dist (y : E) (π y) ≤ 2 * dist (x : E) (y : E)
    have K : dist (π x) (π y) ≤ dist (x : E) (y : E) := hp x y
    linarith
  · intro x y
    have H := dist_triangle (x : E) (π x) (y : E)
    have J := dist_triangle (π x) (π y) (y : E)
    rw [dist_comm (π y) (y : E)] at J
    change dist (x : E) (y : E) ≤ dist (x : E) (π x) + dist (π x) (π y) + dist (y : E) (π y)
    linarith
  · intro x y he
    exact (hchart x y he).trans (((same x y he).2).trans
      (add_le_add (le_refl _) (hext (i x) (π x) (π y))))
  · intro x y
    by_cases he : i x = i y
    · have H : dist (F (i x) (x : E)) (F (i x) (y : E)) ≤ D * dist x y :=
        hext (i x) x y
      have K := (hext (i x) (π x) (π y)).trans (mul_le_mul_of_nonneg_left (hp x y) hD)
      have J := mul_le_mul_of_nonneg_right hC (mul_nonneg hD (dist_nonneg : 0 ≤ dist x y))
      nlinarith only [(same x y he).1, H, K, J]
    · have H := hsep x y he
      have A := mul_le_mul_of_nonneg_left ((le_max_left ..).trans H) hD
      have B := mul_le_mul_of_nonneg_left ((le_max_right ..).trans H) hD
      have J : dist (residual π i F x) (residual π i F y) ≤
          ‖residual π i F x‖ + ‖residual π i F y‖ := by
        rw [dist_eq_norm]
        exact norm_sub_le ..
      nlinarith only [A, B, J, size x, size y]

private theorem eucl_sq {J : Type*} [Fintype J] (x y : EuclideanSpace ℝ J) :
    dist x y ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem unsquare {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! hn
  have hp : 0 < x+y := by linarith
  nlinarith only [h, mul_pos (sub_pos.mpr hn) hp]

set_option maxHeartbeats 1600000 in
theorem finite_spine_chart {S : Set RealL2} [Fintype S] {b n m k : ℕ} {I : Type*}
    (hb : DoublingAtMost S b) (π : S → RealL2) (i : S → I)
    (s : S → EuclideanSpace ℝ (Fin m)) (F : I → RealL2 → EuclideanSpace ℝ (Fin k))
    (C D K : ℝ) (hC : 2 ≤ C) (hD : 0 ≤ D) (hn : 5120*C ≤ (2:ℝ)^n)
    (hp : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hs : ∀ x y, dist (π x) (π y) ≤ dist (s x) (s y) ∧ dist (s x) (s y) ≤ K * dist x y)
    (hext : ∀ j u v, dist (F j u) (F j v) ≤ D * dist u v)
    (hchart : ∀ x y : S, i x = i y → dist x y ≤ dist (F (i x) x) (F (i x) y))
    (hsep : ∀ x y, i x ≠ i y → max (height π x) (height π y) ≤ C * dist x y) :
    ∃ f : S → EuclideanSpace ℝ (Fin (m+(k+(1+(b^n+1))))), ∀ x y,
      dist x y ≤ max (D+1) (32*C) * dist (f x) (f y) ∧
      dist (f x) (f y) ≤ Real.sqrt (K^2+(2*D*C)^2+4+((b^n+1 : ℕ) : ℝ)) * dist x y := by
  classical
  let h := height π
  let g := residual π i F
  have cp : 0 < C := by linarith
  have den : 0 < 16*C := by positivity
  let w : ℝ := 1/(16*C)
  have hw : 0 < w := div_pos one_pos den
  have wsmall : w ≤ 1/32 :=
    (div_le_div_iff₀ den (by norm_num : (0:ℝ) < 32)).mpr (by linarith only [hC])
  have wc : w*(16*C) = 1 := div_mul_cancel₀ 1 den.ne'
  have pack : 320 ≤ (2:ℝ)^n*w := by
    change 320 ≤ (2:ℝ)^n*(1/(16*C))
    rw [mul_one_div]
    exact (le_div_iff₀ den).mpr (by linarith only [hn])
  obtain ⟨hmove, path, _, same, gup⟩ := own_extension_bounds π i F C D
    (by linarith only [hC]) hD hp hext hchart hsep
  obtain ⟨u, hu, detect⟩ := finite_detector hb h (fun _ => dist_nonneg)
    hmove w hw wsmall n pack
  let B : ℕ := b^n+1
  let J := Fin m ⊕ (Fin k ⊕ (Unit ⊕ Fin B))
  have card : Fintype.card J = m+(k+(1+B)) := by simp [J]
  let e : Fin (m+(k+(1+B))) ≃ J := (finCongr card.symm).trans (Fintype.equivFin J).symm
  let v (x : S) : J → ℝ := Sum.elim (fun j => s x j)
    (Sum.elim (fun j => g x j) (Sum.elim (fun _ => h x) (u x)))
  let f (x : S) : EuclideanSpace ℝ (Fin (m+(k+(1+B)))) :=
    WithLp.toLp 2 (fun j => v x (e j))
  have energy (x y : S) :
      dist (f x) (f y)^2 = dist (s x) (s y)^2 +
        (dist (g x) (g y)^2 + ((h x - h y)^2 + ∑ j, dist (u x j) (u y j)^2)) := by
    calc
      dist (f x) (f y)^2 = ∑ j, dist (v x (e j)) (v y (e j))^2 := eucl_sq (f x) (f y)
      _ = ∑ j : J, dist (v x j) (v y j)^2 :=
        e.sum_comp (fun j => dist (v x j) (v y j)^2)
      _ = _ := by simp [v, J, Fintype.sum_sum_type, eucl_sq, Real.dist_eq, sq_abs]
  let T : ℝ := max (D+1) (32*C)
  have hTD : D+1 ≤ T := le_max_left .. 
  have hTC : 32*C ≤ T := le_max_right ..
  have hT8 : 8 ≤ T := by linarith only [hTC, hC]
  have ordered (x y : S) (hxy : h y ≤ h x) : dist x y ≤ T * dist (f x) (f y) := by
    have eng := energy x y
    have nn : 0 ≤ dist (f x) (f y) := dist_nonneg
    have sm : 0 ≤ ∑ j, dist (u x j) (u y j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have S' : dist (π x) (π y) ≤ dist (f x) (f y) :=
      (hs x y).1.trans (unsquare nn (by linarith only
        [eng, sm, sq_nonneg (dist (g x) (g y)), sq_nonneg (h x-h y)]))
    have G : dist (g x) (g y) ≤ dist (f x) (f y) := unsquare nn (by linarith only
      [eng, sm, sq_nonneg (dist (s x) (s y)), sq_nonneg (h x-h y)])
    have H : h x-h y ≤ dist (f x) (f y) := unsquare nn (by linarith only
      [eng, sm, sq_nonneg (dist (s x) (s y)), sq_nonneg (dist (g x) (g y))])
    have big := mul_le_mul_of_nonneg_right hT8 nn
    by_cases he : i x = i y
    · have loc : dist x y ≤ dist (g x) (g y) + D*dist (π x) (π y) := same x y he
      nlinarith only [loc, G, mul_le_mul_of_nonneg_left S' hD,
        mul_le_mul_of_nonneg_right hTD nn]
    by_cases short : dist x y ≤ 2*dist (π x) (π y)
    · linarith only [short, S', big, nn]
    have path' : dist x y ≤ h x + dist (π x) (π y) + h y := path x y
    have hd : dist x y ≤ 4*h x := by linarith only [short, path', hxy]
    have hx : 0 < h x := by linarith only [hd, short, dist_nonneg (x := π x) (y := π y)]
    by_cases hc : h x ≤ 2*h y
    · have sep : h x ≤ C*dist x y := (le_max_left ..).trans (hsep x y he)
      have lo : 16*w*h x ≤ dist x y := calc
        _ ≤ 16*w*(C*dist x y) := mul_le_mul_of_nonneg_left sep (by positivity)
        _ = (w*(16*C))*dist x y := by ring
        _ = _ := by rw [wc, one_mul]
      obtain ⟨j, hj⟩ := detect x y hx hxy hc lo hd
      have term : dist (u x j) (u y j)^2 ≤ ∑ l, dist (u x l) (u y l)^2 :=
        Finset.single_le_sum (fun l _ => sq_nonneg (dist (u x l) (u y l))) (Finset.mem_univ j)
      have uj : dist (u x j) (u y j) ≤ dist (f x) (f y) := unsquare nn (by linarith only
        [eng, term, sq_nonneg (dist (s x) (s y)), sq_nonneg (dist (g x) (g y)),
         sq_nonneg (h x-h y)])
      calc
        dist x y = (w*(16*C))*dist x y := by rw [wc, one_mul]
        _ = (16*C)*(w*dist x y) := by ring
        _ ≤ (16*C)*(2*dist (u x j) (u y j)) := mul_le_mul_of_nonneg_left hj den.le
        _ = (32*C)*dist (u x j) (u y j) := by ring
        _ ≤ (32*C)*dist (f x) (f y) := mul_le_mul_of_nonneg_left uj (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hTC nn
    · linarith only [hd, hc, H, big]
  refine ⟨f, ?_⟩
  intro x y
  constructor
  · rcases le_total (h y) (h x) with H | H
    · exact ordered x y H
    · rw [dist_comm x y, dist_comm (f x) (f y)]
      exact ordered y x H
  · have rev : h y - h x ≤ 2*dist x y := by
      simpa only [dist_comm y x] using hmove y x
    have fw : h x - h y ≤ 2*dist x y := hmove x y
    have habs : |h x-h y| ≤ 2*dist x y := abs_le.mpr ⟨by linarith only [rev], fw⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    have sg := pow_le_pow_left₀ dist_nonneg (hs x y).2 2
    have rg : dist (g x) (g y)^2 ≤ (2*D*C*dist x y)^2 :=
      pow_le_pow_left₀ dist_nonneg (gup x y) 2
    have sumcap : ∑ j, dist (u x j) (u y j)^2 ≤ (B:ℝ)*dist x y^2 := calc
      _ ≤ ∑ _j : Fin B, dist x y^2 := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ dist_nonneg (hu x y j) 2
      _ = _ := by simp [nsmul_eq_mul]
    have rad : 0 ≤ K^2+(2*D*C)^2+4+(B:ℝ) := by positivity
    apply unsquare (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
    rw [mul_pow, Real.sq_sqrt rad, energy]
    nlinarith only [hsq, sg, rg, sumcap]

end SpineAssembly



end Problem
