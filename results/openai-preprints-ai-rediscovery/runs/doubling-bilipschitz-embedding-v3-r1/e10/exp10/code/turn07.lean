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

namespace EscapeComplete

variable {X I K : Type*}

inductive Route (w : X → X → ℝ) : X → X → ℝ → Prop
  | edge (x y : X) : Route w x y (w x y)
  | join {x y z : X} {s t : ℝ} :
      Route w x y s → Route w y z t → Route w x z (s+t)

noncomputable def chainQ (w : X → X → ℝ) (x y : X) : ℝ :=
  sInf {c | Route w x y c}

theorem chainQ_spec (w : X → X → ℝ) (hn : ∀ x y, 0 ≤ w x y)
    (hd : ∀ x, w x x = 0) (hs : ∀ x y, w x y = w y x) :
    (∀ x y, 0 ≤ chainQ w x y) ∧ (∀ x, chainQ w x x = 0) ∧
    (∀ x y, chainQ w x y = chainQ w y x) ∧
    (∀ x y z, chainQ w x z ≤ chainQ w x y + chainQ w y z) ∧
    (∀ x y, chainQ w x y ≤ w x y) := by
  have pos {x y : X} {s : ℝ} (H : Route w x y s) : 0 ≤ s := by
    induction H with
    | edge x y => exact hn x y
    | join _ _ A B => exact add_nonneg A B
  have rev {x y : X} {s : ℝ} (H : Route w x y s) : Route w y x s := by
    induction H with
    | edge x y => simpa only [hs y x] using (Route.edge y x : Route w y x (w y x))
    | @join x y z s t _ _ A B => simpa only [add_comm t s] using Route.join B A
  have low {x y : X} {s : ℝ} (H : Route w x y s) : chainQ w x y ≤ s := by
    apply csInf_le _ H
    exact ⟨0, fun c hc => pos hc⟩
  have greatest {x y : X} {a : ℝ} (H : ∀ c, Route w x y c → a ≤ c) :
      a ≤ chainQ w x y :=
    le_csInf ⟨_, Route.edge x y⟩ H
  have nn (x y : X) : 0 ≤ chainQ w x y := greatest (fun _ hc => pos hc)
  have direct (x y : X) : chainQ w x y ≤ w x y := low (Route.edge x y)
  have flip (x y : X) : chainQ w x y ≤ chainQ w y x :=
    greatest (fun _ hc => low (rev hc))
  refine ⟨nn, fun x => le_antisymm ((direct x x).trans (hd x).le) (nn x x),
    fun x y => le_antisymm (flip x y) (flip y x), ?_, direct⟩
  intro x y z
  apply sub_le_iff_le_add.mp
  apply greatest
  intro a ha
  apply sub_le_iff_le_add.mpr
  rw [add_comm a]
  apply sub_le_iff_le_add.mp
  apply greatest
  intro b hb
  linarith only [low (Route.join ha hb)]

noncomputable def cut (h : ℝ) (q : X → X → ℝ) (B : Set X) (x : X) : ℝ :=
  sInf (insert h ((fun z => q x z) '' B))

theorem cut_lower {h v : ℝ} {q : X → X → ℝ} {B : Set X} {x : X}
    (hv : v ≤ h) (hz : ∀ z ∈ B, v ≤ q x z) : v ≤ cut h q B x := by
  apply le_csInf ⟨h, Set.mem_insert _ _⟩
  intro t ht
  rcases Set.mem_insert_iff.mp ht with rfl | ⟨z, hB, rfl⟩
  · exact hv
  · exact hz z hB

theorem cut_upper {h : ℝ} {q : X → X → ℝ} (hh : 0 ≤ h)
    (hq : ∀ x z, 0 ≤ q x z) (B : Set X) (x : X) :
    cut h q B x ≤ h ∧ ∀ z ∈ B, cut h q B x ≤ q x z := by
  have hb : BddBelow (insert h ((fun z => q x z) '' B)) := by
    refine ⟨0, ?_⟩
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ⟨z, _, rfl⟩
    · exact hh
    · exact hq x z
  exact ⟨csInf_le hb (Set.mem_insert _ _),
    fun z hz => csInf_le hb (Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩)⟩

theorem colored_cut {C : Type*} [PseudoMetricSpace X] (h : ℝ) (hh : 0 < h)
    (q : X → X → ℝ) (hq : ∀ x z, 0 ≤ q x z) (hself : ∀ x, q x x = 0)
    (hsym : ∀ x y, q x y = q y x)
    (htri : ∀ x y z, q x z ≤ q x y + q y z)
    (E : X → ℝ) (hcap : ∀ x, E x ≤ h)
    (hesc : ∀ x z, h / 8 ≤ dist x z → E x ≤ q x z)
    (site : C → X) (col : C → K)
    (hnet : ∀ x, ∃ c, dist x (site c) ≤ h / 8)
    (hsep : ∀ c c', c ≠ c' → col c = col c' → 3*h ≤ dist (site c) (site c')) :
    ∃ G : K → X → ℝ,
      (∀ k x y, |G k x - G k y| ≤ h ∧ |G k x - G k y| ≤ q x y) ∧
      ∀ x y, h ≤ dist x y → dist x y < 2*h →
        ∃ k, max (E x) (E y) ≤ |G k x - G k y| := by
  let B (k : K) : Set X := {z | ∀ c, col c = k → h/4 ≤ dist z (site c)}
  let G (k : K) (x : X) := cut h q (B k) x
  have lo (k : K) (x : X) : 0 ≤ G k x := cut_lower hh.le (fun z _ => hq x z)
  have hi (k : K) (x : X) := cut_upper hh.le hq (B k) x
  have delta (k : K) (x y : X) : G k x - q x y ≤ G k y := by
    apply cut_lower
    · have H : G k x ≤ h := (hi k x).1
      linarith [hq x y]
    · intro z hz
      have H : G k x ≤ q x z := (hi k x).2 z hz
      linarith [htri x y z]
  have detect (x y : X) (L : h ≤ dist x y) (U : dist x y < 2*h) :
      ∃ k, E x ≤ |G k x - G k y| := by
    obtain ⟨c, hc⟩ := hnet x
    have hy : y ∈ B (col c) := by
      intro c' hc'
      by_cases he : c' = c
      · subst c'
        have T := dist_triangle x (site c) y
        rw [dist_comm (site c) y] at T
        linarith
      · have A := dist_triangle (site c) x (site c')
        rw [dist_comm (site c) x] at A
        linarith [dist_triangle x y (site c'), hsep c c' (Ne.symm he) hc'.symm]
    have zero : G (col c) y = 0 := by
      apply le_antisymm _ (lo _ _)
      exact ((hi (col c) y).2 y hy).trans (hself y).le
    have lower : E x ≤ G (col c) x := by
      apply cut_lower (hcap x)
      intro z hz
      apply hesc
      have Z : h/4 ≤ dist z (site c) := hz c rfl
      have T := dist_triangle z x (site c)
      rw [dist_comm z x] at T
      linarith
    refine ⟨col c, ?_⟩
    rw [zero, sub_zero, abs_of_nonneg (lo _ _)]
    exact lower
  refine ⟨G, ?_, ?_⟩
  · intro k x y
    have Hx : G k x ≤ h := (hi k x).1
    have Hy : G k y ≤ h := (hi k y).1
    have A := delta k x y
    have D := delta k y x
    rw [hsym y x] at D
    exact ⟨abs_le.mpr ⟨by linarith [lo k x], by linarith [lo k y]⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · intro x y L U
    rcases le_total (E y) (E x) with H | H
    · simpa only [max_eq_left H] using detect x y L U
    · rw [dist_comm x y] at L U
      simpa only [max_eq_right H, abs_sub_comm (G _ y) (G _ x)] using detect y x L U

private theorem finite_net [PseudoMetricSpace X]
    (r : ℝ) (hr : 0 ≤ r) (A : Finset X) :
    ∃ T : Finset X,
      (∀ x ∈ A, ∃ c ∈ T, dist x c ≤ r) ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → r ≤ dist u v := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a A _ ih =>
    obtain ⟨T, cover, sep⟩ := ih
    by_cases H : ∃ c ∈ T, dist a c ≤ r
    · refine ⟨T, ?_, sep⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact H
      · exact cover x hx
    · have far (c : X) (hc : c ∈ T) : r ≤ dist a c :=
        (lt_of_not_ge (fun bad => H ⟨c, hc, bad⟩)).le
      refine ⟨insert a T, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨x, Finset.mem_insert_self .., by simpa using hr⟩
        · obtain ⟨c, hc, hc'⟩ := cover x hx
          exact ⟨c, Finset.mem_insert_of_mem hc, hc'⟩
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with hu | hu
        · subst u
          exact far v ((Finset.mem_insert.mp hv).resolve_left huv.symm)
        · rcases Finset.mem_insert.mp hv with hv | hv
          · subst v
            rw [dist_comm]
            exact far u hu
          · exact sep u hu v hv huv

theorem colored_net {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) (h : ℝ) (hh : 0 < h) :
    ∃ T : Finset S, ∃ col : T → Fin (b^6),
      (∀ x : S, ∃ c : T, dist x (c : S) ≤ h/8) ∧
      ∀ c c' : T, c ≠ c' → col c = col c' → 3*h ≤ dist (c : S) (c' : S) := by
  classical
  obtain ⟨T, cover, sep⟩ := finite_net (h/8) (by positivity) (Finset.univ : Finset S)
  have color (A : Finset S) (hA : A ⊆ T) :
      ∃ f : S → ℕ, (∀ z ∈ A, f z < b^6) ∧
        ∀ u ∈ A, ∀ v ∈ A, u ≠ v → dist u v < 3*h → f u ≠ f v := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert a A ha ih =>
      have subA : A ⊆ T := fun z hz => hA (Finset.mem_insert_of_mem hz)
      obtain ⟨f, bound, diff⟩ := ih subA
      let close := A.filter (fun z => dist z a < 3*h)
      have inA {z : S} (hz : z ∈ close) : z ∈ A := (Finset.mem_filter.mp hz).1
      have inside : insert a close ⊆ T := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hA (Finset.mem_insert_self ..)
        · exact subA (inA hz)
      have pack : (insert a close).card ≤ b^6 := by
        apply prism_pack_labels hb (fun z : S => z) (h/16) (by positivity) 6 a (insert a close)
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · simp only [dist_self]
            positivity
          · have H : dist z a < 3*h := (Finset.mem_filter.mp hz).2
            linarith only [H, hh]
        · intro u hu v hv huv
          linarith only [sep u (inside hu) v (inside hv) huv]
      have na : a ∉ close := fun hz => ha (inA hz)
      have card : close.card + 1 ≤ b^6 := by simpa [na] using pack
      have missing : ∃ j ∈ Finset.range (b^6), j ∉ close.image f := by
        by_contra no
        have sub : Finset.range (b^6) ⊆ close.image f := by
          intro j hj
          by_contra bad
          exact no ⟨j, hj, bad⟩
        have L : (Finset.range (b^6)).card ≤ close.card :=
          (Finset.card_le_card sub).trans Finset.card_image_le
        rw [Finset.card_range] at L
        omega
      obtain ⟨j, hj, miss⟩ := missing
      have fresh (z : S) (hz : z ∈ A) (hn : dist z a < 3*h) : j ≠ f z :=
        fun he => miss (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hn⟩, he.symm⟩)
      let F (z : S) := if z = a then j else f z
      refine ⟨F, ?_, ?_⟩
      · intro z hz
        by_cases he : z = a
        · simpa [F, he] using Finset.mem_range.mp hj
        · simpa [F, he] using bound z ((Finset.mem_insert.mp hz).resolve_left he)
      · intro u hu v hv huv near
        by_cases he : u = a
        · subst u
          have ne : v ≠ a := huv.symm
          have hz := (Finset.mem_insert.mp hv).resolve_left ne
          simpa [F, ne] using fresh v hz (by rwa [dist_comm])
        · have hz := (Finset.mem_insert.mp hu).resolve_left he
          by_cases he' : v = a
          · subst v
            simpa [F, he] using (fresh u hz near).symm
          · have hw := (Finset.mem_insert.mp hv).resolve_left he'
            simpa [F, he, he'] using diff u hz v hw huv near
  obtain ⟨f, hf, diff⟩ := color T (fun _ hx => hx)
  let col (c : T) : Fin (b^6) := ⟨f c, hf c c.property⟩
  refine ⟨T, col, ?_, ?_⟩
  · intro x
    obtain ⟨c, hc, near⟩ := cover x (Finset.mem_univ _)
    exact ⟨⟨c, hc⟩, near⟩
  · intro c c' ne eq
    apply le_of_not_gt
    intro near
    exact diff c c.property c' c'.property (fun he => ne (Subtype.ext he)) near
      (congrArg Fin.val eq)

private theorem envelope (d ρ : ℝ) (hd : 0 ≤ d) (hρ : ρ < 1)
    (h t a : ℕ → ℝ) (n : ℕ) (hh : ∀ i, 0 ≤ h i) (ht : ∀ i, 0 ≤ t i)
    (step : ∀ i, h (i+1) = 2*h i) (decay : ∀ i, t (i+1) = ρ*t i)
    (cross : ∀ i, d ≤ h i → t i ≤ d)
    (small : ∀ i < n, a i ≤ h i) (large : ∀ i < n, a i ≤ t i) :
    (∑ i ∈ Finset.range n, a i) ≤ (2 + 1/(1-ρ))*d := by
  let cap := 2*d + d/(1-ρ)
  let B (i : ℕ) := if h i ≤ d then h i else cap - t i/(1-ρ)
  have den : 0 < 1-ρ := sub_pos.mpr hρ
  have caplo : 2*d ≤ cap := by
    dsimp [cap]
    linarith only [div_nonneg hd den.le]
  have high (i : ℕ) (hi : d ≤ h i) : 2*d ≤ cap - t i/(1-ρ) := by
    dsimp [cap]
    linarith only [div_le_div_of_nonneg_right (cross i hi) den.le]
  have base : 0 ≤ B 0 := by
    dsimp [B]
    split_ifs with hi
    · exact hh 0
    · linarith only [hd, high 0 (le_of_not_ge hi)]
  have paid (m : ℕ) (hm : m ≤ n) : (∑ i ∈ Finset.range m, a i) ≤ B m := by
    induction m with
    | zero => simpa using base
    | succ m ih =>
      have lt : m < n := by omega
      have prev := ih lt.le
      rw [Finset.sum_range_succ]
      by_cases last : h (m+1) ≤ d
      · have first : h m ≤ d := by linarith only [step m, last, hh m]
        simp only [B, if_pos first] at prev
        simp only [B, if_pos last]
        linarith only [prev, small m lt, step m]
      · simp only [B, if_neg last]
        by_cases first : h m ≤ d
        · simp only [B, if_pos first] at prev
          linarith only [prev, small m lt, first, high (m+1) (le_of_not_ge last)]
        · simp only [B, if_neg first] at prev
          have pay : t m/(1-ρ) - t (m+1)/(1-ρ) = t m := by
            rw [decay]
            field_simp [den.ne']
            <;> ring
          linarith only [prev, pay, large m lt]
  have top : B n ≤ cap := by
    dsimp [B]
    split_ifs with hi
    · linarith only [hi, hd, caplo]
    · linarith only [div_nonneg (ht n) den.le]
  calc
    _ ≤ B n := paid n le_rfl
    _ ≤ cap := top
    _ = _ := by dsimp [cap]; ring

noncomputable def glueConst (p : ℝ) : ℝ :=
  if p = 2 then 3 else 2 + 1/(1-(2:ℝ)^(1-p))

private theorem rho_lt {p : ℝ} (hp : 1 < p) : (2:ℝ)^(1-p) < 1 := calc
  _ < (2:ℝ)^(0:ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  _ = 1 := Real.rpow_zero _

theorem scalar_glue [PseudoMetricSpace X]
    (p : ℝ) (hp : 1 < p) (h : ℕ → ℝ) (hh : ∀ i, 0 < h i)
    (step : ∀ i, h (i+1) = 2*h i) (n : ℕ) (G : ℕ → X → ℝ)
    (osc : ∀ i < n, ∀ x y, |G i x - G i y| ≤ h i)
    (smooth : ∀ i < n, ∀ x y, |G i x - G i y| ≤ dist x y ^ p / h i ^ (p-1)) :
    ∀ x y, |(∑ i ∈ Finset.range n, G i x) - (∑ i ∈ Finset.range n, G i y)| ≤
      glueConst p * dist x y := by
  intro x y
  by_cases eq2 : p = 2
  · subst p
    simp only [glueConst, if_pos rfl]
    apply route_dyadic_scalar_glue n h hh step G osc ?_ x y
    intro i hi u v
    have H := smooth i hi u v
    rw [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one] at H
    convert H using 1 <;> norm_num
  rw [glueConst, if_neg eq2]
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  let ρ := (2:ℝ)^(1-p)
  let t (i : ℕ) := d^p / h i ^ (p-1)
  have ht (i : ℕ) : 0 ≤ t i :=
    div_nonneg (Real.rpow_nonneg hd _) (Real.rpow_nonneg (hh i).le _)
  have decay (i : ℕ) : t (i+1) = ρ*t i := by
    dsimp [t, ρ]
    rw [step, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hh i).le,
      show 1-p = -(p-1) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    have A := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (p-1)).ne'
    have B := (Real.rpow_pos_of_pos (hh i) (p-1)).ne'
    field_simp [A, B]
    <;> ring
  have cross (i : ℕ) (hi : d ≤ h i) : t i ≤ d := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (hh i) _)).mpr
    rcases eq_or_lt_of_le hd with hz | hpos
    · rw [← hz, Real.zero_rpow (by linarith : p ≠ 0), zero_mul]
    · calc
        d^p = d^((1:ℝ)+(p-1)) := by rw [show (1:ℝ)+(p-1) = p by ring]
        _ = d*d^(p-1) := by rw [Real.rpow_add hpos, Real.rpow_one]
        _ ≤ d*h i^(p-1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hi (by linarith)) hd
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact envelope d ρ hd (rho_lt hp) h t (fun i => |G i x - G i y|) n
    (fun i => (hh i).le) ht step decay cross
    (fun i hi => osc i hi x y) (fun i hi => smooth i hi x y)

private theorem aggregate [PseudoMetricSpace X] [Fintype K]
    (A : Finset I) (w : I → ℝ) (hw : ∀ j ∈ A, 0 ≤ w j)
    (x y : I → X) (n : ℕ) (level : I → ℕ) (hl : ∀ j ∈ A, level j < n)
    (G : ℕ → K → X → ℝ) (C M : ℝ) (hC : 0 < C)
    (glue : ∀ k (s : ℕ → ℝ), (∀ i, |s i| = 1) → ∀ u v : X,
      |(∑ i ∈ Finset.range n, s i * G i k u) -
       (∑ i ∈ Finset.range n, s i * G i k v)| ≤ C * dist u v)
    (hM : ∀ g : X → ℝ, (∀ u v, |g u - g v| ≤ dist u v) →
      (∑ j ∈ A, w j * |g (x j) - g (y j)|) ≤ M)
    (score : I → ℝ)
    (detect : ∀ j ∈ A, ∃ k : K,
      score j ≤ |G (level j) k (x j) - G (level j) k (y j)|) :
    (∑ j ∈ A, w j * score j) ≤ (Fintype.card K : ℝ) * (C*M) := by
  classical
  let v (k : K) (i : ℕ) (j : I) := G i k (x j) - G i k (y j)
  have single (k : K) : (∑ j ∈ A, w j * |v k (level j) j|) ≤ C*M := by
    obtain ⟨s, hs, pay⟩ := route_select_signs A w hw (v k) level n hl
    let F (z : X) := ∑ i ∈ Finset.range n, s i * G i k z
    have normed (u z : X) : |F u / C - F z / C| = |F u - F z| / C := by
      rw [← sub_div, abs_div, abs_of_pos hC]
    have lip (u z : X) : |F u / C - F z / C| ≤ dist u z := by
      rw [normed]
      exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using glue k s hs u z)
    have cap := hM (fun u => F u / C) lip
    simp only [normed, ← mul_div_assoc, ← Finset.sum_div] at cap
    have eqv (j : I) :
        (∑ i ∈ Finset.range n, s i * v k i j) = F (x j) - F (y j) := by
      simp only [F, v, mul_sub, Finset.sum_sub_distrib]
    apply pay.trans
    simp only [eqv]
    simpa only [mul_comm M C] using (div_le_iff₀ hC).mp cap
  calc
    _ ≤ ∑ j ∈ A, ∑ k : K, w j * |v k (level j) j| := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨k, hk⟩ := detect j hj
      have hk' : w j * score j ≤ w j * |v k (level j) j| :=
        mul_le_mul_of_nonneg_left hk (hw j hj)
      exact hk'.trans (Finset.single_le_sum
        (f := fun c : K => w j * |v c (level j) j|)
        (fun c _ => mul_nonneg (hw j hj) (abs_nonneg _)) (Finset.mem_univ k))
    _ = ∑ k : K, ∑ j ∈ A, w j * |v k (level j) j| := Finset.sum_comm
    _ ≤ ∑ _k : K, C*M := Finset.sum_le_sum (fun k _ => single k)
    _ = _ := by simp [nsmul_eq_mul]

noncomputable def escapeRatio [PseudoMetricSpace X] (p h : ℝ) (x : X) : ℝ :=
  cut 1 (fun u z : X => chainQ (fun v t : X => dist v t ^ p) u z / h^p)
    {z | h/8 ≤ dist x z} x

theorem finite_endpoint_escape {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) (p : ℝ) (hp : 1 < p)
    (A : Finset I) (w : I → ℝ) (hw : ∀ j ∈ A, 0 ≤ w j) (x y : I → S)
    (h : ℕ → ℝ) (hh : ∀ i, 0 < h i) (step : ∀ i, h (i+1) = 2*h i)
    (n : ℕ) (level : I → ℕ) (hl : ∀ j ∈ A, level j < n)
    (band : ∀ j ∈ A, h (level j) ≤ dist (x j) (y j) ∧ dist (x j) (y j) < 2*h (level j))
    (M : ℝ) (hM : ∀ g : S → ℝ, (∀ u v, |g u - g v| ≤ dist u v) →
      (∑ j ∈ A, w j * |g (x j) - g (y j)|) ≤ M) :
    (∑ j ∈ A, w j * dist (x j) (y j) *
      max (escapeRatio p (h (level j)) (x j)) (escapeRatio p (h (level j)) (y j))) ≤
        2 * ((b^6 : ℕ) : ℝ) * glueConst p * M := by
  classical
  let W (u v : S) := dist u v ^ p
  let Q := chainQ W
  obtain ⟨qnn, qdiag, qsym, qtri, qdir⟩ := chainQ_spec W
    (fun u v => Real.rpow_nonneg dist_nonneg p)
    (fun u => by simp [W, Real.zero_rpow (by linarith : p ≠ 0)])
    (fun u v => by dsimp [W]; rw [dist_comm])
  let R (i : ℕ) (u : S) := escapeRatio p (h i) u
  let den (i : ℕ) := h i ^ (p-1)
  have dpos (i : ℕ) : 0 < den i := Real.rpow_pos_of_pos (hh i) _
  have splitpow (i : ℕ) : h i ^ p = h i * den i := calc
    _ = h i ^ ((1:ℝ) + (p-1)) := by rw [show (1:ℝ)+(p-1) = p by ring]
    _ = _ := by rw [Real.rpow_add (hh i), Real.rpow_one]
  have nq (i : ℕ) (u z : S) : 0 ≤ Q u z / h i ^ p :=
    div_nonneg (qnn u z) (Real.rpow_nonneg (hh i).le p)
  have rnn (i : ℕ) (u : S) : 0 ≤ R i u :=
    cut_lower (by norm_num : (0:ℝ) ≤ 1) (fun z _ => nq i u z)
  have caps (i : ℕ) (u : S) : R i u ≤ 1 ∧
      ∀ z : S, h i/8 ≤ dist u z → R i u ≤ Q u z / h i ^ p :=
    cut_upper (by norm_num : (0:ℝ) ≤ 1) (nq i) {z | h i/8 ≤ dist u z} u
  have atScale (i : ℕ) : ∃ G : Fin (b^6) → S → ℝ,
      (∀ k u v, |G k u - G k v| ≤ h i ∧ |G k u - G k v| ≤ Q u v / den i) ∧
      ∀ u v : S, h i ≤ dist u v → dist u v < 2*h i →
        ∃ k, max (h i * R i u) (h i * R i v) ≤ |G k u - G k v| := by
    obtain ⟨T, col, net, sep⟩ := colored_net hb (h i) (hh i)
    apply colored_cut (h i) (hh i) (fun u v => Q u v / den i)
      (fun u v => div_nonneg (qnn u v) (dpos i).le)
      (fun u => by dsimp [Q]; rw [qdiag, zero_div])
      (fun u v => by dsimp [Q]; rw [qsym u v])
      (fun u v z => by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (qtri u v z) (dpos i).le)
      (fun u => h i * R i u) _ _ (fun c : T => (c : S)) col net sep
    · intro u
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (caps i u).1 (hh i).le
    · intro u z hz
      apply (le_div_iff₀ (dpos i)).mpr
      calc
        h i * R i u * den i = R i u * h i ^ p := by rw [splitpow]; ring
        _ ≤ Q u z := (le_div_iff₀ (Real.rpow_pos_of_pos (hh i) _)).mp ((caps i u).2 z hz)
  choose G regular detect using atScale
  let r (j : I) := max (R (level j) (x j)) (R (level j) (y j))
  have Cpos : 0 < glueConst p := by
    unfold glueConst
    split_ifs
    · norm_num
    · have H := sub_pos.mpr (rho_lt hp)
      positivity
  have paid : (∑ j ∈ A, w j * (h (level j) * r j)) ≤
      ((b^6 : ℕ) : ℝ) * (glueConst p * M) := by
    have witness (j : I) (hj : j ∈ A) :
        ∃ k, h (level j) * r j ≤ |G (level j) k (x j) - G (level j) k (y j)| := by
      obtain ⟨k, H⟩ := detect (level j) (x j) (y j) (band j hj).1 (band j hj).2
      refine ⟨k, ?_⟩
      rcases le_total (R (level j) (x j)) (R (level j) (y j)) with L | L
      · exact (by simpa only [r, max_eq_right L] using
          (le_max_right (h (level j) * R (level j) (x j)) _).trans H)
      · exact (by simpa only [r, max_eq_left L] using
          (le_max_left _ (h (level j) * R (level j) (y j))).trans H)
    have glue (k : Fin (b^6)) (s : ℕ → ℝ) (hs : ∀ i, |s i| = 1) :=
      scalar_glue p hp h hh step n (fun i z => s i * G i k z)
    have glued (k : Fin (b^6)) (s : ℕ → ℝ) (hs : ∀ i, |s i| = 1) :
        ∀ u v, |(∑ i ∈ Finset.range n, s i * G i k u) -
          (∑ i ∈ Finset.range n, s i * G i k v)| ≤ glueConst p * dist u v := by
      apply glue k s hs
      · intro i _ u v
        rw [← mul_sub, abs_mul, hs, one_mul]
        exact (regular i k u v).1
      · intro i _ u v
        rw [← mul_sub, abs_mul, hs, one_mul]
        exact (regular i k u v).2.trans (div_le_div_of_nonneg_right (qdir u v) (dpos i).le)
    simpa only [Fintype.card_fin] using aggregate A w hw x y n level hl G
      (glueConst p) M Cpos glued hM (fun j => h (level j) * r j) witness
  calc
    _ ≤ ∑ j ∈ A, 2 * (w j * (h (level j) * r j)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hr : 0 ≤ r j := (rnn _ _).trans (le_max_left _ _)
      have H := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (band j hj).2.le (hw j hj)) hr
      change w j * dist (x j) (y j) * r j ≤ _
      linarith only [H]
    _ = 2 * (∑ j ∈ A, w j * (h (level j) * r j)) := (Finset.mul_sum ..).symm
    _ ≤ 2 * (((b^6 : ℕ) : ℝ) * (glueConst p*M)) :=
      mul_le_mul_of_nonneg_left paid (by norm_num)
    _ = _ := by ring

end EscapeComplete



end Problem
