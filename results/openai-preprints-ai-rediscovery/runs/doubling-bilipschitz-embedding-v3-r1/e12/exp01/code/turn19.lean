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

namespace SparsePeel

theorem signed_peel_levels {X I : Type*} [PseudoMetricSpace X]
    (s : ℕ) (v : X → I → ℝ) (A : X → Finset I)
    (card : ∀ x, (A x).card ≤ s)
    (outside : ∀ x i, i ∉ A x → v x i = 0)
    (coord : ∀ x y i, |v x i - v y i| ≤ dist x y) :
    ∃ F : Option (Fin s × Bool) → X → ℝ,
      (∀ j x y, |F j x - F j y| ≤ dist x y) ∧
      ∀ x i, ∃ j, F j x = v x i := by
  classical
  let mag (x : X) (i : I) := |v x i|
  let band (x : X) (r : ℝ) := (A x).filter fun i => r ≤ mag x i
  let cand (k : Fin s) (x : X) := insert (0 : ℝ)
    (((A x).filter fun i => k.val < (band x (mag x i)).card).image (mag x))
  have ne (k : Fin s) (x : X) : (cand k x).Nonempty :=
    ⟨0, Finset.mem_insert_self ..⟩
  let top (k : Fin s) (x : X) := (cand k x).max' (ne k x)
  have nonneg (k : Fin s) (x : X) : 0 ≤ top k x :=
    Finset.le_max' _ _ (Finset.mem_insert_self ..)
  have tally (k : Fin s) (x : X) (hp : 0 < top k x) :
      k.val < (band x (top k x)).card := by
    have hm : top k x ∈ cand k x := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hm with he | hmem
    · exact (hp.ne' he).elim
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
      rw [← he]
      exact (Finset.mem_filter.mp hi).2
  have dominate (k : Fin s) (x : X) (r : ℝ) (hm : k.val < (band x r).card) :
      r ≤ top k x := by
    have hne : (band x r).Nonempty :=
      Finset.card_pos.mp ((Nat.zero_le k.val).trans_lt hm)
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (band x r) (mag x) hne
    have sub : band x r ⊆ band x (mag x i) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hmin j hj⟩
    have hgood : mag x i ∈ cand k x :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, hm.trans_le (Finset.card_le_card sub)⟩))
    exact (Finset.mem_filter.mp hi).2.trans (Finset.le_max' _ _ hgood)
  have magLip (x y : X) (i : I) : mag x i ≤ mag y i + dist x y := by
    have h := abs_add_le (v x i - v y i) (v y i)
    rw [sub_add_cancel] at h
    dsimp only [mag]
    linarith only [h, coord x y i]
  have shift (k : Fin s) (x y : X) : top k x ≤ top k y + dist x y := by
    by_cases close : dist x y < top k x
    · let r := top k x - dist x y
      have hr : 0 < r := sub_pos.mpr close
      have sub : band x (top k x) ⊆ band y r := by
        intro i hi
        have hmag : r ≤ mag y i := by
          dsimp only [r]
          linarith only [(Finset.mem_filter.mp hi).2, magLip x y i]
        apply Finset.mem_filter.mpr
        refine ⟨?_, hmag⟩
        by_contra h
        have hz : mag y i = 0 := by simp [mag, outside y i h]
        linarith only [hr, hmag, hz]
      have h := dominate k y r
        ((tally k x (dist_nonneg.trans_lt close)).trans_le (Finset.card_le_card sub))
      dsimp only [r] at h
      linarith only [h]
    · linarith only [le_of_not_gt close, nonneg k y]
  have lip (k : Fin s) (x y : X) : |top k x - top k y| ≤ dist x y := by
    have h := shift k y x
    rw [dist_comm y x] at h
    exact abs_le.mpr ⟨by linarith only [h], by linarith only [shift k x y]⟩
  have attained (x : X) (i : I) (hn : v x i ≠ 0) : ∃ k, top k x = mag x i := by
    have hi : i ∈ A x := by
      by_contra h
      exact hn (outside x i h)
    let G := (A x).filter fun j => mag x i < mag x j
    have hiG : i ∉ G := by simp [G]
    have sub : insert i G ⊆ band x (mag x i) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with he | hG
      · subst j
        exact Finset.mem_filter.mpr ⟨hi, le_rfl⟩
      · obtain ⟨hjA, hgt⟩ := Finset.mem_filter.mp hG
        exact Finset.mem_filter.mpr ⟨hjA, hgt.le⟩
    have count : G.card + 1 ≤ (band x (mag x i)).card := by
      simpa only [Finset.card_insert_of_notMem hiG] using Finset.card_le_card sub
    have cap : (band x (mag x i)).card ≤ s :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (card x)
    let k : Fin s := ⟨G.card, by omega⟩
    refine ⟨k, le_antisymm ?_ (dominate k x _ count)⟩
    by_contra! h
    have sub' : band x (top k x) ⊆ G := by
      intro j hj
      obtain ⟨hjA, hjm⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjA, h.trans_le hjm⟩
    have hk := tally k x ((abs_nonneg (v x i)).trans_lt h)
    exact (Nat.not_lt_of_ge (Finset.card_le_card sub')) hk
  let F : Option (Fin s × Bool) → X → ℝ
    | none => fun _ => 0
    | some (k, false) => top k
    | some (k, true) => fun x => -top k x
  refine ⟨F, ?_, ?_⟩
  · intro j x y
    rcases j with _ | ⟨k, b⟩
    · simp [F]
    · cases b with
      | false => exact lip k x y
      | true =>
        change |(-top k x) - (-top k y)| ≤ dist x y
        rw [neg_sub_neg, abs_sub_comm]
        exact lip k x y
  · intro x i
    by_cases hz : v x i = 0
    · exact ⟨none, hz.symm⟩
    obtain ⟨k, hk⟩ := attained x i hz
    change top k x = |v x i| at hk
    rcases lt_or_gt_of_ne hz with hn | hp
    · refine ⟨some (k, true), ?_⟩
      change -top k x = v x i
      rw [hk, abs_of_neg hn, neg_neg]
    · exact ⟨some (k, false), hk.trans (abs_of_pos hp)⟩

theorem peel_gap_dichotomy {J : Type*} (P Q : J → ℝ) (j k : J) :
    (∃ i, |P j - Q k| ≤ 4 * |P i - Q i|) ∨
      (3/4 : ℝ)*|P j - Q k| ≤ min |P j - P k| |Q j - Q k| ∧
      max |P j - P k| |Q j - Q k| ≤ (5/4 : ℝ)*|P j - Q k| := by
  by_cases H : ∃ i, |P j - Q k| ≤ 4 * |P i - Q i|
  · exact Or.inl H
  right
  have small (i : J) : 4 * |P i - Q i| < |P j - Q k| :=
    lt_of_not_ge (fun h => H ⟨i,h⟩)
  have loP := abs_sub_le (P j) (P k) (Q k)
  have loQ := abs_sub_le (P j) (Q j) (Q k)
  have hiP := abs_sub_le (P j) (Q k) (P k)
  rw [abs_sub_comm (Q k) (P k)] at hiP
  have hiQ := abs_sub_le (Q j) (P j) (Q k)
  rw [abs_sub_comm (Q j) (P j)] at hiQ
  exact ⟨le_min (by linarith only [loP, small k]) (by linarith only [loQ, small j]),
    max_le (by linarith only [hiP, small k]) (by linarith only [hiQ, small j])⟩

theorem flat_palette_chart {X J : Type*} [PseudoMetricSpace X] {m : ℕ}
    (F : J → X → ℝ) (lip : ∀ j x y, |F j x - F j y| ≤ dist x y)
    (A : ℝ) (hA : 0 < A)
    (cross : ∀ x y, ∃ j k, |F j x - F k y| ≤ dist x y ∧
      dist x y ≤ A * |F j x - F k y|)
    (nets : ∀ r : X → ℝ, (∀ x y, 8*(r x - r y) ≤ dist x y) →
      ∃ G : Fin m → X → ℝ, (∀ i x y, |G i x - G i y| ≤ dist x y) ∧
      ∀ x y, 0 < r x → r x ≤ r y → 8*r x ≤ dist x y → dist x y ≤ 32*A*r x →
        ∃ i, 2*r x ≤ |G i x - G i y|) :
    ∃ G : J ⊕ ((J × J) × Fin m) → X → ℝ,
      (∀ i x y, |G i x - G i y| ≤ dist x y) ∧
      ∀ x y, ∃ i, dist x y ≤ 16*A * |G i x - G i y| := by
  classical
  let r (p : J × J) (x : X) := |F p.1 x - F p.2 x| / 16
  have slow (p : J × J) (x y : X) : 8*(r p x - r p y) ≤ dist x y := by
    have h₁ := abs_sub_le (F p.1 x) (F p.1 y) (F p.2 x)
    have h₂ := abs_sub_le (F p.1 y) (F p.2 y) (F p.2 x)
    dsimp only [r]
    have h₃ := lip p.2 y x
    rw [dist_comm y x] at h₃
    linarith only [h₁, h₂, lip p.1 x y, h₃]
  choose B hB detect using fun p => nets (r p) (slow p)
  let G : J ⊕ ((J × J) × Fin m) → X → ℝ := Sum.elim F fun z => B z.1 z.2
  refine ⟨G, ?_, ?_⟩
  · intro i
    rcases i with j | ⟨p,t⟩
    · exact lip j
    · exact hB p t
  · intro x y
    obtain ⟨j, k, upper, lower⟩ := cross x y
    let d := |F j x - F k y|
    change d ≤ dist x y at upper
    change dist x y ≤ A*d at lower
    rcases peel_gap_dichotomy (fun i => F i x) (fun i => F i y) j k with ⟨i, hi⟩ | ⟨lo, hi⟩
    · refine ⟨Sum.inl i, ?_⟩
      change dist x y ≤ 16*A*|F i x - F i y|
      change d ≤ 4*|F i x - F i y| at hi
      linarith only [lower, mul_le_mul_of_nonneg_left hi hA.le,
        mul_nonneg hA.le (abs_nonneg (F i x - F i y))]
    · by_cases hd : d = 0
      · refine ⟨Sum.inl j, ?_⟩
        rw [hd, mul_zero] at lower
        exact lower.trans (by positivity)
      have hd' : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)
      have had : 0 ≤ A*d := mul_nonneg hA.le hd'.le
      let p : J × J := (j,k)
      have bounds (z : X) (hz : z = x ∨ z = y) :
          3*d/4 ≤ 16*r p z ∧ 16*r p z ≤ 5*d/4 := by
        rcases hz with rfl | rfl
        · dsimp only [r, p, d]
          constructor
          · linarith only [lo.trans (min_le_left ..)]
          · linarith only [(le_max_left ..).trans hi]
        · dsimp only [r, p, d]
          constructor
          · linarith only [lo.trans (min_le_right ..)]
          · linarith only [(le_max_right ..).trans hi]
      have useNet (z w : X) (eqd : dist z w = dist x y) (hz : z = x ∨ z = y)
          (ord : r p z ≤ r p w) : ∃ i, dist x y ≤ 16*A*|B p i z - B p i w| := by
        obtain ⟨lb, ub⟩ := bounds z hz
        have lu := mul_le_mul_of_nonneg_left lb hA.le
        obtain ⟨i, sep⟩ := detect p z w (by linarith only [lb, hd']) ord
          (by linarith only [eqd, upper, ub, hd'])
          (by linarith only [eqd, lower, lu, had])
        refine ⟨i, ?_⟩
        linarith only [lower, lu, mul_le_mul_of_nonneg_left sep hA.le, had]
      rcases le_total (r p x) (r p y) with h | h
      · obtain ⟨i, hdet⟩ := useNet x y rfl (Or.inl rfl) h
        exact ⟨Sum.inr (p,i), hdet⟩
      · obtain ⟨i, hdet⟩ := useNet y x (dist_comm y x) (Or.inr rfl) h
        rw [abs_sub_comm (B p i y) (B p i x)] at hdet
        exact ⟨Sum.inr (p,i), hdet⟩

theorem adaptive_net {X : Type*} [PseudoMetricSpace X] (A : Finset X)
    (r : X → ℝ) (hr : ∀ x ∈ A, 0 < r x)
    (slow : ∀ x y, 8 * (r x - r y) ≤ dist x y) :
    ∃ N : Finset X, N ⊆ A ∧
      (∀ x ∈ N, ∀ y ∈ N, x ≠ y → max (r x) (r y) ≤ dist x y) ∧
      ∀ x ∈ A, ∃ c ∈ N, dist x c ≤ 2*r x := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert x A hx ih =>
    obtain ⟨N, hN, sep, cov⟩ := ih (fun z hz => hr z (Finset.mem_insert_of_mem hz))
    have rx := hr x (Finset.mem_insert_self x A)
    by_cases H : ∃ c ∈ N, dist x c < max (r x) (r c)
    · obtain ⟨c, hc, hxc⟩ := H
      have near : dist x c ≤ 2*r x := by
        rcases le_total (r c) (r x) with h | h
        · rw [max_eq_left h] at hxc
          linarith
        · rw [max_eq_right h] at hxc
          have t := slow c x
          rw [dist_comm c x] at t
          linarith
      refine ⟨N, fun z hz => Finset.mem_insert_of_mem (hN hz), sep, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with he | hzA
      · subst z
        exact ⟨c, hc, near⟩
      · exact cov z hzA
    · have cross (c : X) (hc : c ∈ N) : max (r x) (r c) ≤ dist x c :=
        le_of_not_gt (fun h => H ⟨c, hc, h⟩)
      refine ⟨insert x N, Finset.insert_subset_insert _ hN, ?_, ?_⟩
      · intro z hz w hw hne
        rcases Finset.mem_insert.mp hz with he | hzN
        · subst z
          rcases Finset.mem_insert.mp hw with he | hwN
          · exact (hne he.symm).elim
          · exact cross w hwN
        · rcases Finset.mem_insert.mp hw with he | hwN
          · subst w
            rw [max_comm (r z) (r x), dist_comm z x]
            exact cross z hzN
          · exact sep z hzN w hwN hne
      · intro z hz
        rcases Finset.mem_insert.mp hz with he | hzA
        · subst z
          exact ⟨x, Finset.mem_insert_self .., by simpa using (by linarith : 0 ≤ 2*r x)⟩
        · obtain ⟨c, hc, hzc⟩ := cov z hzA
          exact ⟨c, Finset.mem_insert_of_mem hc, hzc⟩

theorem color_finite_net {X : Type*} (N : Finset X) (M : ℕ)
    (R : X → X → Prop) [DecidableRel R] (sym : ∀ x y, R x y → R y x)
    (degree : ∀ x ∈ N, (N.filter (R x)).card ≤ M) :
    ∃ f : X → Fin (M+1), ∀ x ∈ N, ∀ y ∈ N, x ≠ y → R x y → f x ≠ f y := by
  classical
  have aux (A : Finset X) (hA : A ⊆ N) :
      ∃ f : X → Fin (M+1), ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y → f x ≠ f y := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a A ha ih =>
      have hAN : A ⊆ N := fun _ hz => hA (Finset.mem_insert_of_mem hz)
      obtain ⟨g, hg⟩ := ih hAN
      let F := (N.filter (R a)).image g
      have hF : F.card ≤ M :=
        Finset.card_image_le.trans (degree a (hA (Finset.mem_insert_self ..)))
      have free : ∃ t : Fin (M+1), t ∉ F := by
        by_contra! H
        have T := Finset.card_le_card
          (show (Finset.univ : Finset (Fin (M+1))) ⊆ F from fun t _ => H t)
        simp only [Finset.card_univ, Fintype.card_fin] at T
        omega
      obtain ⟨t, ht⟩ := free
      have avoid (y : X) (hy : y ∈ A) (hay : R a y) : t ≠ g y := by
        intro he
        apply ht
        rw [he]
        exact Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨hAN hy, hay⟩)
      refine ⟨fun x => if x = a then t else g x, ?_⟩
      intro x hx y hy hne hxy
      by_cases he : x = a
      · subst x
        have hy' : y ≠ a := Ne.symm hne
        simpa [hy'] using avoid y ((Finset.mem_insert.mp hy).resolve_left hy') hxy
      · have hx' := (Finset.mem_insert.mp hx).resolve_left he
        by_cases hf : y = a
        · subst y
          simpa [he] using Ne.symm (avoid x hx' (sym x a hxy))
        · simpa [he, hf] using hg x hx' y ((Finset.mem_insert.mp hy).resolve_left hf) hne hxy
  exact aux N (fun _ hz => hz)

theorem net_distance_scalar {X : Type*} [PseudoMetricSpace X] (A : Finset X) :
    ∃ g : X → ℝ, (∀ x y, |g x - g y| ≤ dist x y) ∧
      (∀ x c, c ∈ A → g x ≤ dist x c) ∧
      (A.Nonempty → ∀ x, ∃ c ∈ A, dist x c = g x) := by
  classical
  by_cases ha : A.Nonempty
  · choose f hf hmin using fun x : X => Finset.exists_min_image A (dist x) ha
    have one (x y : X) : dist x (f x) - dist y (f y) ≤ dist x y := by
      linarith only [hmin x (f y) (hf y), dist_triangle x y (f y)]
    refine ⟨fun x => dist x (f x), ?_, fun x c hc => hmin x c hc,
      fun _ x => ⟨f x, hf x, rfl⟩⟩
    intro x y
    have rev := one y x
    rw [dist_comm y x] at rev
    exact abs_le.mpr ⟨by linarith only [rev], one x y⟩
  · exact ⟨fun _ => 0, by simp [dist_nonneg], fun _ c hc => (ha ⟨c, hc⟩).elim,
      fun h => (ha h).elim⟩

theorem colored_detectors {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    (N : Finset X) (r : X → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (slow : ∀ x y, 8*(r x - r y) ≤ dist x y)
    (cover : ∀ x, 0 < r x → ∃ c ∈ N, dist x c ≤ 2*r x)
    (f : X → Fin m)
    (proper : ∀ c ∈ N, ∀ w ∈ N, c ≠ w →
      dist c w ≤ 2*(L+6)*min (r c) (r w) → f c ≠ f w) :
    ∃ G : Fin m → X → ℝ, (∀ t x y, |G t x - G t y| ≤ dist x y) ∧
      ∀ x y, 0 < r x → r x ≤ r y → 8*r x ≤ dist x y → dist x y ≤ L*r x →
        ∃ t, 2*r x ≤ |G t x - G t y| := by
  classical
  let A (t : Fin m) := N.filter fun c => f c = t
  choose G hG hle hreal using fun t => net_distance_scalar (A t)
  refine ⟨G, hG, ?_⟩
  intro x y hr hxy hlo hhi
  obtain ⟨c, hc, hxc⟩ := cover x hr
  have hcA : c ∈ A (f c) := Finset.mem_filter.mpr ⟨hc, rfl⟩
  have left := hle (f c) x c hcA
  have right : 4*r x ≤ G (f c) y := by
    by_contra! H
    obtain ⟨w, hwA, he⟩ := hreal (f c) ⟨c, hcA⟩ y
    obtain ⟨hw, hwf⟩ := Finset.mem_filter.mp hwA
    have hyw : dist y w < 4*r x := he.trans_lt H
    have hne : c ≠ w := by
      intro eq
      subst w
      have T := dist_triangle x c y
      rw [dist_comm c y] at T
      linarith only [hr, T, hxc, hyw, hlo]
    have hmin : r x/2 ≤ min (r c) (r w) :=
      le_min (by linarith only [slow x c, hxc, hr])
        (by linarith only [slow y w, hyw, hxy])
    have prod := mul_le_mul_of_nonneg_left hmin (by linarith : 0 ≤ 2*(L+6))
    have T := dist_triangle c x w
    rw [dist_comm c x] at T
    exact (proper c hc w hw hne (by
      linarith only [prod, T, dist_triangle x y w, hxc, hhi, hyw])) hwf.symm
  exact ⟨f c, by linarith only [left, hxc, right, neg_abs_le (G (f c) x - G (f c) y)]⟩

theorem radius_nets {S : Set RealL2} [Fintype S] {b n : ℕ}
    (hb : DoublingAtMost S b) (L : ℝ) (hL : 0 ≤ L)
    (hn : 2*(2*(L+6)+1)^2 ≤ (2:ℝ)^n)
    (r : S → ℝ) (slow : ∀ x y, 8*(r x - r y) ≤ dist x y) :
    ∃ G : Fin (b^n+1) → S → ℝ, (∀ i x y, |G i x - G i y| ≤ dist x y) ∧
      ∀ x y, 0 < r x → r x ≤ r y → 8*r x ≤ dist x y → dist x y ≤ L*r x →
        ∃ i, 2*r x ≤ |G i x - G i y| := by
  classical
  let A := Finset.univ.filter fun x : S => 0 < r x
  have posA (x : S) : x ∈ A ↔ 0 < r x := by simp [A]
  obtain ⟨N, hNA, sep, cov⟩ := adaptive_net A r (fun x hx => (posA x).mp hx) slow
  let Q : ℝ := 2*(L+6)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  change 2*(Q+1)^2 ≤ (2:ℝ)^n at hn
  let R (x y : S) := dist x y ≤ Q * min (r x) (r y)
  have sym (x y : S) (H : R x y) : R y x := by
    change dist y x ≤ Q * min (r y) (r x)
    rw [dist_comm y x, min_comm (r y) (r x)]
    exact H
  have degree (c : S) (hc : c ∈ N) : (N.filter (R c)).card ≤ b^n := by
    let e := r c / (2*(Q+1))
    have hr := (posA c).mp (hNA hc)
    have hq : 0 < Q+1 := by linarith
    have he : 0 < e := div_pos hr (by positivity)
    have heq : 2*e = r c / (Q+1) := by dsimp only [e]; field_simp
    have scale : Q*r c < (2:ℝ)^n * e := by
      dsimp only [e]
      rw [← mul_div_assoc, lt_div_iff₀ (by positivity : 0 < 2*(Q+1))]
      nlinarith only [mul_le_mul_of_nonneg_right hn hr.le, mul_pos hq hr]
    apply prism_pack_labels hb (fun z : S => z) e he n c (N.filter (R c))
    · intro z hz
      have hcz : dist c z ≤ Q*min (r c) (r z) := (Finset.mem_filter.mp hz).2
      change dist z c < _
      rw [dist_comm z c]
      exact (hcz.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hQ)).trans_lt scale
    · intro z hz w hw hne
      have hcz : dist c z ≤ Q*min (r c) (r z) := (Finset.mem_filter.mp hz).2
      have bound := hcz.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hQ)
      have lip : r c ≤ r z + dist c z := by
        linarith only [slow c z, dist_nonneg (x := c) (y := z)]
      have low : r c / (Q+1) ≤ r z := by
        apply (div_le_iff₀ hq).mpr
        linarith only [bound, lip]
      rw [heq]
      exact low.trans ((le_max_left ..).trans
        (sep z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1 hne))
  obtain ⟨f, hf⟩ := color_finite_net N (b^n) R sym degree
  exact colored_detectors N r L hL slow (fun x hx => cov x ((posA x).mpr hx)) f hf

private theorem at_fin_sum (A : Finset ℕ) (g : ℕ → RealL2) (j : ℕ) :
    (∑ i ∈ A, g i : RealL2) j = ∑ i ∈ A, (g i) j := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change (g i) j + (∑ n ∈ A, g n : RealL2) j = _
    rw [ih]

private theorem finite_single_expansion (z : RealL2) (A : Finset ℕ)
    (hz : ∀ i ∉ A, z i = 0) :
    z = ∑ i ∈ A, (lp.single 2 i (z i) : RealL2) := by
  classical
  apply Subtype.ext
  funext j
  change z j = (∑ i ∈ A, (lp.single 2 i (z i) : RealL2)) j
  rw [at_fin_sum]
  simp only [lp.single_apply]
  by_cases hj : j ∈ A
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · exact fun h => (h hj).elim
  · rw [hz j hj]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hne : j ≠ i := fun e => hj (e ▸ hi)
    simp [Pi.single_eq_of_ne hne]

private theorem coord_le_dist (x y : RealL2) (j : ℕ) : |x j - y j| ≤ dist x y := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (x-y) j

theorem sparse_coordinate_witness (x y : RealL2) (s : ℕ) (B D : Finset ℕ)
    (hB : B.card ≤ s) (hD : D.card ≤ s)
    (hx : ∀ i ∉ B, x i = 0) (hy : ∀ i ∉ D, y i = 0) :
    ∃ j : ℕ, |x j - y j| ≤ dist x y ∧ dist x y ≤ (2*(s:ℝ)+1)*|x j - y j| := by
  classical
  let U := B ∪ D
  let z := x-y
  have hz (i : ℕ) (hi : i ∉ U) : z i = 0 := by
    change x i - y i = 0
    rw [hx i (fun h => hi (Finset.mem_union.mpr (Or.inl h))),
      hy i (fun h => hi (Finset.mem_union.mpr (Or.inr h))), sub_self]
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (insert (0:ℕ) U)
    (fun i => |x i - y i|) ⟨0, Finset.mem_insert_self ..⟩
  have hcNat : U.card ≤ 2*s := (Finset.card_union_le B D).trans (by omega)
  have hc : (U.card : ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast hcNat
  refine ⟨j, coord_le_dist x y j, ?_⟩
  calc
    dist x y = ‖z‖ := dist_eq_norm x y
    _ = ‖∑ i ∈ U, (lp.single 2 i (z i) : RealL2)‖ :=
      congrArg (fun w : RealL2 => ‖w‖) (finite_single_expansion z U hz)
    _ ≤ ∑ i ∈ U, ‖(lp.single 2 i (z i) : RealL2)‖ := norm_sum_le ..
    _ ≤ ∑ _i ∈ U, |x j - y j| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
      exact hj i (Finset.mem_insert_of_mem hi)
    _ = (U.card : ℝ)*|x j - y j| := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hc]) (abs_nonneg _)

theorem euclidean_of_scalars {X : Type*} [PseudoMetricSpace X] {m : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (G : Fin m → X → ℝ)
    (hG : ∀ i x y, |G i x - G i y| ≤ dist x y)
    (hdet : ∀ x y, ∃ i, dist x y ≤ C * |G i x - G i y|) :
    ∃ F : X → EuclideanSpace ℝ (Fin m), ∀ x y,
      dist x y ≤ C * dist (F x) (F y) ∧
        dist (F x) (F y) ≤ Real.sqrt (m : ℝ) * dist x y := by
  let F (x : X) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => G i x
  refine ⟨F, ?_⟩
  intro x y
  let d (i : Fin m) := |G i x - G i y|
  have form : dist (F x) (F y) = Real.sqrt (∑ i, d i ^ 2) := by
    rw [EuclideanSpace.dist_eq]
    rfl
  rw [form]
  constructor
  · obtain ⟨i, hi⟩ := hdet x y
    apply hi.trans (mul_le_mul_of_nonneg_left _ hC)
    change d i ≤ Real.sqrt (∑ j, d j ^ 2)
    have sub : d i ^ 2 ≤ ∑ j, d j ^ 2 :=
      Finset.single_le_sum (f := fun j => d j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.sqrt_sq (show 0 ≤ d i from abs_nonneg _)] using Real.sqrt_le_sqrt sub
  · have sub : (∑ i, d i ^ 2) ≤ (m : ℝ) * (dist x y)^2 := calc
      _ ≤ ∑ _i : Fin m, (dist x y)^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (abs_nonneg _) (hG i x y) 2
      _ = _ := by simp
    simpa only [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq dist_nonneg] using
      Real.sqrt_le_sqrt sub

theorem flat_finite_uniform (b s : ℕ) :
    ∃ k : ℕ, ∀ (S : Set RealL2) [Fintype S], DoublingAtMost S b →
      (∀ x : S, ∃ B : Finset ℕ, B.card ≤ s ∧ ∀ i ∉ B, (x : RealL2) i = 0) →
      ∃ f : S → EuclideanSpace ℝ (Fin k), ∀ x y,
        dist x y ≤ (16*(2*(s:ℝ)+1))*dist (f x) (f y) ∧
        dist (f x) (f y) ≤ Real.sqrt (k:ℝ)*dist x y := by
  classical
  let A : ℝ := 2*(s:ℝ)+1
  let L : ℝ := 32*A
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (2*(2*(L+6)+1)^2)
  have powBound (i : ℕ) : (i:ℝ)+1 ≤ (2:ℝ)^i := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih, Nat.cast_nonneg (α := ℝ) i]
  have scale : 2*(2*(L+6)+1)^2 ≤ (2:ℝ)^n := by linarith only [hn, powBound n]
  let J := Option (Fin s × Bool)
  let R := J ⊕ ((J × J) × Fin (b^n+1))
  let k := Fintype.card R
  refine ⟨k, ?_⟩
  intro S _ hb sparse
  choose B hcard hout using sparse
  let v (x : S) (i : ℕ) := (x : RealL2) i
  obtain ⟨F, hF, attain⟩ := signed_peel_levels s v B hcard hout
    (fun x y i => coord_le_dist x.val y.val i)
  have cross (x y : S) : ∃ j l, |F j x - F l y| ≤ dist x y ∧
      dist x y ≤ A*|F j x - F l y| := by
    obtain ⟨i, hi, hd⟩ := sparse_coordinate_witness x.val y.val s
      (B x) (B y) (hcard x) (hcard y) (hout x) (hout y)
    obtain ⟨j, hj⟩ := attain x i
    obtain ⟨l, hl⟩ := attain y i
    refine ⟨j, l, ?_⟩
    rw [hj, hl]
    exact ⟨hi, hd⟩
  obtain ⟨G, lip, det⟩ := flat_palette_chart (m := b^n+1) F hF A hA cross
    (fun r hr => radius_nets hb L hL scale r hr)
  let e : Fin k ≃ R := (Fintype.equivFin R).symm
  refine euclidean_of_scalars (C := 16*A) (by positivity) (fun i x => G (e i) x)
    (fun i => lip (e i)) ?_
  intro x y
  obtain ⟨i, hi⟩ := det x y
  obtain ⟨j, hj⟩ := e.surjective i
  exact ⟨j, by simpa only [hj] using hi⟩

theorem compact_chart_of_finite_charts
    {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [ProperSpace E]
    (C U : ℝ) (hU : 0 ≤ U)
    (localCharts : ∀ T : Finset X, ∃ f : T → E, ∀ x y : T,
      dist x y ≤ C * dist (f x) (f y) ∧ dist (f x) (f y) ≤ U * dist x y) :
    ∃ f : X → E, ∀ x y : X,
      dist x y ≤ C * dist (f x) (f y) ∧ dist (f x) (f y) ≤ U * dist x y := by
  classical
  by_cases ne : Nonempty X
  swap
  · exact ⟨fun _ => 0, fun x => (ne ⟨x⟩).elim⟩
  let o : X := Classical.choice ne
  let K (x : X) := Metric.closedBall (0 : E) (U * dist x o)
  letI (x : X) : CompactSpace (K x) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) (U * dist x o))
  let Z := ∀ x : X, K x
  let good (z : X × X) : Set Z := {g |
    dist z.1 z.2 ≤ C * dist (g z.1 : E) (g z.2 : E) ∧
      dist (g z.1 : E) (g z.2 : E) ≤ U * dist z.1 z.2}
  have ev (x : X) : Continuous (fun g : Z => (g x : E)) :=
    continuous_subtype_val.comp (continuous_apply x)
  have closed (z : X × X) : IsClosed (good z) := by
    have d := (ev z.1).dist (ev z.2)
    exact (isClosed_le continuous_const (continuous_const.mul d)).inter
      (isClosed_le d continuous_const)
  have finiteHit (J : Finset (X × X)) : ∃ g : Z, ∀ z ∈ J, g ∈ good z := by
    let T := insert o (J.image Prod.fst ∪ J.image Prod.snd)
    let root : T := ⟨o, Finset.mem_insert_self ..⟩
    obtain ⟨f, hf⟩ := localCharts T
    let g (x : X) : K x := if hx : x ∈ T then
      ⟨f ⟨x,hx⟩ - f root, by
        change dist (f ⟨x,hx⟩ - f root) 0 ≤ U * dist x o
        rw [dist_zero_right, ← dist_eq_norm]
        exact (hf ⟨x,hx⟩ root).2⟩
      else ⟨0, by
        change dist (0 : E) 0 ≤ U * dist x o
        rw [dist_self]
        exact mul_nonneg hU dist_nonneg⟩
    have val (x : X) (hx : x ∈ T) : (g x : E) = f ⟨x,hx⟩ - f root := by
      simp only [g, dif_pos hx]
    refine ⟨g, ?_⟩
    intro z hz
    have hx : z.1 ∈ T := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz))
    have hy : z.2 ∈ T := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hz))
    have eqd : dist (g z.1 : E) (g z.2 : E) = dist (f ⟨z.1,hx⟩) (f ⟨z.2,hy⟩) := by
      rw [val _ hx, val _ hy, dist_eq_norm, dist_eq_norm]
      congr 1 <;> abel
    change dist z.1 z.2 ≤ C * dist (g z.1 : E) (g z.2 : E) ∧
      dist (g z.1 : E) (g z.2 : E) ≤ U * dist z.1 z.2
    rw [eqd]
    exact hf ⟨_,hx⟩ ⟨_,hy⟩
  have hit : ∃ g : Z, ∀ z, g ∈ good z := by
    by_contra hn
    have sub : (Set.univ : Set Z) ⊆ ⋃ z, (good z)ᶜ := by
      intro g _
      apply Set.mem_iUnion.mpr
      by_contra! h
      apply hn
      refine ⟨g, fun z => ?_⟩
      by_contra hz
      exact h z hz
    obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover
      (fun z => (good z)ᶜ) (fun z => (closed z).isOpen_compl) sub
    obtain ⟨g, hg⟩ := finiteHit J
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hJ (Set.mem_univ g))
    obtain ⟨hzJ, hbad⟩ := Set.mem_iUnion.mp hz
    exact hbad (hg z hzJ)
  obtain ⟨g, hg⟩ := hit
  exact ⟨fun x => (g x : E), fun x y => hg (x,y)⟩

theorem sparse_subset_doubling {T S : Set RealL2} {b : ℕ}
    (sub : T ⊆ S) (hb : DoublingAtMost S b) : DoublingAtMost T (b^2) := by
  classical
  intro o r hr
  let inc (x : T) : S := ⟨x.val, sub x.property⟩
  obtain ⟨N, hN, cover⟩ := partition_doubling_cover S b hb (inc o) (r/4) (by positivity) 2
  have recenter (c : S) : ∃ z : T, ∀ y : T, dist (inc y) c < r/4 → dist y z < r/2 := by
    by_cases H : ∃ z : T, dist (inc z) c < r/4
    · obtain ⟨z, hz⟩ := H
      refine ⟨z, ?_⟩
      intro y hy
      change dist (inc y) (inc z) < r/2
      have tri := dist_triangle (inc y) c (inc z)
      rw [dist_comm c (inc z)] at tri
      linarith only [tri, hy, hz]
    · exact ⟨o, fun y hy => (H ⟨y,hy⟩).elim⟩
  choose z hz using recenter
  refine ⟨N.image z, Finset.card_image_le.trans hN, ?_⟩
  intro y hy
  have e : (2:ℝ)^2*(r/4) = r := by ring
  obtain ⟨c, hc, hyc⟩ := cover (inc y) (by rw [e]; exact hy)
  exact ⟨z c, Finset.mem_image_of_mem z hc, hz c y hyc⟩

theorem sparse_uniform_embedding (b s : ℕ) :
    ∃ k : ℕ, ∀ S : Set RealL2, DoublingAtMost S b →
      (∀ x : S, ∃ B : Finset ℕ, B.card ≤ s ∧ ∀ i ∉ B, (x : RealL2) i = 0) →
      AdmitsBiLipschitzEmbedding S k := by
  classical
  obtain ⟨k, finiteCharts⟩ := flat_finite_uniform (b^2) s
  refine ⟨k, ?_⟩
  intro S hb sparse
  let C : ℝ := 16*(2*(s:ℝ)+1)
  let U := Real.sqrt (k:ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have loc (J : Finset S) : ∃ f : J → EuclideanSpace ℝ (Fin k), ∀ x y : J,
      dist x y ≤ C * dist (f x) (f y) ∧ dist (f x) (f y) ≤ U * dist x y := by
    let W := J.image (fun x : S => x.val)
    let T : Set RealL2 := W
    letI : Fintype T := W.finite_toSet.fintype
    have sub : T ⊆ S := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (show v ∈ W from hv)
      exact x.property
    obtain ⟨f, hf⟩ := finiteCharts T (sparse_subset_doubling sub hb)
      (fun x => sparse ⟨x.val, sub x.property⟩)
    let inc (x : J) : T := ⟨x.val.val, Finset.mem_image_of_mem _ x.property⟩
    exact ⟨fun x => f (inc x), fun x y => hf (inc x) (inc y)⟩
  obtain ⟨f, hf⟩ := compact_chart_of_finite_charts C U hU loc
  refine ⟨f, 1/C, by positivity, max 1 (U*C), le_max_left .., ?_⟩
  intro x y
  obtain ⟨lo, hi⟩ := hf x y
  constructor
  · calc
      (1/C) * dist x y = dist x y / C := by ring
      _ ≤ _ := (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using lo)
  · have hs : U ≤ max 1 (U*C) * (1/C) := by
      rw [← mul_div_assoc, mul_one]
      exact (le_div_iff₀ hC).mpr (le_max_right ..)
    exact hi.trans (mul_le_mul_of_nonneg_right hs dist_nonneg)

end SparsePeel



end Problem
