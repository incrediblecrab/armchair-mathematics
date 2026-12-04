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

namespace SlabTrace.ChainThin

private theorem color_order {I : Type*} (A : Finset I) (t : I → ℝ)
    (E : I → I → Prop) (sym : ∀ i j, E i j → E j i) (K : ℕ)
    (pack : ∀ i ∈ A, ∀ B : Finset I, B ⊆ A →
      (∀ j ∈ B, t i ≤ t j ∧ E i j) → B.card ≤ K) :
    ∃ c : I → Fin (K+1), ∀ i ∈ A, ∀ j ∈ A, i ≠ j → E i j → c i ≠ c j := by
  classical
  have aux (n : ℕ) : ∀ B : Finset I, B ⊆ A → B.card ≤ n →
      ∃ c : I → Fin (K+1), ∀ i ∈ B, ∀ j ∈ B, i ≠ j → E i j → c i ≠ c j := by
    induction n with
    | zero =>
      intro B _ hn
      have he : B = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨fun _ => 0, by simp [he]⟩
    | succ n ih =>
      intro B hBA hn
      by_cases he : B.Nonempty
      · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image B t he
        let B' := B.erase i
        have sub : B' ⊆ B := Finset.erase_subset _ _
        have card : B'.card ≤ n := by
          dsimp [B']
          rw [Finset.card_erase_of_mem hi]
          omega
        obtain ⟨c, hc⟩ := ih B' (fun j hj => hBA (sub hj)) card
        let N := B'.filter (E i)
        have hN : N.card ≤ K := by
          apply pack i (hBA hi) N
          · intro j hj
            exact hBA (sub (Finset.mem_filter.mp hj).1)
          · intro j hj
            obtain ⟨mem, edge⟩ := Finset.mem_filter.mp hj
            exact ⟨hmin j (sub mem), edge⟩
        have fresh : ∃ a : Fin (K+1), a ∉ N.image c := by
          by_contra! h
          have hle : (Finset.univ : Finset (Fin (K+1))).card ≤ (N.image c).card :=
            Finset.card_le_card (fun a _ => h a)
          have hu := Finset.card_image_le (s := N) (f := c)
          simp only [Finset.card_univ, Fintype.card_fin] at hle
          omega
        obtain ⟨a, ha⟩ := fresh
        have diff (j : I) (hj : j ∈ B) (hne : j ≠ i) (edge : E i j) : a ≠ c j := by
          intro h
          exact ha (Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hj⟩,edge⟩,h.symm⟩)
        refine ⟨fun j => if j = i then a else c j, ?_⟩
        intro u hu v hv huv edge
        by_cases hui : u = i
        · subst u
          simpa [Ne.symm huv] using diff v hv (Ne.symm huv) edge
        by_cases hvi : v = i
        · subst v
          simpa [hui] using Ne.symm (diff u hu hui (sym u i edge))
        simpa [hui, hvi] using hc u (Finset.mem_erase.mpr ⟨hui,hu⟩)
          v (Finset.mem_erase.mpr ⟨hvi,hv⟩) huv edge
      · have hb : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
        exact ⟨fun _ => 0, by simp [hb]⟩
  exact aux A.card A (fun _ h => h) le_rfl

private theorem scale {S : Set RealL2} [Fintype S] {b m : ℕ} (hb : DoublingAtMost S b)
    {V : Type*} [PseudoMetricSpace V] (v : S → V) (t : S → ℝ)
    (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (add : ∀ x y, dist x y ≤ |t x - t y| + dist (v x) (v y))
    (e R : ℝ) (he : 0 < e) (hR : e ≤ R)
    (size : 18*R < (2:ℝ)^m*(e/2))
    (thin : ∀ x y : S, Relation.ReflTransGen (fun u w : S => dist u w < e) x y →
      dist (v x) (v y) ≤ R) :
    ∃ c : S → Fin (b^m+1), (∀ x y, dist x y < e → c x = c y) ∧
      ∀ x y, 2*R ≤ dist x y → dist x y < 8*R →
        |t x - t y| < dist x y/2 → c x ≠ c y := by
  classical
  let E (x y : S) := dist x y < e
  have esym (x y : S) (h : E x y) : E y x := by
    change dist y x < e
    rw [dist_comm y x]
    exact h
  have rev {x y : S} (p : Relation.ReflTransGen E x y) : Relation.ReflTransGen E y x := by
    induction p with
    | refl => exact .refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (esym _ _ h)).trans ih
  let C (x : S) := Finset.univ.filter (Relation.ReflTransGen E x)
  have mem (x y : S) : y ∈ C x ↔ Relation.ReflTransGen E x y := by simp [C]
  have ne (x : S) : (C x).Nonempty := ⟨x, (mem ..).mpr .refl⟩
  let best (A : {s : Finset S // s.Nonempty}) :=
    Classical.choose (Finset.exists_max_image A.val t A.property)
  let tag (x : S) := best ⟨C x, ne x⟩
  have spec (x : S) : tag x ∈ C x ∧ ∀ y ∈ C x, t y ≤ t (tag x) :=
    Classical.choose_spec (Finset.exists_max_image (C x) t (ne x))
  have link (x : S) : Relation.ReflTransGen E x (tag x) := (mem ..).mp (spec x).1
  have same {x y : S} (p : Relation.ReflTransGen E x y) : tag x = tag y := by
    apply congrArg best
    apply Subtype.ext
    apply Finset.ext
    intro z
    rw [mem, mem]
    exact ⟨fun h => (rev p).trans h, fun h => p.trans h⟩
  have diameter {x y : S} (h : tag x = tag y) : dist (v x) (v y) ≤ R :=
    thin x y ((link x).trans (h ▸ rev (link y)))
  have upto (x : S) : t x ≤ t (tag x) := (spec x).2 x ((mem ..).mpr .refl)
  have cross {a b : S} (p : Relation.ReflTransGen E a b) (T : ℝ) (ha : t a ≤ T) :
      T ≤ t b → ∃ z, tag z = tag a ∧ |t z - T| < e := by
    induction p with
    | refl =>
      intro h
      exact ⟨a, rfl, by simpa [le_antisymm ha h] using he⟩
    | @tail x y path edge ih =>
      intro hy
      by_cases hx : T ≤ t x
      · exact ih hx
      · have jump := abs_lt.mp ((ht x y).trans_lt edge)
        exact ⟨y, (same (path.tail edge)).symm, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let A := Finset.univ.image tag
  have belongs (x : S) : tag x ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have fixed (i : S) (hi : i ∈ A) : tag i = i := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
    exact (same (link x)).symm
  let conflict (i j : S) := ∃ x y : S, tag x = i ∧ tag y = j ∧ dist x y < 8*R
  have sym (i j : S) (h : conflict i j) : conflict j i := by
    obtain ⟨x,y,hx,hy,hxy⟩ := h
    exact ⟨y,x,hy,hx,by rwa [dist_comm]⟩
  have pack (i : S) (hi : i ∈ A) (B : Finset S) (_ : B ⊆ A)
      (later : ∀ j ∈ B, t i ≤ t j ∧ conflict i j) : B.card ≤ b^m := by
    have witness (j : S) (hj : j ∈ B) : ∃ z, tag z = j ∧ dist z i ≤ 18*R := by
      obtain ⟨ord,x,y,hx,hy,near⟩ := later j hj
      have tx := upto x
      rw [hx] at tx
      have time : ∃ z, tag z = j ∧ |t z - t i| ≤ 8*R := by
        by_cases h : t y ≤ t i
        · obtain ⟨z,hz,hzt⟩ := cross (link y) (t i) h (hy ▸ ord)
          exact ⟨z,hz.trans hy,by linarith⟩
        · refine ⟨y,hy,?_⟩
          rw [abs_of_nonneg (by linarith : 0 ≤ t y - t i)]
          linarith only [(abs_le.mp (ht x y)).1, tx, near]
      obtain ⟨z,hz,hzt⟩ := time
      have hzy := diameter (hz.trans hy.symm)
      have hxi := diameter (hx.trans (fixed i hi).symm)
      have hyx := hv y x
      rw [dist_comm y x] at hyx
      exact ⟨z,hz,by linarith only [hzt, add z i, hzy, hxi, hyx, near,
        dist_triangle (v z) (v y) (v i), dist_triangle (v y) (v x) (v i)]⟩
    let w (j : S) := if hj : j ∈ B then Classical.choose (witness j hj) else i
    have hw (j : S) (hj : j ∈ B) : tag (w j) = j ∧ dist (w j) i ≤ 18*R := by
      simpa [w,hj] using Classical.choose_spec (witness j hj)
    apply prism_pack_labels hb w (e/2) (by positivity) m i B
    · intro j hj
      exact (hw j hj).2.trans_lt size
    · intro j hj k hk hjk
      by_contra! h
      have ed : E (w j) (w k) := by change dist (w j) (w k) < e; linarith only [h]
      exact hjk ((hw j hj).1.symm.trans ((same (.single ed)).trans (hw k hk).1))
  obtain ⟨col, proper⟩ := color_order A t conflict sym (b^m) pack
  refine ⟨fun x => col (tag x), fun _ _ h => congrArg col (same (.single h)), ?_⟩
  intro x y lo hi htime
  have hne : tag x ≠ tag y := by
    intro eqt
    linarith only [diameter eqt, add x y, htime, lo]
  exact proper _ (belongs x) _ (belongs y) hne ⟨x,y,rfl,rfl,hi⟩

private theorem digits (r f : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (step : ∀ i, r (i+1) = 4*r i) (d : ℝ) (hd : 0 ≤ d)
    (binary : ∀ i, f i = 0 ∨ |f i| = r i)
    (quiet : ∀ i, d < r i → f i = 0) (n : ℕ) :
    |∑ i ∈ Finset.range n, f i| ≤ 4*d/3 ∧
      ∀ m < n, f m ≠ 0 → 2*r m/3 ≤ |∑ i ∈ Finset.range n, f i| := by
  let S (j : ℕ) := ∑ i ∈ Finset.range j, f i
  have ss (j : ℕ) : S (j+1) = S j + f j := Finset.sum_range_succ ..
  have leR (j : ℕ) : |f j| ≤ r j := by
    rcases binary j with h | h
    · simpa only [h, abs_zero] using (hr j).le
    · exact h.le
  have pref (j : ℕ) : |S j| ≤ r j / 3 := by
    induction j with
    | zero => simpa [S] using (div_nonneg (hr 0).le (by norm_num : (0:ℝ) ≤ 3))
    | succ j ih =>
      rw [ss, step]
      exact (abs_add_le ..).trans (by linarith only [ih, leR j])
  have mono : Monotone r := monotone_nat_of_le_succ (fun i => by
    rw [step]
    linarith only [hr i])
  change |S n| ≤ 4*d/3 ∧ ∀ m < n, f m ≠ 0 → 2*r m/3 ≤ |S n|
  induction n with
  | zero =>
    simp [S]
    linarith
  | succ n ih =>
    by_cases h : f n = 0
    · rw [ss, h, add_zero]
      refine ⟨ih.1, ?_⟩
      intro m hm hm'
      apply ih.2 m _ hm'
      by_contra! hle
      exact hm' ((show m = n by omega) ▸ h)
    · have hsize := (binary n).resolve_left h
      have hnd : r n ≤ d := le_of_not_gt (fun z => h (quiet n z))
      have U := abs_add_le (S n) (f n)
      have L := abs_add_le (S n + f n) (-(S n))
      rw [abs_neg, show S n + f n + -(S n) = f n by ring] at L
      rw [ss]
      refine ⟨by linarith only [U, pref n, hsize, hnd], ?_⟩
      intro m hm _
      have hmn := mono (show m ≤ n by omega)
      linarith only [L, pref n, hsize, hmn]

private theorem band (r : ℕ → ℝ) (step : ∀ i, r (i+1) = 4*r i)
    (d : ℝ) (lo : 2*r 0 ≤ d) (n : ℕ) (hi : d < 2*r n) :
    ∃ m < n, 2*r m ≤ d ∧ d < 8*r m := by
  induction n with
  | zero => linarith
  | succ n ih =>
    by_cases h : d < 2*r n
    · obtain ⟨m, hm, hband⟩ := ih h
      exact ⟨m, by omega, hband⟩
    · rw [step] at hi
      exact ⟨n, by omega, le_of_not_gt h, by linarith⟩

theorem uniform_chain_thin {S : Set RealL2} [Fintype S] {b m : ℕ}
    (hb : DoublingAtMost S b) {V : Type*} [PseudoMetricSpace V]
    (v : S → V) (t : S → ℝ) (L : ℝ) (hL : 1 ≤ L) (size : 36*L < (2:ℝ)^m)
    (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (add : ∀ x y, dist x y ≤ |t x - t y| + dist (v x) (v y))
    (thin : ∀ e : ℝ, 0 < e → ∀ x y : S,
      Relation.ReflTransGen (fun u w : S => dist u w < e) x y →
        dist (v x) (v y) ≤ L*e) :
    ∃ f : S → EuclideanSpace ℝ (Fin (b^m+2)), ∀ x y,
      dist x y / (12*L) ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ (4*dist x y/3)*Real.sqrt ((b^m+2 : ℕ) : ℝ) := by
  classical
  have Lpos : 0 < L := by linarith
  let D := insert (1:ℝ) ((Finset.univ.image (fun p : S × S => dist p.1 p.2)).filter (0 < ·))
  have Dne : D.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let lo := D.min' Dne
  let hi := D.max' Dne
  have hlo : 0 < lo := by
    have hh := D.min'_mem Dne
    rcases Finset.mem_insert.mp hh with h | h
    · change 0 < D.min' Dne
      rw [h]
      norm_num
    · exact (Finset.mem_filter.mp h).2
  have within (x y : S) (hd : 0 < dist x y) : lo ≤ dist x y ∧ dist x y ≤ hi := by
    have mem : dist x y ∈ D := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x,y), Finset.mem_univ _,rfl⟩,hd⟩)
    exact ⟨Finset.min'_le _ _ mem, Finset.le_max' _ _ mem⟩
  let r (i : ℕ) := (4:ℝ)^i * (lo/(2*L))
  have hr (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  have step (i : ℕ) : r (i+1) = 4*r i := by dsimp [r]; rw [pow_succ]; ring
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (hi/lo) (by norm_num : (1:ℝ) < 4)
  have eqrad (i : ℕ) : 2*(L*r i) = (4:ℝ)^i * lo := by
    dsimp [r]
    field_simp [ne_of_gt Lpos]
    <;> ring
  have one (i : ℕ) := scale hb v t ht hv add (r i) (L*r i) (hr i)
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (hr i).le)
    (m := m) (by nlinarith only [mul_lt_mul_of_pos_right size (hr i)])
    (thin _ (hr i))
  choose c quiet detect using one
  let bump (a : Fin (b^m+1)) (i : ℕ) (x : S) := if c i x = a then r i else 0
  let G (a : Fin (b^m+1)) (x : S) := ∑ i ∈ Finset.range n, bump a i x
  have cert (a : Fin (b^m+1)) (x y : S) :
      |G a x - G a y| ≤ 4*dist x y/3 ∧
      ∀ i < n, bump a i x - bump a i y ≠ 0 → 2*r i/3 ≤ |G a x - G a y| := by
    simp only [G, ← Finset.sum_sub_distrib]
    apply digits r _ hr step _ dist_nonneg
    · intro i
      by_cases hx : c i x = a <;> by_cases hy : c i y = a <;>
        simp [bump, hx, hy, abs_of_pos (hr i)]
    · intro i h
      simp [bump, quiet i x y h]
  let I := Option (Fin (b^m+1))
  let F (a : I) : S → ℝ := a.elim t G
  have upper (a : I) (x y : S) : |F a x - F a y| ≤ 4*dist x y/3 := by
    cases a with
    | none =>
      change |t x - t y| ≤ _
      linarith only [ht x y, dist_nonneg (x := x) (y := y)]
    | some a => exact (cert a x y).1
  have lower (x y : S) : ∃ a : I, dist x y/(12*L) ≤ |F a x - F a y| := by
    by_cases h : |t x - t y| < dist x y/2
    · have hd : 0 < dist x y := by linarith only [abs_nonneg (t x - t y),h]
      have W := within x y hd
      have small : 2*(L*r 0) ≤ dist x y := by simpa only [eqrad,pow_zero,one_mul] using W.1
      have large : dist x y < 2*(L*r n) := by
        rw [eqrad]
        exact W.2.trans_lt ((div_lt_iff₀ hlo).mp hn)
      obtain ⟨i,hin,l,u⟩ := band (fun j => L*r j)
        (fun j => by rw [step]; ring) _ small n large
      have diff := detect i x y l u h
      let a := c i x
      have sig : bump a i x - bump a i y ≠ 0 := by
        simp [bump,a,Ne.symm diff,ne_of_gt (hr i)]
      refine ⟨some a, le_trans ?_ ((cert a x y).2 i hin sig)⟩
      apply (div_le_iff₀ (by positivity : 0 < 12*L)).mpr
      linarith only [u]
    · refine ⟨none, ?_⟩
      change dist x y/(12*L) ≤ |t x - t y|
      apply (div_le_iff₀ (by positivity : 0 < 12*L)).mpr
      nlinarith only [le_of_not_gt h, abs_nonneg (t x - t y),
        mul_nonneg (abs_nonneg (t x - t y)) (sub_nonneg.mpr hL)]
  let e := Fintype.equivFin I
  let f (x : S) : EuclideanSpace ℝ (Fin (Fintype.card I)) :=
    WithLp.toLp 2 (fun j => F (e.symm j) x)
  let Q (k : ℕ) : Prop := ∃ g : S → EuclideanSpace ℝ (Fin k), ∀ x y,
      dist x y / (12*L) ≤ dist (g x) (g y) ∧
      dist (g x) (g y) ≤ (4*dist x y/3)*Real.sqrt (k : ℝ)
  have res : Q (Fintype.card I) := by
    refine ⟨f, fun x y => ?_⟩
    let B := 4*dist x y/3
    have B0 : 0 ≤ B := by dsimp [B]; positivity
    have eqd : dist (f x) (f y) =
        Real.sqrt (∑ j : Fin (Fintype.card I), (F (e.symm j) x - F (e.symm j) y)^2) := by
      rw [EuclideanSpace.dist_eq]
      simp [f,Real.dist_eq,sq_abs]
    rw [eqd]
    obtain ⟨i,hi'⟩ := lower x y
    constructor
    · refine hi'.trans ?_
      rw [← Real.sqrt_sq_eq_abs (F i x - F i y)]
      apply Real.sqrt_le_sqrt
      have H := Finset.single_le_sum (f := fun j : Fin (Fintype.card I) =>
        (F (e.symm j) x - F (e.symm j) y)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ (e i))
      simpa using H
    · have H : (∑ j : Fin (Fintype.card I), (F (e.symm j) x - F (e.symm j) y)^2) ≤
            B^2 * (Fintype.card I : ℝ) := calc
          _ ≤ ∑ _j : Fin (Fintype.card I), B^2 := by
            apply Finset.sum_le_sum
            intro j _
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (upper (e.symm j) x y) 2
          _ = _ := by simp [nsmul_eq_mul,mul_comm]
      exact (Real.sqrt_le_sqrt H).trans_eq (by
        rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq B0])
  have cardI : Fintype.card I = b^m+2 := by simp [I, Nat.add_assoc]
  exact Eq.mp (congrArg Q cardI) res

end SlabTrace.ChainThin



end Problem
