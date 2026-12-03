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

noncomputable def clippedCellDepth {X : Type*} [PseudoMetricSpace X]
    (t : ℝ) (C : Set X) (x : X) : ℝ :=
  sInf (insert t ((fun z : X => dist x z) '' Cᶜ))

theorem le_clippedCellDepth_iff {X : Type*} [PseudoMetricSpace X]
    (t : ℝ) (C : Set X) (x : X) (a : ℝ) :
    a ≤ clippedCellDepth t C x ↔ a ≤ t ∧ ∀ z, z ∉ C → a ≤ dist x z := by
  let A : Set ℝ := insert t ((fun z : X => dist x z) '' Cᶜ)
  have hb : BddBelow A := by
    refine ⟨min t 0, ?_⟩
    rintro u (rfl | ⟨z, _, rfl⟩)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans dist_nonneg
  change a ≤ sInf A ↔ _
  constructor
  · intro h
    exact ⟨h.trans (csInf_le hb (Or.inl rfl)), fun z hz =>
      h.trans (csInf_le hb (Or.inr ⟨z, hz, rfl⟩))⟩
  · rintro ⟨ht, hd⟩
    apply le_csInf (show A.Nonempty from ⟨t, Or.inl rfl⟩)
    rintro u (rfl | ⟨z, hz, rfl⟩)
    · exact ht
    · exact hd z hz

theorem clippedCellDepth_lip {X : Type*} [PseudoMetricSpace X]
    (t : ℝ) (C : Set X) (x y : X) :
    |clippedCellDepth t C x - clippedCellDepth t C y| ≤ dist x y := by
  have one (p q : X) : clippedCellDepth t C p - dist p q ≤ clippedCellDepth t C q := by
    obtain ⟨ht, hd⟩ := (le_clippedCellDepth_iff t C p _).mp le_rfl
    apply (le_clippedCellDepth_iff ..).mpr
    constructor
    · linarith [show 0 ≤ dist p q from dist_nonneg]
    · intro z hz
      linarith [hd z hz, dist_triangle p q z]
  have h := one y x
  rw [dist_comm y x] at h
  exact abs_le.mpr ⟨by linarith, by linarith [one x y]⟩

theorem partition_padded_radii (M : ℕ) (u : Fin M → ℝ) (s t : ℝ) (ht : 0 < t) :
    ∃ good : Finset (Fin (2*M)), M ≤ good.card ∧
      ∀ j ∈ good, ∀ i, t ≤ |u i - (s + 4*(j.val : ℝ)*t)| := by
  classical
  let bad (i : Fin M) := Finset.univ.filter
    (fun j : Fin (2*M) => |u i - (s + 4*(j.val : ℝ)*t)| < t)
  have single (i : Fin M) : (bad i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    have H (a b : Fin (2*M)) (ha : a ∈ bad i) (hb : b ∈ bad i)
        (hab : a.val < b.val) : False := by
      have hgap : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
        exact_mod_cast (show a.val + 1 ≤ b.val from hab)
      have h1 : |u i - (s + 4*(a.val : ℝ)*t)| < t := (Finset.mem_filter.mp ha).2
      have h2 : |u i - (s + 4*(b.val : ℝ)*t)| < t := (Finset.mem_filter.mp hb).2
      nlinarith only [(abs_lt.mp h1).2, (abs_lt.mp h2).1,
        mul_le_mul_of_nonneg_right hgap ht.le, ht]
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact H _ _ hj hk h
    · exact H _ _ hk hj h
  let B := Finset.univ.biUnion bad
  have hB : B.card ≤ M := calc
    B.card ≤ ∑ i : Fin M, (bad i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin M, 1 := Finset.sum_le_sum (fun i _ => single i)
    _ = M := by simp
  refine ⟨Finset.univ \ B, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · intro j hj i
    by_contra! h
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)

theorem normalize_padded_partition
    {X I : Type*} [PseudoMetricSpace X] [Fintype I]
    (M : ℕ) (hM : 0 < M) (t : ℝ) (ht : 0 < t)
    (label : X → Fin (2*M) → I) (A : X → Fin (2*M) → I → ℝ)
    (hout : ∀ x j i, i ≠ label x j → A x j i = 0)
    (hlip : ∀ x y j i, |A x j i - A y j i| ≤ dist x y)
    (hpad : ∀ x, ∃ G : Finset (Fin (2*M)), M ≤ G.card ∧
      ∀ j ∈ G, t ≤ A x j (label x j)) :
    ∃ W : X → Fin (2*M) → I → ℝ,
      (∀ x, (∑ j, ∑ i, (W x j i)^2) = 1) ∧
      (∀ x j i, i ≠ label x j → W x j i = 0) ∧
      ∀ x y, (∑ j, ∑ i, (W x j i - W y j i)^2) ≤ (2 * dist x y / t)^2 := by
  classical
  let E (x : X) := ∑ j, ∑ i, (A x j i)^2
  let N (x : X) := Real.sqrt (E x)
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have low (x : X) : (M : ℝ) * t^2 ≤ E x := by
    obtain ⟨G, hG, hp⟩ := hpad x
    calc
      (M : ℝ) * t^2 ≤ (G.card : ℝ) * t^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (sq_nonneg _)
      _ = ∑ _j ∈ G, t^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ G, ∑ i, (A x j i)^2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact (pow_le_pow_left₀ ht.le (hp j hj) 2).trans
          (Finset.single_le_sum (f := fun i => (A x j i)^2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ (label x j)))
      _ ≤ E x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        (fun j _ _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
  have epos (x : X) : 0 < E x := (mul_pos hm (sq_pos_of_pos ht)).trans_le (low x)
  have hn (x : X) : 0 < N x := Real.sqrt_pos.2 (epos x)
  have nsq (x : X) : (N x)^2 = E x := Real.sq_sqrt (epos x).le
  let W (x : X) (j : Fin (2*M)) (i : I) := A x j i / N x
  have unit (x : X) : (∑ j, ∑ i, (W x j i)^2) = 1 := by
    simp only [W, div_pow, ← Finset.sum_div]
    change E x / (N x)^2 = 1
    rw [nsq, div_self (epos x).ne']
  refine ⟨W, unit, fun x j i hi => by simp [W, hout x j i hi], ?_⟩
  intro x y
  have row (j : Fin (2*M)) :
      (∑ i, (A x j i - A y j i)^2) ≤ (dist x y)^2 + (dist x y)^2 := by
    calc
      _ ≤ ∑ i, ((if i = label x j then (dist x y)^2 else 0) +
                 (if i = label y j then (dist x y)^2 else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        have h : (A x j i - A y j i)^2 ≤ (dist x y)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hlip x y j i) 2
        by_cases hx : i = label x j <;> by_cases hy : i = label y j
        · simpa only [if_pos hx, if_pos hy] using
            h.trans (le_add_of_nonneg_right (sq_nonneg (dist x y)))
        · simpa only [if_pos hx, if_neg hy, add_zero] using h
        · simpa only [if_neg hx, if_pos hy, zero_add] using h
        · simp [hx, hy, hout x j i hx, hout y j i hy]
      _ = _ := by simp [Finset.sum_add_distrib]
  have upper : (∑ j, ∑ i, (A x j i - A y j i)^2) ≤ 4*(M : ℝ)*(dist x y)^2 := by
    calc
      _ ≤ ∑ _j : Fin (2*M), ((dist x y)^2 + (dist x y)^2) :=
        Finset.sum_le_sum fun j _ => row j
      _ = _ := by simp [nsmul_eq_mul] <;> ring
  have undo (z : X) (j : Fin (2*M)) (i : I) : N z * W z j i = A z j i := by
    dsimp only [W]
    field_simp [(hn z).ne']
  have term (j : Fin (2*M)) (i : I) :
      (A x j i - A y j i)^2 =
        (N x * N y) * (W x j i - W y j i)^2 +
        (N x - N y) * (N x * (W x j i)^2 - N y * (W y j i)^2) := by
    rw [← undo x j i, ← undo y j i]
    ring
  let Q := ∑ j, ∑ i, (W x j i - W y j i)^2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have split : (∑ j, ∑ i, (A x j i - A y j i)^2) =
      (N x * N y) * Q + (N x - N y)^2 := by
    dsimp only [Q]
    simp_rw [term]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      unit, mul_one] <;> ring
  have prodlow : (M : ℝ)*t^2 ≤ N x * N y := by
    rcases le_total (N x) (N y) with h | h
    · nlinarith only [low x, nsq x, mul_le_mul_of_nonneg_left h (hn x).le]
    · nlinarith only [low y, nsq y, mul_le_mul_of_nonneg_right h (hn y).le]
  have key : (M : ℝ) * (Q * t^2) ≤ (M : ℝ) * (4*(dist x y)^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right prodlow hQ, split, upper, sq_nonneg (N x - N y)]
  have canceled : Q * t^2 ≤ 4*(dist x y)^2 := by
    by_contra! h
    exact (not_lt_of_ge key) (mul_lt_mul_of_pos_left h hm)
  change Q ≤ _
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos ht)]
  nlinarith only [canceled]

theorem first_center_unit_weights {X : Type*} [PseudoMetricSpace X]
    (M : ℕ) (hM : 0 < M) (s t : ℝ) (ht : 0 < t) (c : Fin M → X)
    (cover : ∀ x, ∃ i, dist x (c i) < s) :
    ∃ label : X → Fin (2*M) → Fin M, ∃ W : X → Fin (2*M) → Fin M → ℝ,
      (∀ x j, dist x (c (label x j)) < s + 4*(j.val : ℝ)*t) ∧
      (∀ x, (∑ j, ∑ i, (W x j i)^2) = 1) ∧
      (∀ x j i, i ≠ label x j → W x j i = 0) ∧
      ∀ x y, (∑ j, ∑ i, (W x j i - W y j i)^2) ≤ (2 * dist x y / t)^2 := by
  classical
  let ρ (j : Fin (2*M)) : ℝ := s + 4*(j.val : ℝ)*t
  let F (x : X) (j : Fin (2*M)) := Finset.univ.filter (fun i => dist x (c i) < ρ j)
  have base (j : Fin (2*M)) : s ≤ ρ j := by
    change s ≤ s + 4*(j.val : ℝ)*t
    exact le_add_of_nonneg_right (by positivity)
  have ne (x : X) (j : Fin (2*M)) : (F x j).Nonempty := by
    obtain ⟨i, hi⟩ := cover x
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans_le (base j)⟩⟩
  let label (x : X) (j : Fin (2*M)) := (F x j).min' (ne x j)
  have inside (x : X) (j : Fin (2*M)) : dist x (c (label x j)) < ρ j :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (ne x j))).2
  have stable (x : X) (j : Fin (2*M)) (hj : ∀ i, t ≤ |dist x (c i) - ρ j|)
      (y : X) (hd : dist x y < t) : label x j = label y j := by
    have eqF : F x j = F y j := by
      ext i
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have h := hj i
      by_cases hx : dist x (c i) < ρ j
      · rw [abs_of_nonpos (sub_nonpos.mpr hx.le)] at h
        have tri := dist_triangle y x (c i)
        rw [dist_comm y x] at tri
        exact ⟨fun _ => by linarith, fun _ => hx⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hx))] at h
        exact ⟨fun h' => (hx h').elim, fun hy => by linarith [dist_triangle x y (c i)]⟩
    have aux (a b : Finset (Fin M)) (ha : a.Nonempty) (hb : b.Nonempty) (h : a = b) :
        a.min' ha = b.min' hb := by subst b; rfl
    exact aux _ _ _ _ eqF
  let C (j : Fin (2*M)) (i : Fin M) : Set X := {z | label z j = i}
  let A (x : X) (j : Fin (2*M)) (i : Fin M) := clippedCellDepth t (C j i) x
  have outside (x : X) (j : Fin (2*M)) (i : Fin M) (hi : i ≠ label x j) :
      A x j i = 0 := by
    have hx : x ∉ C j i := fun h => hi h.symm
    have ub := ((le_clippedCellDepth_iff t (C j i) x _).mp le_rfl).2 x hx
    apply le_antisymm (by simpa only [dist_self] using ub)
    exact (le_clippedCellDepth_iff ..).mpr ⟨ht.le, fun _ _ => dist_nonneg⟩
  have padded (x : X) : ∃ G : Finset (Fin (2*M)), M ≤ G.card ∧
      ∀ j ∈ G, t ≤ A x j (label x j) := by
    obtain ⟨G, hG, hg⟩ := partition_padded_radii M (fun i => dist x (c i)) s t ht
    refine ⟨G, hG, ?_⟩
    intro j hj
    apply (le_clippedCellDepth_iff ..).mpr
    refine ⟨le_rfl, ?_⟩
    intro z hz
    apply le_of_not_gt
    intro hd
    exact hz (stable x j (hg j hj) z hd).symm
  obtain ⟨W, unit, supp, lip⟩ := normalize_padded_partition M hM t ht label A outside
    (fun x y j i => clippedCellDepth_lip t (C j i) x y) padded
  exact ⟨label, W, inside, unit, supp, lip⟩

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

theorem partition_projection_step
    {Y X E : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Y → X) (v : Y → E) (M : ℕ) (hM : 0 < M) (R t : ℝ)
    (ht : 0 < t) (hscale : 64*(M : ℝ)*t = R)
    (c : Fin M → X) (cover : ∀ x, ∃ i, dist x (c i) < R/8)
    (hv : ∀ y, ‖v y‖ ≤ t/8)
    (horth : ∀ x y, dist x y ^ 2 = dist (p x) (p y) ^ 2 + ‖v x - v y‖^2) :
    ∃ label : X → Fin (2*M) → Fin M, ∃ W : X → Fin (2*M) → Fin M → ℝ,
      (∀ x, (∑ j, ∑ i, (W x j i)^2) = 1) ∧
      (∀ x j i, i ≠ label x j → W x j i = 0) ∧
      (∀ x y, (∑ j, ∑ i, (W x j i - W y j i)^2) ≤ (2 * dist x y / t)^2) ∧
      (∀ x y j, label (p x) j = label (p y) j → dist x y < 3*R/4) ∧
      ∀ x y, let a := dist (p x) (p y)
             let e := ∑ j, ∑ i, ‖W (p x) j i • v x - W (p y) j i • v y‖^2
             15*a^2/16 ≤ dist x y ^ 2 - e ∧ dist x y ^ 2 - e ≤ 17*a^2/16 := by
  obtain ⟨label, W, inside, unit, supp, lip⟩ :=
    first_center_unit_weights M hM (R/8) t ht c cover
  refine ⟨label, W, unit, supp, lip, ?_, ?_⟩
  · intro x y j same
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hM)
    have htR : t ≤ R := by
      nlinarith only [mul_le_mul_of_nonneg_right hm ht.le, hscale, ht]
    have hR := ht.trans_le htR
    have hj : (j.val : ℝ) < 2*(M : ℝ) := by exact_mod_cast j.isLt
    have rad : R/8 + 4*(j.val : ℝ)*t < R/4 := by
      nlinarith only [mul_lt_mul_of_pos_right hj ht, hscale]
    have hx := inside (p x) j
    rw [same] at hx
    have hy := inside (p y) j
    have hor : dist (p x) (p y) ≤ R/2 := by
      have tri := dist_triangle (p x) (c (label (p y) j)) (p y)
      rw [dist_comm (c (label (p y) j)) (p y)] at tri
      linarith only [tri, hx, hy, rad]
    have ver : ‖v x - v y‖ ≤ R/4 := by
      linarith only [norm_sub_le (v x) (v y), hv x, hv y, htR]
    by_contra! h
    have L := pow_le_pow_left₀ (show (0:ℝ) ≤ 3*R/4 by positivity) h 2
    have U := pow_le_pow_left₀ dist_nonneg hor 2
    have Z := pow_le_pow_left₀ (norm_nonneg _) ver 2
    nlinarith only [L, U, Z, horth x y, sq_pos_of_pos hR]
  · intro x y
    have hi : |inner ℝ (v x) (v y)| ≤ (t/8)*(t/8) :=
      (abs_real_inner_le_norm (v x) (v y)).trans
        (mul_le_mul (hv x) (hv y) (norm_nonneg _) (by positivity))
    have hs : 0 ≤ ∑ j, ∑ i, (W (p x) j i - W (p y) j i)^2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb := mul_le_mul (lip (p x) (p y)) hi (abs_nonneg _) (sq_nonneg _)
    rw [← abs_of_nonneg hs, ← abs_mul] at hb
    have hc : (2 * dist (p x) (p y) / t)^2 * (t/8*(t/8)) = dist (p x) (p y)^2/16 := by
      field_simp [ht.ne'] <;> ring
    rw [hc, abs_le] at hb
    dsimp only
    rw [partition_residual_identity _ _ _ _ (unit (p x)) (unit (p y)), horth x y]
    constructor <;> linarith [hb.1, hb.2]

theorem partition_energy_telescope (e q : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, 15*q i/16 ≤ e i - e (i+1) ∧ e i - e (i+1) ≤ 17*q i/16) :
    15*(∑ i ∈ Finset.range n, q i)/16 ≤ e 0 - e n ∧
    e 0 - e n ≤ 17*(∑ i ∈ Finset.range n, q i)/16 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨c, d⟩ := h n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    constructor <;> linarith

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



end Problem
