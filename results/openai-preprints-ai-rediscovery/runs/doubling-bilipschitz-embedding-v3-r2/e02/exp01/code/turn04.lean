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


-- from e01/library/l01
theorem loop_tail_budget (a b : ℕ → ℝ) (n : ℕ) :
    (∀ i < n, 2 * a i + b (i + 1) ≤ b i) →
    2 * (∑ i ∈ Finset.range n, a i) + b n ≤ b 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    have prev := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have last := h n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    linarith

-- from e01/library/l02
theorem loop_first_split_budget (h u v t s z w : ℝ)
    (split : u + h ≤ v ∨ (u = v ∧
      ((t - u) + (s - u) ≤ |w - z| ∨
       (u + h - t) + (u + h - s) ≤ |w - z|))) :
    min (t - u) (u + h - t) + min (s - v) (v + h - s) ≤
      max |s - t| |w - z| := by
  rcases split with gap | ⟨huv, hs⟩
  · calc
      _ ≤ (u + h - t) + (s - v) :=
        add_le_add (min_le_right _ _) (min_le_left _ _)
      _ ≤ s - t := by linarith
      _ ≤ |s - t| := le_abs_self _
      _ ≤ _ := le_max_left _ _
  · subst v
    refine le_trans ?_ (le_max_right _ _)
    rcases hs with hs | hs
    · exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans hs
    · exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans hs

-- from e01/library/l03
theorem loop_planar_comparison {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (v e : E) (w z : F) (hv : ‖w‖ = ‖v‖)
    (horth : ‖v + e‖ ^ 2 = ‖v‖ ^ 2 + ‖e‖ ^ 2)
    (he : 2 * ‖e‖ ≤ ‖v‖) (hz : 2 * ‖z‖ ≤ ‖w‖) :
    ‖v + e‖ ^ 2 ≤ 5 * ‖w + z‖ ^ 2 ∧
      4 * ‖w + z‖ ^ 2 ≤ 9 * ‖v + e‖ ^ 2 := by
  have lower : ‖w‖ ≤ ‖w + z‖ + ‖z‖ := by
    simpa using norm_sub_le (w + z) z
  have upper := norm_add_le w z
  have hlow : ‖v‖ ≤ 2 * ‖w + z‖ := by linarith only [hv, hz, lower]
  have hupp : 2 * ‖w + z‖ ≤ 3 * ‖v‖ := by linarith only [hv, hz, upper]
  have he2 := mul_self_le_mul_self (by positivity : 0 ≤ 2 * ‖e‖) he
  have hl2 := mul_self_le_mul_self (norm_nonneg v) hlow
  have hu2 := mul_self_le_mul_self (by positivity : 0 ≤ 2 * ‖w + z‖) hupp
  constructor
  · nlinarith only [horth, he2, hl2]
  · nlinarith only [horth, hu2, sq_nonneg ‖e‖]

namespace ClusterGluing

def carrier (C : ℕ → Set RealL2) : Set RealL2 :=
  {z | z = 0 ∨ ∃ i, z ∈ C i}

theorem doubling_carrier (C : ℕ → Set RealL2) (a : ℕ → RealL2)
    (t : ℕ → ℝ) (b : ℕ) (ht : ∀ i, 0 < t i)
    (hsep : ∀ i j, i < j → t j ≤ t i / 16)
    (ha : ∀ i, a i ∈ C i) (hrad : ∀ i, dist (a i) 0 = t i)
    (hsmall : ∀ i z, z ∈ C i → dist z (a i) ≤ t i / 16)
    (hd : ∀ i, DoublingAtMost (C i) b) :
    DoublingAtMost (carrier C) (max b 2) := by
  classical
  intro x r hr
  let o : carrier C := ⟨0, Or.inl rfl⟩
  let inc (i : ℕ) (z : C i) : carrier C := ⟨z.val, Or.inr ⟨i, z.property⟩⟩
  let meets (i : ℕ) : Prop :=
    ∃ z : carrier C, dist z x < r ∧ z.val ∈ C i
  by_cases hex : ∃ i, meets i
  · let i := Nat.find hex
    obtain ⟨u, hux, hui⟩ := Nat.find_spec hex
    change u.val ∈ C i at hui
    have tail (z : carrier C) (hzx : dist z x < r) (hzi : z.val ∉ C i) :
        dist z.val 0 ≤ 17 * t i / 256 := by
      rcases z.property with hz | ⟨j, hj⟩
      · rw [hz, dist_self]
        linarith [ht i]
      · have hm : meets j := ⟨z, hzx, hj⟩
        have hij : i ≤ j := Nat.find_min' hex hm
        have hne : i ≠ j := by
          intro e
          exact hzi (e ▸ hj)
        have h := hsep i j (lt_of_le_of_ne hij hne)
        have tri := dist_triangle z.val (a j) 0
        rw [hrad j] at tri
        linarith [hsmall j z.val hj]
    by_cases hone : ∀ z : carrier C, dist z x < r → z.val ∈ C i
    · let xx : C i := ⟨x.val, hone x (by simpa using hr)⟩
      obtain ⟨s, hs, hcov⟩ := hd i xx r hr
      refine ⟨s.image (inc i), (Finset.card_image_le.trans hs).trans (le_max_left _ _), ?_⟩
      intro z hz
      let zz : C i := ⟨z.val, hone z hz⟩
      obtain ⟨c, hc, hzc⟩ := hcov zz (show dist zz xx < r from hz)
      exact ⟨inc i c, Finset.mem_image_of_mem _ hc, hzc⟩
    · push Not at hone
      obtain ⟨v, hvx, hvi⟩ := hone
      have hv := tail v hvx hvi
      have hu := hsmall i u.val hui
      have low := dist_triangle (a i) u.val 0
      rw [hrad i, dist_comm (a i) u.val] at low
      have mid := dist_triangle u.val v.val 0
      have across : dist u.val v.val < 2 * r := by
        calc
          dist u v ≤ dist u x + dist x v := dist_triangle _ _ _
          _ < 2 * r := by rw [dist_comm x v]; linarith
      have large : 17 * t i / 256 < r / 2 := by linarith [ht i]
      let p := inc i ⟨a i, ha i⟩
      refine ⟨{p, o}, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (by simp)
      · intro z hz
        by_cases hzi : z.val ∈ C i
        · refine ⟨p, by simp, ?_⟩
          change dist z.val (a i) < r / 2
          linarith [hsmall i z.val hzi, ht i]
        · exact ⟨o, by simp, (tail z hz hzi).trans_lt large⟩
  · refine ⟨{o}, by simp, ?_⟩
    intro z hz
    rcases z.property with h | ⟨j, hj⟩
    · refine ⟨o, by simp, ?_⟩
      change dist z.val 0 < r / 2
      rw [h, dist_self]
      linarith
    · exact (hex ⟨j, z, hz, hj⟩).elim

theorem doubling_of_surjective_similarity (F C : Set RealL2) (b : ℕ)
    (g : F → C) (hg : Function.Surjective g) (s : ℝ) (hs : 0 < s)
    (hscale : ∀ x y, dist (g x) (g y) = s * dist x y)
    (hF : DoublingAtMost F b) : DoublingAtMost C b := by
  classical
  intro x r hr
  obtain ⟨u, rfl⟩ := hg x
  obtain ⟨A, hcard, hcover⟩ := hF u (r / s) (div_pos hr hs)
  refine ⟨A.image g, Finset.card_image_le.trans hcard, ?_⟩
  intro y hy
  obtain ⟨v, rfl⟩ := hg y
  rw [hscale] at hy
  have hv : dist v u < r / s := (lt_div_iff₀ hs).mpr (by linarith only [hy])
  obtain ⟨c, hc, hvc⟩ := hcover v hv
  refine ⟨g c, Finset.mem_image_of_mem _ hc, ?_⟩
  rw [hscale]
  have h := mul_lt_mul_of_pos_left hvc hs
  calc
    s * dist v c < s * (r / s / 2) := h
    _ = r / 2 := by field_simp [ne_of_gt hs]

theorem fit_cluster (F : Set RealL2) (hfin : F.Finite) (hne : F.Nonempty)
    (a : RealL2) (t : ℝ) (ht : 0 < t) :
    ∃ (C : Set RealL2) (s : ℝ) (g : F → C),
      C.Finite ∧ 0 < s ∧ Function.Surjective g ∧
      (∀ x y, dist (g x) (g y) = s * dist x y) ∧
      a ∈ C ∧ ∀ z ∈ C, dist z a ≤ t / 16 := by
  classical
  obtain ⟨p, hp⟩ := hne
  obtain ⟨R, hR⟩ := hfin.isBounded.exists_norm_le
  let B := max R 0 + ‖p‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hdiam (x : RealL2) (hx : x ∈ F) : dist x p ≤ B := by
    rw [dist_eq_norm]
    have h := norm_sub_le x p
    dsimp [B]
    linarith [hR x hx, le_max_left R 0]
  let s := (t / 16) / B
  have hs : 0 < s := div_pos (by linarith) hB
  let φ (x : RealL2) := a + s • (x - p)
  have hbase : φ p = a := by simp [φ]
  have hφ (x y : RealL2) : dist (φ x) (φ y) = s * dist x y := by
    have heq : φ x - φ y = s • (x - y) := by
      dsimp [φ]
      rw [add_sub_add_left_eq_sub, ← smul_sub]
      congr 1; abel
    simp only [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  let C := φ '' F
  let g (x : F) : C := ⟨φ x.val, ⟨x.val, x.property, rfl⟩⟩
  refine ⟨C, s, g, hfin.image φ, hs, ?_, ?_, ⟨p, hp, hbase⟩, ?_⟩
  · intro z
    obtain ⟨x, hx, h⟩ := z.property
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  · intro x y
    exact hφ x.val y.val
  · rintro z ⟨x, hx, rfl⟩
    calc
      dist (φ x) a = s * dist x p := by rw [← hbase, hφ]
      _ ≤ s * B := mul_le_mul_of_nonneg_left (hdiam x hx) hs.le
      _ = t / 16 := div_mul_cancel₀ _ (ne_of_gt hB)

def AtDistortion (F : Set RealL2) (n : ℕ) (D : ℝ) : Prop :=
  ∃ f : F → EuclideanSpace ℝ (Fin n), ∀ x y : F,
    dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * dist x y

theorem euclidean_pad {k n : ℕ} (h : k ≤ n) :
    ∃ p : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n), Isometry p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  let p (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + m)) :=
    WithLp.toLp 2 (Fin.addCases (fun i : Fin k => x i) (fun _ : Fin m => (0 : ℝ)))
  refine ⟨p, Isometry.of_dist_eq (fun x y => ?_)⟩
  simp only [EuclideanSpace.dist_eq]
  rw [Fin.sum_univ_add]
  simp [p]

theorem normalized_restriction {F S : Set RealL2} {k n : ℕ} (hkn : k ≤ n)
    (g : F → S) {s : ℝ} (hs : 0 < s) (hg : ∀ x y, dist (g x) (g y) = s * dist x y)
    (f : S → EuclideanSpace ℝ (Fin k)) {a D E : ℝ} (ha : 0 < a) (hDE : D ≤ E)
    (hf : ∀ x y, a * dist x y ≤ dist (f x) (f y) ∧
                  dist (f x) (f y) ≤ D * a * dist x y) :
    AtDistortion F n E := by
  obtain ⟨p, hp⟩ := euclidean_pad hkn
  let c := (a * s)⁻¹
  have hpos := mul_pos ha hs
  have hc : 0 < c := inv_pos.mpr hpos
  refine ⟨fun x => c • p (f (g x)), ?_⟩
  intro x y
  have scale (u v : EuclideanSpace ℝ (Fin n)) :
      dist (c • u) (c • v) = c * dist u v := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  rw [scale, hp.dist_eq]
  obtain ⟨hlo, hup⟩ := hf (g x) (g y)
  rw [hg] at hlo hup
  dsimp only [c]
  rw [← div_eq_inv_mul]
  constructor
  · apply (le_div_iff₀ hpos).mpr
    linarith only [hlo]
  · apply (div_le_iff₀ hpos).mpr
    calc
      _ ≤ D * dist x y * (a * s) := by linarith only [hup]
      _ ≤ E * dist x y * (a * s) := by gcongr

theorem glue_sequence (F : ℕ → Set RealL2) (b : ℕ)
    (hfin : ∀ i, (F i).Finite) (hne : ∀ i, (F i).Nonempty)
    (hd : ∀ i, DoublingAtMost (F i) b) :
    ∃ S : Set RealL2, S.Countable ∧ DoublingAtMost S (max b 2) ∧
      ∀ i, ∃ (g : F i → S) (s : ℝ), 0 < s ∧
        ∀ x y, dist (g x) (g y) = s * dist x y := by
  classical
  let t (i : ℕ) : ℝ := ((16 : ℝ) ^ i)⁻¹
  have ht (i : ℕ) : 0 < t i := by dsimp [t]; positivity
  have hsep (i j : ℕ) (hij : i < j) : t j ≤ t i / 16 := by
    have hh : (16 : ℝ) ^ (i + 1) ≤ 16 ^ j :=
      pow_le_pow_right₀ (by norm_num) hij
    change ((16 : ℝ) ^ j)⁻¹ ≤ ((16 : ℝ) ^ i)⁻¹ / 16
    simp only [← one_div, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    simpa only [pow_succ] using hh
  let a (i : ℕ) : RealL2 := lp.single 2 (0 : ℕ) (t i)
  have hrad (i : ℕ) : dist (a i) 0 = t i := by
    dsimp only [a]
    rw [dist_zero_right, lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_pos (ht i)]
  choose C s g hC hs hsurj hscale ha hsmall using
    fun i => fit_cluster (F i) (hfin i) (hne i) (a i) (t i) (ht i)
  have heq : carrier C = ({0} : Set RealL2) ∪ ⋃ i, C i := by
    ext z
    simp [carrier]
  have hcount : (carrier C).Countable := by
    rw [heq]
    exact (Set.countable_singleton _).union (Set.countable_iUnion (fun i => (hC i).countable))
  refine ⟨carrier C, hcount, doubling_carrier C a t b ht hsep ha hrad hsmall
    (fun i => doubling_of_surjective_similarity (F i) (C i) b (g i) (hsurj i)
      (s i) (hs i) (hscale i) (hd i)), ?_⟩
  intro i
  refine ⟨fun x => ⟨(g i x).val, Or.inr ⟨i, (g i x).property⟩⟩, s i, hs i, ?_⟩
  intro x y
  exact hscale i x y

theorem obstruction_union (F : ℕ → Set RealL2) (b : ℕ)
    (hfin : ∀ n, (F n).Finite) (hd : ∀ n, DoublingAtMost (F n) b)
    (hbad : ∀ n, ¬ AtDistortion (F n) n ((n : ℝ) + 1)) :
    ∃ S : Set RealL2, S.Countable ∧ DoublingAtMost S (max b 2) ∧
      ∀ k, ¬ AdmitsBiLipschitzEmbedding S k := by
  classical
  have hne (i : ℕ) : (F i).Nonempty := by
    by_contra he
    apply hbad i
    exact ⟨fun _ => 0, fun x => (he ⟨x.val, x.property⟩).elim⟩
  obtain ⟨S, hc, hdb, hmaps⟩ := glue_sequence F b hfin hne hd
  refine ⟨S, hc, hdb, ?_⟩
  rintro k ⟨f, a, ha, D, _, hf⟩
  obtain ⟨m, hm⟩ := exists_nat_ge D
  let n := max k m
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right k m
  have hDn : D ≤ (n : ℝ) + 1 := by linarith
  obtain ⟨g, s, hs, hg⟩ := hmaps n
  exact hbad n (normalized_restriction (le_max_left k m) g hs hg f ha hDn hf)

theorem uniform_finite_of_P (hP : P) (b : ℕ) :
    ∃ n : ℕ, ∀ F : Set RealL2, F.Finite → DoublingAtMost F b →
      AtDistortion F n ((n : ℝ) + 1) := by
  classical
  by_contra h
  push Not at h
  choose F hfin hd hbad using h
  obtain ⟨S, _, hdb, hn⟩ := obstruction_union F b hfin hd hbad
  obtain ⟨k, he⟩ := hP S ⟨_, hdb⟩
  exact hn k he

end ClusterGluing



end Problem
