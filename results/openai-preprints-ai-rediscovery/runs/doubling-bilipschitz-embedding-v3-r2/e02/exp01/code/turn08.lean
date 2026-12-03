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

open Filter Topology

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
      refine ⟨{p, o}, (Finset.card_insert_le _ _).trans (by simp), ?_⟩
      intro z hz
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
  calc
    s * dist v c < s * (r / s / 2) := mul_lt_mul_of_pos_left hvc hs
    _ = r / 2 := by field_simp [ne_of_gt hs]

theorem fit_cluster_diam (F : Set RealL2) (hfin : F.Finite) (hne : F.Nonempty)
    (a : RealL2) (t : ℝ) (ht : 0 < t) :
    ∃ (C : Set RealL2) (s : ℝ) (g : F → C),
      C.Finite ∧ 0 < s ∧ Function.Surjective g ∧
      (∀ x y, dist (g x) (g y) = s * dist x y) ∧
      a ∈ C ∧ ∀ z ∈ C, ∀ w ∈ C, dist z w ≤ t / 16 := by
  classical
  obtain ⟨p, hp⟩ := hne
  obtain ⟨R, hR⟩ := hfin.isBounded.exists_norm_le
  let B := 2 * max R 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hdiam (x y : RealL2) (hx : x ∈ F) (hy : y ∈ F) : dist x y ≤ B := by
    rw [dist_eq_norm]
    dsimp [B]
    linarith [norm_sub_le x y, hR x hx, hR y hy, le_max_left R 0]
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
  · rintro z ⟨x, hx, rfl⟩ w ⟨y, hy, rfl⟩
    calc
      dist (φ x) (φ y) = s * dist x y := hφ x y
      _ ≤ s * B := mul_le_mul_of_nonneg_left (hdiam x y hx hy) hs.le
      _ = t / 16 := div_mul_cancel₀ _ (ne_of_gt hB)

theorem finite_away_geometric_clusters (C : ℕ → Set RealL2) (a : ℕ → RealL2)
    (hfin : ∀ i, (C i).Finite)
    (hrad : ∀ i, dist (a i) 0 = ((16 : ℝ) ^ i)⁻¹)
    (hsmall : ∀ i z, z ∈ C i → dist z (a i) ≤ ((16 : ℝ) ^ i)⁻¹ / 16)
    (r : ℝ) (hr : 0 < r) :
    ((({0} : Set RealL2) ∪ ⋃ i, C i) \ Metric.ball 0 r).Finite := by
  classical
  have hlim : Tendsto (fun i : ℕ => ((16 : ℝ) ^ i)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (16 : ℝ)⁻¹ by norm_num) (by norm_num))
  have he : ∀ᶠ i : ℕ in atTop, ((16 : ℝ) ^ i)⁻¹ < r / 2 :=
    hlim.eventually (gt_mem_nhds (half_pos hr))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  apply ((Finset.range N).finite_toSet.biUnion (fun i _ => hfin i)).subset
  rintro z ⟨hz, hout⟩
  rcases hz with hzero | hu
  · have hz0 : z = 0 := hzero
    subst z
    exact (hout (Metric.mem_ball_self hr)).elim
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    have hiN : i < N := by
      by_contra! h
      apply hout
      change dist z 0 < r
      have htri := dist_triangle z (a i) 0
      rw [hrad i] at htri
      linarith [hsmall i z hi, hN i h]
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hiN, hi⟩

theorem compact_of_finite_away (S : Set RealL2) (h0 : 0 ∈ S)
    (hfin : ∀ r : ℝ, 0 < r → (S \ Metric.ball 0 r).Finite) : IsCompact S := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U hopen hcover
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover h0)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hopen j) 0 hj
  have hrest : S \ Metric.ball 0 r ⊆ ⋃ i, U i := fun _ hz => hcover hz.1
  obtain ⟨I, hI⟩ := (hfin r hr).isCompact.elim_finite_subcover U hopen hrest
  refine ⟨insert j I, ?_⟩
  intro z hz
  by_cases hb : z ∈ Metric.ball 0 r
  · exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_insert_self _ _, hball hb⟩
  · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hI ⟨hz, hb⟩)
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hzi⟩

theorem glue_sequence_compact (F : ℕ → Set RealL2) (b : ℕ)
    (hfin : ∀ i, (F i).Finite) (hne : ∀ i, (F i).Nonempty)
    (hd : ∀ i, DoublingAtMost (F i) b) :
    ∃ S : Set RealL2, 0 ∈ S ∧ S.Countable ∧ IsCompact S ∧
      (∀ r : ℝ, 0 < r → (S \ Metric.ball 0 r).Finite) ∧ DoublingAtMost S (max b 2) ∧
      ∀ i, ∃ (g : F i → S) (s : ℝ), 0 < s ∧
        ∀ x y, dist (g x) (g y) = s * dist x y := by
  classical
  let t (i : ℕ) : ℝ := ((16 : ℝ) ^ i)⁻¹
  have ht (i : ℕ) : 0 < t i := by dsimp [t]; positivity
  have hsep (i j : ℕ) (hij : i < j) : t j ≤ t i / 16 := by
    have hh : (16 : ℝ) ^ (i + 1) ≤ 16 ^ j := pow_le_pow_right₀ (by norm_num) hij
    change ((16 : ℝ) ^ j)⁻¹ ≤ ((16 : ℝ) ^ i)⁻¹ / 16
    simp only [← one_div, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    simpa only [pow_succ] using hh
  let a (i : ℕ) : RealL2 := lp.single 2 (0 : ℕ) (t i)
  have hrad (i : ℕ) : dist (a i) 0 = t i := by
    dsimp only [a]
    rw [dist_zero_right, lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_pos (ht i)]
  choose C s g hC hs hsurj hscale ha hdiam using
    fun i => fit_cluster_diam (F i) (hfin i) (hne i) (a i) (t i) (ht i)
  have hsmall (i : ℕ) (z : RealL2) (hz : z ∈ C i) : dist z (a i) ≤ t i / 16 :=
    hdiam i z hz (a i) (ha i)
  have heq : carrier C = ({0} : Set RealL2) ∪ ⋃ i, C i := by
    ext z
    simp [carrier]
  have hcount : (carrier C).Countable := by
    rw [heq]
    exact (Set.countable_singleton _).union (Set.countable_iUnion (fun i => (hC i).countable))
  have h0 : (0 : RealL2) ∈ carrier C := Or.inl rfl
  have haway (r : ℝ) (hr : 0 < r) : (carrier C \ Metric.ball 0 r).Finite := by
    rw [heq]
    exact finite_away_geometric_clusters C a hC hrad hsmall r hr
  refine ⟨carrier C, h0, hcount, compact_of_finite_away _ h0 haway, haway,
    doubling_carrier C a t b ht hsep ha hrad hsmall
      (fun i => doubling_of_surjective_similarity (F i) (C i) b (g i) (hsurj i)
        (s i) (hs i) (hscale i) (hd i)), ?_⟩
  intro i
  refine ⟨fun x => ⟨(g i x).val, Or.inr ⟨i, (g i x).property⟩⟩, s i, hs i, ?_⟩
  intro x y
  exact hscale i x y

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

theorem obstruction_union_compact (F : ℕ → Set RealL2) (b : ℕ)
    (hfin : ∀ n, (F n).Finite) (hd : ∀ n, DoublingAtMost (F n) b)
    (hbad : ∀ n, ¬ AtDistortion (F n) n ((n : ℝ) + 1)) :
    ∃ S : Set RealL2, 0 ∈ S ∧ S.Countable ∧ IsCompact S ∧
      (∀ r : ℝ, 0 < r → (S \ Metric.ball 0 r).Finite) ∧ DoublingAtMost S (max b 2) ∧
      ∀ k, ¬ AdmitsBiLipschitzEmbedding S k := by
  classical
  have hne (i : ℕ) : (F i).Nonempty := by
    by_contra he
    apply hbad i
    exact ⟨fun _ => 0, fun x => (he ⟨x.val, x.property⟩).elim⟩
  obtain ⟨S, h0, hc, hK, haway, hdb, hmaps⟩ := glue_sequence_compact F b hfin hne hd
  refine ⟨S, h0, hc, hK, haway, hdb, ?_⟩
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
  obtain ⟨S, _, _, _, _, hdb, hn⟩ := obstruction_union_compact F b hfin hd hbad
  obtain ⟨k, he⟩ := hP S ⟨_, hdb⟩
  exact hn k he

theorem atDistortion_of_finite (S : Set RealL2) (n : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hfin : ∀ F : Set RealL2, F.Finite → F ⊆ S → AtDistortion F n D) :
    AtDistortion S n D := by
  classical
  by_cases hne : S.Nonempty
  swap
  · exact ⟨fun _ => 0, fun x => (hne ⟨x.val, x.property⟩).elim⟩
  let o : S := ⟨hne.choose, hne.choose_spec⟩
  let E := EuclideanSpace ℝ (Fin n)
  let B (x : S) := Metric.closedBall (0 : E) (D * dist x o)
  let instB (x : S) : CompactSpace (B x) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) (D * dist x o))
  let K := ∀ x : S, B x
  let good (q : S × S) : Set K := {p |
    dist q.1 q.2 ≤ dist (p q.1).val (p q.2).val ∧
    dist (p q.1).val (p q.2).val ≤ D * dist q.1 q.2}
  have closed (q : S × S) : IsClosed (good q) := by
    have hc (x : S) : Continuous (fun p : K => (p x).val) :=
      continuous_subtype_val.comp (continuous_apply x)
    exact (isClosed_le continuous_const ((hc q.1).dist (hc q.2))).inter
      (isClosed_le ((hc q.1).dist (hc q.2)) continuous_const)
  by_contra hn
  have cover : Set.univ ⊆ ⋃ q : S × S, (good q)ᶜ := by
    intro p _
    by_contra h
    apply hn
    refine ⟨fun x => (p x).val, fun x y => ?_⟩
    by_contra hxy
    exact h (Set.mem_iUnion.mpr ⟨(x, y), hxy⟩)
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover _ (fun q => (closed q).isOpen_compl) cover
  let A := insert o (J.image Prod.fst ∪ J.image Prod.snd)
  let F : Set RealL2 := Subtype.val '' (A : Set S)
  have incl (x : S) (hx : x ∈ A) : x.val ∈ F := ⟨x, hx, rfl⟩
  have ho : o ∈ A := Finset.mem_insert_self _ _
  let u (x : S) (hx : x ∈ A) : F := ⟨x.val, incl x hx⟩
  have du (x y : S) (hx : x ∈ A) (hy : y ∈ A) :
      dist (u x hx) (u y hy) = dist x y := rfl
  obtain ⟨f, hf⟩ := hfin F (A.finite_toSet.image _) (by
    rintro z ⟨x, _, rfl⟩
    exact x.property)
  let v (x : S) : E := if hx : x ∈ A then f (u x hx) - f (u o ho) else 0
  have hv (x : S) : v x ∈ B x := by
    change dist (v x) 0 ≤ D * dist x o
    by_cases hx : x ∈ A
    · simpa only [v, dite_eq_left hx, dist_zero_right, ← dist_eq_norm, du] using
        (hf (u x hx) (u o ho)).2
    · simpa only [v, dite_eq_right hx, dist_self] using
        mul_nonneg hD (dist_nonneg : 0 ≤ dist x o)
  let p : K := fun x => ⟨v x, hv x⟩
  obtain ⟨q, hq, hbad⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ p))
  have hx : q.1 ∈ A := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hq))
  have hy : q.2 ∈ A := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hq))
  apply hbad
  change dist q.1 q.2 ≤ dist (v q.1) (v q.2) ∧ dist (v q.1) (v q.2) ≤ D * dist q.1 q.2
  simpa only [v, dite_eq_left hx, dite_eq_left hy, dist_sub_right, du] using
    (hf (u q.1 hx) (u q.2 hy))

theorem doubling_subset_sq {S F : Set RealL2} {b : ℕ}
    (hFS : F ⊆ S) (hd : DoublingAtMost S b) : DoublingAtMost F (b * b) := by
  classical
  intro x r hr
  let inc (z : F) : S := ⟨z.val, hFS z.property⟩
  obtain ⟨A, hA, hcovA⟩ := hd (inc x) r hr
  choose B hB hcovB using fun c : S => hd c (r / 2) (half_pos hr)
  let T := A.biUnion B
  have hcard : T.card ≤ b * b := by
    calc
      T.card ≤ ∑ c ∈ A, (B c).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ A, b := Finset.sum_le_sum (fun c _ => hB c)
      _ = A.card * b := by simp
      _ ≤ b * b := Nat.mul_le_mul_right _ hA
  let hit (w : S) := ∃ z : F, dist (inc z) w < r / 2 / 2
  let q (w : S) : F := if h : hit w then h.choose else x
  have hq (w : S) (h : hit w) : dist (inc (q w)) w < r / 2 / 2 := by
    simpa only [q, dite_eq_left h] using h.choose_spec
  refine ⟨T.image q, Finset.card_image_le.trans hcard, ?_⟩
  intro z hz
  obtain ⟨c, hc, hzc⟩ := hcovA (inc z) hz
  obtain ⟨w, hw, hzw⟩ := hcovB c (inc z) hzc
  refine ⟨q w, Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨c, hc, hw⟩), ?_⟩
  have hwq := hq w ⟨z, hzw⟩
  calc
    dist z (q w) = dist (inc z) (inc (q w)) := rfl
    _ ≤ dist (inc z) w + dist w (inc (q w)) := dist_triangle _ _ _
    _ < r / 2 := by rw [dist_comm w (inc (q w))]; linarith

theorem P_of_uniform_finite (h : ∀ b : ℕ, ∃ n : ℕ, ∀ F : Set RealL2,
    F.Finite → DoublingAtMost F b → AtDistortion F n ((n : ℝ) + 1)) : P := by
  rintro S ⟨b, hb⟩
  obtain ⟨n, hn⟩ := h (b * b)
  obtain ⟨f, hf⟩ := atDistortion_of_finite S n ((n : ℝ) + 1) (by positivity)
    (fun F hfin hFS => hn F hfin (doubling_subset_sq hFS hb))
  have hD : 1 ≤ (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨n, f, 1, by norm_num, (n : ℝ) + 1, hD, by simpa using hf⟩

theorem P_iff_uniform_finite :
    P ↔ ∀ b : ℕ, ∃ n : ℕ, ∀ F : Set RealL2,
      F.Finite → DoublingAtMost F b → AtDistortion F n ((n : ℝ) + 1) :=
  ⟨uniform_finite_of_P, P_of_uniform_finite⟩

theorem notP_iff_finite_obstructions :
    ¬ P ↔ ∃ (b : ℕ) (F : ℕ → Set RealL2),
      (∀ n, (F n).Finite) ∧ (∀ n, DoublingAtMost (F n) b) ∧
      ∀ n, ¬ AtDistortion (F n) n ((n : ℝ) + 1) := by
  classical
  constructor
  · intro hn
    have h := mt P_iff_uniform_finite.mpr hn
    push Not at h
    obtain ⟨b, hb⟩ := h
    choose F hfin hd hbad using hb
    exact ⟨b, F, hfin, hd, hbad⟩
  · rintro ⟨b, F, hfin, hd, hbad⟩ hp
    obtain ⟨n, hn⟩ := uniform_finite_of_P hp b
    exact hbad n (hn (F n) (hfin n) (hd n))

theorem notP_iff_compact_sequence_counterexample :
    ¬ P ↔ ∃ S : Set RealL2, 0 ∈ S ∧ S.Countable ∧ IsCompact S ∧
      (∀ r : ℝ, 0 < r → (S \ Metric.ball 0 r).Finite) ∧ IsDoubling S ∧
      ∀ k, ¬ AdmitsBiLipschitzEmbedding S k := by
  constructor
  · intro hn
    obtain ⟨b, F, hfin, hd, hbad⟩ := notP_iff_finite_obstructions.mp hn
    obtain ⟨S, h0, hc, hK, haway, hdb, hnS⟩ := obstruction_union_compact F b hfin hd hbad
    exact ⟨S, h0, hc, hK, haway, ⟨_, hdb⟩, hnS⟩
  · rintro ⟨S, _, _, _, _, hd, hnS⟩ hp
    obtain ⟨k, he⟩ := hp S hd
    exact hnS k he

end ClusterGluing



end Problem
