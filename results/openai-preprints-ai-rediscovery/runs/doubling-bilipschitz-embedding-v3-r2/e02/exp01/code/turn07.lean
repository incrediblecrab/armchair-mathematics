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

def AtDistortion (F : Set RealL2) (n : ℕ) (D : ℝ) : Prop :=
  ∃ f : F → EuclideanSpace ℝ (Fin n), ∀ x y : F,
    dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * dist x y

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
  let instB (x : S) : CompactSpace (B x) := by
    change CompactSpace (Metric.closedBall (0 : E) (D * dist x o))
    first
    | exact isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    | infer_instance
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
    · simpa only [v, dif_pos hx, dist_zero_right, ← dist_eq_norm, du] using
        (hf (u x hx) (u o ho)).2
    · simpa only [v, dif_neg hx, dist_self] using mul_nonneg hD (dist_nonneg : 0 ≤ dist x o)
  let p : K := fun x => ⟨v x, hv x⟩
  obtain ⟨q, hq, hbad⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ p))
  have hx : q.1 ∈ A := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hq))
  have hy : q.2 ∈ A := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hq))
  apply hbad
  change dist q.1 q.2 ≤ dist (v q.1) (v q.2) ∧ dist (v q.1) (v q.2) ≤ D * dist q.1 q.2
  simpa only [v, dif_pos hx, dif_pos hy, dist_sub_right, du] using (hf (u q.1 hx) (u q.2 hy))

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
    simpa only [q, dif_pos h] using h.choose_spec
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
  exact ⟨n, f, 1, by norm_num, (n : ℝ) + 1, by positivity, by simpa using hf⟩

end ClusterGluing



end Problem
