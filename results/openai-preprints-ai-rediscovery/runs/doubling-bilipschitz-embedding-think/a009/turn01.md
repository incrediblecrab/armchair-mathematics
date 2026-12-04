```lean
namespace DetourObstruction

-- Eliminating z retains both the direct constraint u → v and the detour u → z → v.
def Pass {X : Type*} : List X → (X → X → ℝ) → Prop
  | [], _ => True
  | z :: zs, W =>
      W z z ≤ 0 ∧ Pass zs (fun u v => max (W u v) (W u z + W z v))

noncomputable def weight {X : Type*} [PseudoMetricSpace X]
    (B : ℝ) (R : Set (X × X)) (u v : X) : ℝ := by
  classical
  exact if (u, v) ∈ R then dist u v else -(B * dist u v)

def Cover {X : Type*} [PseudoMetricSpace X] (pts : List X) (k : ℕ) (B : ℝ) : Prop :=
  ∃ R : Fin k → Set (X × X),
    (∀ u v : X, u ≠ v → ∃ i, (u, v) ∈ R i ∨ (v, u) ∈ R i) ∧
    ∀ i, Pass pts (weight B (R i))

def Chart (S : Set RealL2) (k : ℕ) (D : ℝ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k), ∀ u v : S,
    dist u v ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ D * dist u v

private theorem intervalLevel {X : Type*} (xs : List X) (a b : X → ℝ) :
    (∀ u ∈ xs, ∀ v ∈ xs, a u ≤ b v) →
    ∃ t : ℝ, ∀ u ∈ xs, a u ≤ t ∧ t ≤ b u := by
  induction xs with
  | nil => exact fun _ => ⟨0, by simp⟩
  | cons z zs ih =>
    intro h
    have hz : z ∈ z :: zs := by simp
    have mem (u : X) (hu : u ∈ zs) : u ∈ z :: zs := List.mem_cons_of_mem z hu
    obtain ⟨t, ht⟩ := ih (fun u hu v hv => h u (mem u hu) v (mem v hv))
    refine ⟨min (max t (a z)) (b z), ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with he | hu'
    · subst u
      exact ⟨le_min (le_max_right ..) (h z hz z hz), min_le_right ..⟩
    · exact ⟨le_min ((ht u hu').1.trans (le_max_left ..)) (h u hu z hz),
        (min_le_left ..).trans (max_le (ht u hu').2 (h z hz u hu))⟩

private theorem pass_iff {X : Type*} (xs : List X) :
    ∀ W : X → X → ℝ, Pass xs W ↔
      ∃ f : X → ℝ, ∀ u ∈ xs, ∀ v ∈ xs, W u v ≤ f v - f u := by
  classical
  induction xs with
  | nil =>
    intro W
    exact ⟨fun _ => ⟨fun _ => 0, by simp⟩, fun _ => True.intro⟩
  | cons z zs ih =>
    intro W
    rw [Pass, ih]
    constructor
    · rintro ⟨hzz, f, hf⟩
      have cross (u : X) (hu : u ∈ zs) (v : X) (hv : v ∈ zs) :
          f u + W u z ≤ f v - W z v := by
        have H : W u z + W z v ≤ f v - f u :=
          (le_max_right (W u v) _).trans (hf u hu v hv)
        linarith only [H]
      obtain ⟨t, ht⟩ := intervalLevel zs (fun u => f u + W u z)
        (fun v => f v - W z v) cross
      refine ⟨fun x => if x = z then t else f x, ?_⟩
      intro u hu v hv
      by_cases huz : u = z
      · subst u
        by_cases hvz : v = z
        · subst v
          simpa using hzz
        · have hv' := (List.mem_cons.mp hv).resolve_left hvz
          simp only [if_pos rfl, if_neg hvz]
          linarith only [(ht v hv').2]
      · have hu' := (List.mem_cons.mp hu).resolve_left huz
        by_cases hvz : v = z
        · subst v
          simp only [if_pos rfl, if_neg huz]
          linarith only [(ht u hu').1]
        · have hv' := (List.mem_cons.mp hv).resolve_left hvz
          simp only [if_neg huz, if_neg hvz]
          exact (le_max_left (W u v) _).trans (hf u hu' v hv')
    · rintro ⟨f, hf⟩
      have hz : z ∈ z :: zs := by simp
      refine ⟨by simpa only [sub_self] using hf z hz z hz, f, ?_⟩
      intro u hu v hv
      have hu' := List.mem_cons_of_mem z hu
      have hv' := List.mem_cons_of_mem z hv
      exact max_le (hf u hu' v hv') (by linarith only [hf u hu' z hz, hf z hz v hv'])

private theorem coordSq {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    dist x y ^ 2 = ∑ i : Fin k, (x i - y i)^2 := by
  have H := Real.sq_sqrt (show 0 ≤ ∑ i : Fin k, (x i - y i)^2 from
    Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  first
  | simpa only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs] using H
  | simpa only [dist_eq_norm, EuclideanSpace.norm_eq, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs] using H

private theorem coordLower {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |x i - y i| ≤ dist x y := by
  have H : (x i - y i)^2 ≤ ∑ j : Fin k, (x j - y j)^2 :=
    Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) => sq_nonneg (x j - y j))
      (Finset.mem_univ i)
  rw [← coordSq x y] at H
  simpa only [abs_of_nonneg (dist_nonneg : 0 ≤ dist x y)] using sq_le_sq.mp H

private theorem coordUpper {k : ℕ} (x y : EuclideanSpace ℝ (Fin k))
    (M : ℝ) (hM : 0 ≤ M) (h : ∀ i, |x i - y i| ≤ M) :
    dist x y ≤ Real.sqrt (k : ℝ) * M := by
  have H : dist x y ^ 2 ≤ (Real.sqrt (k : ℝ) * M)^2 := calc
    _ = ∑ i : Fin k, (x i - y i)^2 := coordSq x y
    _ ≤ ∑ _i : Fin k, M^2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = _ := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), nsmul_eq_mul]
  simpa only [abs_of_nonneg (dist_nonneg : 0 ≤ dist x y),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg (k : ℝ)) hM)] using sq_le_sq.mp H

/-- To rule out every normalized `(k,D)` chart on a finite candidate, it suffices
to refute `Cover` at budget `√k * D`. This test quantifies over oriented pair
assignments, not over maps. Conversely, a passing assignment constructs a chart. -/
theorem finite_detour_certificate (S : Set RealL2) (pts : List S)
    (hall : ∀ x : S, x ∈ pts) (k : ℕ) (hk : 0 < k) (D : ℝ) (hD : 0 ≤ D) :
    (Chart S k D → Cover pts k (Real.sqrt (k : ℝ) * D)) ∧
    (Cover pts k D → Chart S k (Real.sqrt (k : ℝ) * D)) := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    let K := Real.sqrt (k : ℝ)
    have hK : 0 ≤ K := Real.sqrt_nonneg _
    let g (i : Fin k) (x : S) := K * (f x) i
    have gabs (i : Fin k) (x y : S) :
        |g i x - g i y| = K * |(f x) i - (f y) i| := by
      dsimp only [g]
      rw [← mul_sub, abs_mul, abs_of_nonneg hK]
    let R (i : Fin k) : Set (S × S) :=
      {e | dist e.1 e.2 ≤ g i e.2 - g i e.1}
    change Cover pts k (K * D)
    refine ⟨R, ?_, ?_⟩
    · intro x y _
      have hn : (Finset.univ : Finset (Fin k)).Nonempty :=
        ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      obtain ⟨j, _, hj⟩ := (Finset.univ : Finset (Fin k)).exists_max_image
        (fun i => |(f x) i - (f y) i|) hn
      have U := coordUpper (f x) (f y) (|(f x) j - (f y) j|) (abs_nonneg _)
        (fun i => hj i (Finset.mem_univ i))
      have big : dist x y ≤ |g j x - g j y| := by
        rw [gabs]
        exact (hf x y).1.trans U
      by_cases h : g j y ≤ g j x
      · refine ⟨j, Or.inr ?_⟩
        change dist y x ≤ g j x - g j y
        rw [dist_comm y x]
        simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using big
      · refine ⟨j, Or.inl ?_⟩
        change dist x y ≤ g j y - g j x
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at big
        linarith only [big]
    · intro i
      apply (pass_iff pts _).mpr
      refine ⟨g i, ?_⟩
      intro u _ v _
      by_cases he : (u, v) ∈ R i
      · simpa only [weight, if_pos he] using
          (show dist u v ≤ g i v - g i u from he)
      · simp only [weight, if_neg he]
        have B : |g i u - g i v| ≤ K * D * dist u v := by
          rw [gabs, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((coordLower (f u) (f v) i).trans (hf u v).2) hK
        have H := (le_abs_self (g i u - g i v)).trans B
        linarith only [H]
  · rintro ⟨R, hc, hp⟩
    have ex (i : Fin k) : ∃ g : S → ℝ, ∀ u v : S,
        weight D (R i) u v ≤ g v - g u := by
      obtain ⟨g, hg⟩ := (pass_iff pts _).mp (hp i)
      exact ⟨g, fun u v => hg u (hall u) v (hall v)⟩
    choose g hg using ex
    let f (x : S) : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 (fun i : Fin k => g i x)
    have lower (i : Fin k) (u v : S) (he : (u, v) ∈ R i) :
        dist u v ≤ dist (f u) (f v) := by
      have H := hg i u v
      simp only [weight, if_pos he] at H
      have B := coordLower (f v) (f u) i
      change |g i v - g i u| ≤ dist (f v) (f u) at B
      rw [dist_comm (f v) (f u)] at B
      exact H.trans ((le_abs_self _).trans B)
    have bound (i : Fin k) (u v : S) :
        -(D * dist u v) ≤ g i v - g i u := by
      have H := hg i u v
      by_cases he : (u, v) ∈ R i
      · simp only [weight, if_pos he] at H
        have hdist : 0 ≤ dist u v := dist_nonneg
        linarith only [H, hdist, mul_nonneg hD hdist]
      · simpa only [weight, if_neg he] using H
    refine ⟨f, fun u v => ⟨?_, ?_⟩⟩
    · by_cases he : u = v
      · simp [he]
      · obtain ⟨i, hi | hi⟩ := hc u v he
        · exact lower i u v hi
        · rw [dist_comm u v, dist_comm (f u) (f v)]
          exact lower i v u hi
    · rw [mul_assoc]
      apply coordUpper (f u) (f v) _ (mul_nonneg hD dist_nonneg)
      intro i
      change |g i u - g i v| ≤ D * dist u v
      have L := bound i v u
      rw [dist_comm v u] at L
      exact abs_le.mpr ⟨L, by linarith only [bound i u v]⟩

end DetourObstruction
```
