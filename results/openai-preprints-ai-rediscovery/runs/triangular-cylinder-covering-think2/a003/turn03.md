```lean
open scoped Pointwise

private theorem chart_uniform_tube {X : Type*} [PseudoMetricSpace X]
    {K W : Set X} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, Metric.ball x r ⊆ W := by
  classical
  have loc (k : K) : ∃ d : ℝ, 0 < d ∧ Metric.ball k.val (2*d) ⊆ W := by
    obtain ⟨e, he, h⟩ := Metric.isOpen_iff.mp hW k.val (hKW k.property)
    exact ⟨e/2, by positivity, by rwa [show 2*(e/2) = e by ring]⟩
  choose d hd hball using loc
  let V (k : K) := Metric.ball k.val (d k)
  have hcov : K ⊆ ⋃ k : K, V k := by
    intro x hx
    let k : K := ⟨x,hx⟩
    refine mem_iUnion.mpr ⟨k, ?_⟩
    change x ∈ Metric.ball x (d k)
    exact Metric.mem_ball_self (hd k)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V (fun _ => Metric.isOpen_ball) hcov
  have small (t : Finset K) : ∃ r : ℝ, 0 < r ∧ ∀ k ∈ t, r ≤ d k := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert k t hk ih =>
      obtain ⟨r, hr, h⟩ := ih
      refine ⟨min r (d k), lt_min hr (hd k), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h j hj)
  obtain ⟨r, hr, hrd⟩ := small s
  refine ⟨r, hr, ?_⟩
  intro x hx y hy
  obtain ⟨k, hxk⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hk, hxk⟩ := mem_iUnion.mp hxk
  apply hball k
  change dist y k.val < 2*d k
  change dist y x < r at hy
  change dist x k.val < d k at hxk
  linarith only [dist_triangle y x k.val, hy, hxk, hrd k hk]

private theorem chart_box_from_vertices {n : ℕ} (l u : Fin n → ℚ)
    {C : Set (Fin n → ℝ)} (hC : Convex ℝ C)
    (hv : ∀ f : Fin n → Bool,
      (fun j => ((if f j = true then u j else l j : ℚ) : ℝ)) ∈ C)
    {x : Fin n → ℝ} (hx : ∀ j, (l j : ℝ) < x j ∧ x j < (u j : ℝ)) :
    x ∈ C := by
  classical
  let v (s : Finset (Fin n)) (f : Fin n → Bool) (j : Fin n) : ℝ :=
    if j ∈ s then x j else ((if f j = true then u j else l j : ℚ) : ℝ)
  have H (s : Finset (Fin n)) : ∀ f : Fin n → Bool, v s f ∈ C := by
    induction s using Finset.induction_on with
    | empty =>
      intro f
      simpa [v] using hv f
    | @insert j s hj ih =>
      intro f
      let t := (x j - (l j : ℝ)) / ((u j : ℝ) - (l j : ℝ))
      have hd : 0 < (u j : ℝ) - (l j : ℝ) := sub_pos.mpr ((hx j).1.trans (hx j).2)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hx j).1.le) hd.le
      have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith only [(hx j).2])
      have hmul : t * ((u j : ℝ) - (l j : ℝ)) = x j - (l j : ℝ) :=
        div_mul_cancel₀ _ hd.ne'
      let g (b : Bool) := Function.update f j b
      have hm := hC (ih (g false)) (ih (g true)) (sub_nonneg.mpr ht') ht
        (show 1-t+t=1 by ring)
      have he : (1-t) • v s (g false) + t • v s (g true) = v (insert j s) f := by
        funext i
        change (1-t)*v s (g false) i + t*v s (g true) i = _
        by_cases hij : i = j
        · subst i
          simp [v, g, hj] <;> linarith only [hmul]
        · simp [v, g, hij, Function.update_of_ne hij] <;> ring
      rw [← he]
      exact hm
  simpa [v] using H Finset.univ (fun _ => false)

theorem rational_polytope_finite_chart_test
    {n m : ℕ} {K W : Set (Fin n → ℝ)} (hK : IsCompact K) (hc : Convex ℝ K)
    (hW : IsOpen W) (hKW : K ⊆ W)
    (F : Fin m → (Fin n → ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (U : Fin m → Set (ℝ × ℝ)) {δ : ℝ}
    (hcover : ∀ x ∈ W, ∃ i, Metric.ball (F i x) δ ⊆ U i) :
    let pt := fun (q : Fin n → ℚ) (j : Fin n) => (q j : ℝ)
    ∃ s : Finset (Fin n → ℚ),
      let Q := convexHull ℝ (pt '' (↑s : Set (Fin n → ℚ)))
      K ⊆ interior Q ∧ Q ⊆ W ∧
        ∀ G : Fin m → (Fin n → ℝ) →ₗ[ℝ] (ℝ × ℝ),
          (∀ i, ∀ q ∈ s, dist (G i (pt q)) (F i (pt q)) < δ) →
          ∀ x ∈ Q, ∃ i, G i x ∈ U i := by
  classical
  intro pt
  obtain ⟨r, hr, hnear⟩ := chart_uniform_tube hK hW hKW
  let T : Set (Fin n → ℝ) := K + Metric.ball 0 r
  have hTc : Convex ℝ T := hc.add (convex_ball _ _)
  have hTW : T ⊆ W := by
    rintro _ ⟨z,hz,e,he,rfl⟩
    apply hnear z hz
    simpa [Metric.mem_ball, dist_eq_norm, add_comm z e] using he
  have lo (k : K) (j : Fin n) :
      ∃ a : ℚ, k.val j - r < (a : ℝ) ∧ (a : ℝ) < k.val j :=
    exists_rat_btwn (by linarith)
  have hi (k : K) (j : Fin n) :
      ∃ b : ℚ, k.val j < (b : ℝ) ∧ (b : ℝ) < k.val j + r :=
    exists_rat_btwn (by linarith)
  choose l hl₁ hl₂ using lo
  choose u hu₁ hu₂ using hi
  let box (k : K) : Set (Fin n → ℝ) :=
    ⋂ j, (fun x : Fin n → ℝ => x j) ⁻¹' Ioo (l k j : ℝ) (u k j : ℝ)
  have hbo (k : K) : IsOpen (box k) :=
    isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)
  have hcov : K ⊆ ⋃ k : K, box k := by
    intro x hx
    let k : K := ⟨x,hx⟩
    refine mem_iUnion.mpr ⟨k, ?_⟩
    apply mem_iInter.mpr
    intro j
    exact ⟨hl₂ k j, hu₁ k j⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover box hbo hcov
  let v (k : K) (f : Fin n → Bool) (j : Fin n) : ℚ :=
    if f j = true then u k j else l k j
  let s := t.biUnion fun k => Finset.univ.image (v k)
  let Q := convexHull ℝ (pt '' (↑s : Set (Fin n → ℚ)))
  have hvert (k : K) (hk : k ∈ t) (f : Fin n → Bool) : pt (v k f) ∈ Q := by
    apply subset_convexHull
    refine ⟨v k f, ?_, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩⟩
  have hboxQ (k : K) (hk : k ∈ t) : box k ⊆ Q := by
    intro x hx
    apply chart_box_from_vertices (l k) (u k) (convex_convexHull ℝ _)
    · exact hvert k hk
    · simpa only [box, mem_iInter, mem_preimage, mem_Ioo] using hx
  have hQW : Q ⊆ W := by
    suffices h : pt '' (↑s : Set (Fin n → ℚ)) ⊆ T from (convexHull_min h hTc).trans hTW
    rintro _ ⟨q,hq,rfl⟩
    change q ∈ t.biUnion (fun k => Finset.univ.image (v k)) at hq
    obtain ⟨k, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hq
    have hpi (j : Fin n) : dist (pt (v k f) j) (k.val j) < r := by
      have inside (y : ℝ) (h₁ : k.val j-r < y) (h₂ : y < k.val j+r) :
          dist y (k.val j) < r := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      cases hj : f j with
      | false =>
        simpa [pt,v,hj] using inside _ (hl₁ k j) (by linarith only [hl₂ k j, hr])
      | true =>
        simpa [pt,v,hj] using inside _ (by linarith only [hu₁ k j, hr]) (hu₂ k j)
    have hd : dist (pt (v k f)) k.val < r := by
      first
      | exact (dist_pi_lt_iff hr).mpr hpi
      | exact (dist_pi_lt_iff_of_pos hr).mpr hpi
      | exact?
    refine ⟨k.val, k.property, pt (v k f) - k.val, ?_, by abel⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hd
  refine ⟨s, ?_, hQW, ?_⟩
  · intro x hx
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hk, hxk⟩ := mem_iUnion.mp hxk
    exact interior_maximal (hboxQ k hk) (hbo k) hxk
  · intro G hG x hx
    obtain ⟨i, hi⟩ := hcover x (hQW hx)
    refine ⟨i, hi ?_⟩
    let D := G i - F i
    have hpre : Convex ℝ (D ⁻¹' Metric.ball (0 : ℝ × ℝ) δ) := by
      first
      | exact (convex_ball (0 : ℝ × ℝ) δ).linear_preimage D
      | intro a ha b hb l t hl ht hlt
        change D (l • a + t • b) ∈ _
        rw [map_add, map_smul, map_smul]
        exact (convex_ball (0 : ℝ × ℝ) δ) ha hb hl ht hlt
    have hpts : pt '' (↑s : Set (Fin n → ℚ)) ⊆ D ⁻¹' Metric.ball 0 δ := by
      rintro _ ⟨q,hq,rfl⟩
      change dist (G i (pt q) - F i (pt q)) 0 < δ
      simpa [dist_eq_norm] using hG i q hq
    have H := convexHull_min hpts hpre hx
    change dist (G i x - F i x) 0 < δ at H
    simpa [Metric.mem_ball, dist_eq_norm] using H
```
