```lean
/-- Either there are more than `q` bad balls separated relative to the larger
of their two radii, or at most `q` anchors suffice: their Whitney balls are
good, and the distance coordinates of the anchors detect all remaining long
pairs. `Bad` need not be monotone. -/
theorem whitney_hard_ball_packing
    {X : Type*} [MetricSpace X] (T : Finset X) (hT : T.Nonempty)
    (Bad : Finset X → Prop) (hs : ∀ a ∈ T, ¬ Bad {a})
    (q m : ℕ) (hq : 0 < q) :
    (∃ J : Finset (X × X), q < J.card ∧
      (∀ i ∈ J, i.1 ∈ T ∧ i.2 ∈ T ∧ 0 < dist i.2 i.1 ∧
        Bad (T.filter (fun x => dist x i.1 ≤ dist i.2 i.1))) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        8 * (2 : ℝ)^m * max (dist i.2 i.1) (dist j.2 j.1) ≤ dist i.1 j.1) ∨
    (∃ A : Finset X, A ⊆ T ∧ A.Nonempty ∧ A.card ≤ q ∧
      ∃ h : X → ℝ, (∀ x, 0 ≤ h x) ∧
        (∀ x y, h x - h y ≤ dist x y) ∧
        (∀ a ∈ T, ¬ Bad (T.filter (fun x => dist x a ≤ h a / 8))) ∧
        ∀ x y, 4 * (2 : ℝ)^m * h x ≤ dist x y →
          ∃ c ∈ A, dist x y ≤ 2 * |dist x c - dist y c|) := by
  classical
  let K := (2 : ℝ)^m
  have pow1 (n : ℕ) : 1 ≤ (2 : ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; linarith
  have hK : 1 ≤ K := pow1 m
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let ball (a : X) (r : ℝ) := T.filter (fun x => dist x a ≤ r)
  let R (i : X × X) := dist i.2 i.1
  let I := (T.product T).filter (fun i => Bad (ball i.1 (R i)))
  have singleton (a : X) (ha : a ∈ T) : ball a 0 = {a} := by
    ext z
    constructor
    · intro hz
      have hd : dist z a ≤ 0 := (Finset.mem_filter.mp hz).2
      exact Finset.mem_singleton.mpr (dist_eq_zero.mp (le_antisymm hd dist_nonneg))
    · intro hz
      have he := Finset.mem_singleton.mp hz
      subst z
      exact Finset.mem_filter.mpr ⟨ha, by simp⟩
  have facts (i : X × X) (hi : i ∈ I) :
      i.1 ∈ T ∧ i.2 ∈ T ∧ 0 < R i ∧ Bad (ball i.1 (R i)) := by
    have hm : i ∈ T.product T := (Finset.mem_filter.mp hi).1
    obtain ⟨ha, hu⟩ := Finset.mem_product.mp hm
    have hb : Bad (ball i.1 (R i)) := (Finset.mem_filter.mp hi).2
    refine ⟨ha, hu, ?_, hb⟩
    by_contra! hn
    have he : R i = 0 := le_antisymm hn dist_nonneg
    rw [he, singleton i.1 ha] at hb
    exact hs i.1 ha hb

  -- Smallest radius first: an excluded ball is blocked by a center at
  -- distance strictly less than the exclusion multiple of its own radius.
  have selectBalls (n : ℕ) : ∀ B : Finset (X × X), B ⊆ I → B.card ≤ n →
      ∃ J : Finset (X × X), J ⊆ B ∧
        (∀ i ∈ J, ∀ j ∈ J, i ≠ j → 8*K*max (R i) (R j) ≤ dist i.1 j.1) ∧
        ∀ i ∈ B, ∃ j ∈ J, dist i.1 j.1 < 8*K*R i := by
    induction n with
    | zero =>
      intro B _ hn
      have he : B = ∅ := Finset.card_eq_zero.mp (by omega)
      subst B
      exact ⟨∅, by simp, by simp, by simp⟩
    | succ n ih =>
      intro B hBI hn
      by_cases hB : B.Nonempty
      · obtain ⟨a, ha, least⟩ := B.exists_min_image R hB
        let C := B.filter (fun j => 8*K*R j ≤ dist j.1 a.1)
        have sub : C ⊆ B := Finset.filter_subset _ _
        have out : a ∉ C := by
          intro haC
          have hd : 8*K*R a ≤ dist a.1 a.1 := (Finset.mem_filter.mp haC).2
          rw [dist_self] at hd
          exact (not_le_of_gt (mul_pos (mul_pos (by norm_num) hK0)
            (facts a (hBI ha)).2.2.1)) hd
        have hcard : C.card < B.card :=
          Finset.card_lt_card (show C ⊂ B from ⟨sub, fun inc => out (inc ha)⟩)
        obtain ⟨J, hJC, sep, cov⟩ :=
          ih C (fun _ hz => hBI (sub hz)) (by omega)
        have apart (j : X × X) (hj : j ∈ J) :
            8*K*max (R j) (R a) ≤ dist j.1 a.1 := by
          rw [max_eq_left (least j (sub (hJC hj)))]
          exact (Finset.mem_filter.mp (hJC hj)).2
        refine ⟨insert a J, ?_, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with he | hj
          · simpa only [he] using ha
          · exact sub (hJC hj)
        · intro i hi j hj hij
          by_cases hia : i = a
          · subst i
            rw [max_comm (R a) (R j), dist_comm a.1 j.1]
            exact apart j ((Finset.mem_insert.mp hj).resolve_left hij.symm)
          · have hi' := (Finset.mem_insert.mp hi).resolve_left hia
            by_cases hja : j = a
            · subst j
              exact apart i hi'
            · exact sep i hi' j ((Finset.mem_insert.mp hj).resolve_left hja) hij
        · intro i hi
          by_cases hc : i ∈ C
          · obtain ⟨j, hj, hd⟩ := cov i hc
            exact ⟨j, Finset.mem_insert_of_mem hj, hd⟩
          · exact ⟨a, Finset.mem_insert_self ..,
              lt_of_not_ge (fun e => hc (Finset.mem_filter.mpr ⟨hi, e⟩))⟩
      · exact ⟨∅, Finset.empty_subset _, by simp, fun i hi => (hB ⟨i, hi⟩).elim⟩
  obtain ⟨J, hJI, sep, cov⟩ := selectBalls I.card I (fun _ hi => hi) le_rfl
  by_cases large : q < J.card
  · exact Or.inl ⟨J, large, fun i hi => facts i (hJI hi), sep⟩
  right
  have anchors : ∃ A : Finset X, A ⊆ T ∧ A.Nonempty ∧ A.card ≤ q ∧
      ∀ i ∈ I, ∃ z ∈ A, dist i.1 z < 8*K*R i := by
    by_cases hJ : J.Nonempty
    · refine ⟨J.image Prod.fst, ?_, ?_,
        Finset.card_image_le.trans (le_of_not_gt large), ?_⟩
      · intro z hz
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        exact (facts j (hJI hj)).1
      · obtain ⟨j, hj⟩ := hJ
        exact ⟨j.1, Finset.mem_image_of_mem Prod.fst hj⟩
      · intro i hi
        obtain ⟨j, hj, hd⟩ := cov i hi
        exact ⟨j.1, Finset.mem_image_of_mem Prod.fst hj, hd⟩
    · obtain ⟨z, hz⟩ := hT
      refine ⟨{z}, ?_, ⟨z, Finset.mem_singleton_self _⟩, ?_, ?_⟩
      · intro w hw
        simpa only [Finset.mem_singleton.mp hw] using hz
      · simpa only [Finset.card_singleton] using hq
      · intro i hi
        obtain ⟨j, hj, _⟩ := cov i hi
        exact (hJ ⟨j, hj⟩).elim
  obtain ⟨A, hAT, hA, hqA, hit⟩ := anchors
  have nearest (x : X) : ∃ c ∈ A, ∀ z ∈ A, dist x c ≤ dist x z :=
    A.exists_min_image (fun z => dist x z) hA
  choose v hv vmin using nearest
  let h (x : X) := dist x (v x) / K
  have nonneg (x : X) : 0 ≤ h x := div_nonneg dist_nonneg hK0.le
  have scale (x : X) : K * h x = dist x (v x) := by
    dsimp only [h]
    field_simp [ne_of_gt hK0] <;> ring
  refine ⟨A, hAT, hA, hqA, h, nonneg, ?_, ?_, ?_⟩
  · intro x y
    have tri := (vmin x (v y) (hv y)).trans (dist_triangle x y (v y))
    dsimp only [h]
    rw [← sub_div, div_le_iff₀ hK0]
    nlinarith only [tri, mul_nonneg (dist_nonneg : 0 ≤ dist x y) (sub_nonneg.mpr hK)]
  · intro a ha hb
    change Bad (ball a (h a / 8)) at hb
    have hmem : a ∈ ball a (h a / 8) :=
      Finset.mem_filter.mpr ⟨ha, by rw [dist_self]; exact div_nonneg (nonneg a) (by norm_num)⟩
    obtain ⟨u, hu, furthest⟩ :=
      (ball a (h a / 8)).exists_max_image (fun z => dist z a) ⟨a, hmem⟩
    have huT : u ∈ T := (Finset.mem_filter.mp hu).1
    have hur : dist u a ≤ h a / 8 := (Finset.mem_filter.mp hu).2
    have he : ball a (h a / 8) = ball a (R (a,u)) := by
      ext z
      constructor
      · intro hz
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, furthest z hz⟩
      · intro hz
        have hd : dist z a ≤ dist u a := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hd.trans hur⟩
    have hi : (a,u) ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, huT⟩, he ▸ hb⟩
    obtain ⟨z, hz, hd⟩ := hit (a,u) hi
    change dist a z < 8*K*dist u a at hd
    nlinarith only [hd, vmin a z hz, scale a, mul_le_mul_of_nonneg_left hur hK0.le]
  · intro x y hfar
    refine ⟨v x, hv x, ?_⟩
    change 4*K*h x ≤ dist x y at hfar
    have tri := dist_triangle x (v x) y
    rw [dist_comm (v x) y] at tri
    nlinarith only [tri, hfar, scale x, neg_abs_le (dist x (v x) - dist y (v x))]
```
