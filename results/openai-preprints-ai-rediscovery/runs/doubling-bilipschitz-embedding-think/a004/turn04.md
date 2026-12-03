```lean
private theorem menuNet {X : Type*} [PseudoMetricSpace X] (T : Finset X) (r : X → ℝ) :
    ∃ A : Finset X, A ⊆ T ∧
      (∀ a ∈ A, ∀ z ∈ A, a ≠ z → min (r a) (r z) ≤ dist a z) ∧
      ∀ x ∈ T, x ∈ A ∨ ∃ a ∈ A, dist x a < min (r x) (r a) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert x T hx ih =>
    obtain ⟨A, hA, sep, cov⟩ := ih
    by_cases h : ∃ a ∈ A, dist x a < min (r x) (r a)
    · refine ⟨A, fun z hz => Finset.mem_insert_of_mem (hA hz), sep, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with he | hz
      · rw [he]
        exact Or.inr h
      · exact cov z hz
    · push_neg at h
      refine ⟨insert x A, ?_, ?_, ?_⟩
      · intro z hz
        exact Finset.mem_insert.mpr ((Finset.mem_insert.mp hz).imp id (fun hz => hA hz))
      · intro u hu v hv hne
        by_cases he : u = x
        · subst u
          exact h v ((Finset.mem_insert.mp hv).resolve_left hne.symm)
        · have hu' := (Finset.mem_insert.mp hu).resolve_left he
          rcases Finset.mem_insert.mp hv with hev | hv'
          · rw [hev, min_comm, dist_comm]
            exact h u hu'
          · exact sep u hu' v hv' hne
      · intro z hz
        rcases Finset.mem_insert.mp hz with he | hz'
        · exact Or.inl (Finset.mem_insert.mpr (Or.inl he))
        · rcases cov z hz' with hzA | ⟨a, ha, hd⟩
          · exact Or.inl (Finset.mem_insert_of_mem hzA)
          · exact Or.inr ⟨a, Finset.mem_insert_of_mem ha, hd⟩

private theorem menuColor {X : Type*} (R : X → X → Prop)
    (sym : ∀ x y, R x y → R y x) (N : ℕ) (T : Finset X)
    (deg : ∀ x ∈ T, ∀ A : Finset X, A ⊆ T → (∀ y ∈ A, R x y) → A.card ≤ N) :
    ∃ c : X → Fin (N+1), ∀ x ∈ T, ∀ y ∈ T, x ≠ y → R x y → c x ≠ c y := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert x T hx ih =>
    obtain ⟨c, hc⟩ := ih (fun z hz A hA hR =>
      deg z (Finset.mem_insert_of_mem hz) A
        (fun a ha => Finset.mem_insert_of_mem (hA ha)) hR)
    let A := T.filter (R x)
    have hA : A.card ≤ N := deg x (Finset.mem_insert_self ..) A
      (fun a ha => Finset.mem_insert_of_mem (Finset.mem_filter.mp ha).1)
      (fun a ha => (Finset.mem_filter.mp ha).2)
    have free : ∃ j : Fin (N+1), j ∉ A.image c := by
      by_contra! H
      have hsub : (Finset.univ : Finset (Fin (N+1))) ⊆ A.image c := fun j _ => H j
      have hh := (Finset.card_le_card hsub).trans Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin] at hh
      omega
    obtain ⟨j, hj⟩ := free
    let f (z : X) := if z = x then j else c z
    have diff (z : X) (hz : z ∈ T) (hr : R x z) : f x ≠ f z := by
      have hne : z ≠ x := by rintro rfl; exact hx hz
      simp only [f, if_pos rfl, if_neg hne]
      intro he
      apply hj
      rw [he]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz, hr⟩)
    refine ⟨f, ?_⟩
    intro u hu v hv hne hr
    by_cases he : u = x
    · subst u
      exact diff v ((Finset.mem_insert.mp hv).resolve_left hne.symm) hr
    · have hu' := (Finset.mem_insert.mp hu).resolve_left he
      by_cases hev : v = x
      · subst v
        exact (diff u hu' (sym u x hr)).symm
      · simpa only [f, if_neg he, if_neg hev] using
          hc u hu' v ((Finset.mem_insert.mp hv).resolve_left hev) hne hr

private theorem menuCones {X : Type*} [PseudoMetricSpace X] (T : Finset X) (q : X → ℝ) :
    ∃ g : X → ℝ, (∀ x y, g x ≤ g y + dist x y) ∧
      (∀ a ∈ T, ∀ x, q a - dist x a ≤ g x) ∧
      ∀ x, (∀ a ∈ T, q a ≤ dist x a) → g x ≤ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | insert a T ha ih =>
    obtain ⟨g, hg, hd, hz⟩ := ih
    refine ⟨fun x => max (q a - dist x a) (g x), ?_, ?_, ?_⟩
    · intro x y
      apply max_le
      · have ht := dist_triangle y x a
        rw [dist_comm y x] at ht
        linarith [le_max_left (q a - dist y a) (g y)]
      · linarith [hg x y, le_max_right (q a - dist y a) (g y)]
    · intro t ht x
      rcases Finset.mem_insert.mp ht with he | ht
      · rw [he]
        exact le_max_left ..
      · exact (hd t ht x).trans (le_max_right ..)
    · intro x H
      exact max_le (sub_nonpos.mpr (H a (Finset.mem_insert_self ..)))
        (hz x (fun t ht => H t (Finset.mem_insert_of_mem ht)))

private theorem menuRelativeChart {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) (L : ℝ) (hL : 0 ≤ L) (n : ℕ)
    (hn : 144*(2*L+8) < (2 : ℝ)^n) (r : S → ℝ)
    (slow : ∀ x y, r x - r y ≤ dist x y / 16) :
    ∃ f : Fin (b^n+1) → S → ℝ, (∀ j x y, |f j x - f j y| ≤ dist x y) ∧
      ∀ x y, 0 < r x → 8*r x ≤ dist x y → dist x y ≤ L*r x →
        r x ≤ 2*r y → r y ≤ 2*r x → ∃ j, r x ≤ |f j x - f j y| := by
  classical
  let T := (Finset.univ : Finset S).filter (fun x => 0 < r x)
  obtain ⟨A, hA, sep, cov⟩ := menuNet T r
  have pos (a : S) (ha : a ∈ A) : 0 < r a := (Finset.mem_filter.mp (hA ha)).2
  let R (a t : S) := r a ≤ 8*r t ∧ r t ≤ 8*r a ∧
    dist a t ≤ (2*L+8)*(r a+r t)
  have sym (a t : S) (h : R a t) : R t a := by
    exact ⟨h.2.1, h.1, by simpa only [dist_comm t a, add_comm (r t) (r a)] using h.2.2⟩
  have deg (a : S) (ha : a ∈ A) (B : Finset S) (sub : B ⊆ A)
      (near : ∀ t ∈ B, R a t) : B.card ≤ b^n := by
    have ha0 := pos a ha
    apply prism_pack_labels hb (fun t : S => t) (r a / 16) (by positivity) n a B
    · intro t ht
      obtain ⟨_, hu, hd⟩ := near t ht
      rw [dist_comm a t] at hd
      calc
        dist t a ≤ (2*L+8)*(r a+r t) := hd
        _ ≤ (2*L+8)*(9*r a) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ < (2:ℝ)^n*(r a/16) := by nlinarith only [mul_lt_mul_of_pos_right hn ha0]
    · intro t ht u hu hne
      apply le_trans _ (sep t (sub ht) u (sub hu) hne)
      exact le_min (by linarith [(near t ht).1]) (by linarith [(near u hu).1])
  obtain ⟨col, proper⟩ := menuColor R sym (b^n) A deg
  let B (j : Fin (b^n+1)) := A.filter (fun a => col a = j)
  choose f hf dom vanish using fun j => menuCones (B j) (fun a => 4*r a)
  have close (x a : S) (h : dist x a ≤ 4*r a) :
      3*r a/4 ≤ r x ∧ r x ≤ 5*r a/4 := by
    have rev := slow a x
    rw [dist_comm a x] at rev
    constructor <;> linarith [slow x a]
  refine ⟨f, ?_, ?_⟩
  · intro j x y
    have rev := hf j y x
    rw [dist_comm y x] at rev
    exact abs_le.mpr ⟨by linarith, by linarith [hf j x y]⟩
  · intro x y hx low high xy yx
    have ex : ∃ a ∈ A, dist x a ≤ r a := by
      rcases cov x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) with ha | ⟨a, ha, h⟩
      · exact ⟨x, ha, by simpa using hx.le⟩
      · exact ⟨a, ha, h.le.trans (min_le_right ..)⟩
    obtain ⟨a, ha, hxa⟩ := ex
    have ha0 := pos a ha
    obtain ⟨ax, xa⟩ := close x a (by linarith)
    have gx := dom (col a) a (Finset.mem_filter.mpr ⟨ha, rfl⟩) x
    have gy : f (col a) y ≤ 0 := by
      apply vanish
      intro t ht
      obtain ⟨htA, he⟩ := Finset.mem_filter.mp ht
      by_contra! H
      obtain ⟨ty, yt⟩ := close y t H.le
      have ht0 := pos t htA
      have hne : a ≠ t := by
        intro eq
        subst t
        have htri := dist_triangle x a y
        rw [dist_comm a y] at htri
        linarith
      apply proper a ha t htA hne _ he.symm
      refine ⟨by linarith, by linarith, ?_⟩
      have d1 := dist_triangle a x t
      have d2 := dist_triangle x y t
      rw [dist_comm a x] at d1
      have mult := mul_le_mul_of_nonneg_left (show r x ≤ 2*r a by linarith) hL
      nlinarith only [d1, d2, hxa, high, H, mult, ha0, ht0, mul_nonneg hL ht0.le]
    refine ⟨col a, ?_⟩
    linarith [le_abs_self (f (col a) x - f (col a) y)]

/-- The gap witnessing a distance may use different menu entries at its two
endpoints. Doubling converts these pairwise witnesses into ordinary coordinates. -/
theorem doubling_pairwise_menu_chart {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) {J : Type*} (u : J → S → ℝ)
    (ulip : ∀ j x y, |u j x - u j y| ≤ dist x y)
    (C : ℝ) (hC : 1 ≤ C)
    (witness : ∀ x y : S, ∃ a b' : J,
      |u a x - u b' y| ≤ dist x y ∧ dist x y ≤ C * |u a x - u b' y|)
    (n : ℕ) (hn : 144*(2*(64*C)+8) < (2 : ℝ)^n) :
    ∃ F : J ⊕ ((J × J) × Fin (b^n+1)) → S → ℝ,
      (∀ j x y, |F j x - F j y| ≤ dist x y) ∧
      ∀ x y, ∃ j, dist x y ≤ (64*C)*|F j x - F j y| := by
  classical
  have hC0 : 0 ≤ C := by linarith only [hC]
  have lift64 {t v : ℝ} (h : t ≤ 64*v) : C*t ≤ (64*C)*v := calc
    C*t ≤ C*(64*v) := mul_le_mul_of_nonneg_left h hC0
    _ = (64*C)*v := by ring
  let r (j : J × J) (x : S) := |u j.1 x - u j.2 x| / 32
  have slow (j : J × J) (x y : S) : r j x - r j y ≤ dist x y / 16 := by
    obtain ⟨a, b'⟩ := abs_le.mp (ulip j.1 x y)
    obtain ⟨c, d⟩ := abs_le.mp (ulip j.2 x y)
    have H : |u j.1 x - u j.2 x| ≤ |u j.1 y - u j.2 y| + 2 * dist x y := by
      apply abs_le.mpr
      exact ⟨by linarith [neg_abs_le (u j.1 y - u j.2 y)],
        by linarith [le_abs_self (u j.1 y - u j.2 y)]⟩
    dsimp [r]
    linarith only [H]
  choose f hf cover using fun j : J × J =>
    menuRelativeChart hb (64*C) (by linarith) n hn (r j) (slow j)
  let F : J ⊕ ((J × J) × Fin (b^n+1)) → S → ℝ :=
    Sum.elim u (fun z => f z.1 z.2)
  refine ⟨F, ?_, ?_⟩
  · intro j x y
    cases j with
    | inl a => exact ulip a x y
    | inr z => exact hf z.1 z.2 x y
  · intro x y
    obtain ⟨a, b', hab, hdist⟩ := witness x y
    let t := |u a x - u b' y|
    have ht : t ≤ dist x y := hab
    have hd : dist x y ≤ C*t := hdist
    suffices H : ∃ j, t ≤ 64*|F j x - F j y| by
      obtain ⟨j, hj⟩ := H
      exact ⟨j, hd.trans (lift64 hj)⟩
    by_cases A : t/4 ≤ |u a x - u a y|
    · refine ⟨Sum.inl a, ?_⟩
      change t ≤ 64*|u a x - u a y|
      linarith only [A, abs_nonneg (u a x - u a y)]
    by_cases B : t/4 ≤ |u b' x - u b' y|
    · refine ⟨Sum.inl b', ?_⟩
      change t ≤ 64*|u b' x - u b' y|
      linarith only [B, abs_nonneg (u b' x - u b' y)]
    have tri (v w z : ℝ) : |v-z| ≤ |v-w| + |w-z| := by
      simpa only [Real.dist_eq] using dist_triangle v w z
    have bounds (v e : ℝ) (he : ¬ t/4 ≤ e) (lo : t ≤ v+e) (up : v ≤ t+e) :
        3*t/128 ≤ v/32 ∧ v/32 ≤ 5*t/128 := by
      constructor <;> linarith only [lt_of_not_ge he, lo, up]
    have bx : 3*t/128 ≤ r (a,b') x ∧ r (a,b') x ≤ 5*t/128 := by
      apply bounds (|u a x - u b' x|) (|u b' x - u b' y|) B
      · exact tri (u a x) (u b' x) (u b' y)
      · simpa only [t, abs_sub_comm (u b' y) (u b' x)] using
          tri (u a x) (u b' y) (u b' x)
    have by' : 3*t/128 ≤ r (a,b') y ∧ r (a,b') y ≤ 5*t/128 := by
      apply bounds (|u a y - u b' y|) (|u a x - u a y|) A
      · change |u a x - u b' y| ≤ |u a y - u b' y| + |u a x - u a y|
        linarith only [tri (u a x) (u a y) (u b' y)]
      · change |u a y - u b' y| ≤ |u a x - u b' y| + |u a x - u a y|
        have rev := tri (u a y) (u a x) (u b' y)
        rw [abs_sub_comm (u a y) (u a x)] at rev
        linarith only [rev]
    have htp : 0 < t := by linarith only [lt_of_not_ge A, abs_nonneg (u a x - u a y)]
    have hrx : 0 < r (a,b') x := by linarith only [bx.1, htp]
    have h8 : 8*r (a,b') x ≤ dist x y := by linarith only [bx.2, ht, htp]
    have h64 : t ≤ 64*r (a,b') x := by linarith only [bx.1, htp]
    have hxy : r (a,b') x ≤ 2*r (a,b') y := by linarith only [bx.2, by'.1, htp]
    have hyx : r (a,b') y ≤ 2*r (a,b') x := by linarith only [by'.2, bx.1, htp]
    obtain ⟨j, hj⟩ := cover (a,b') x y hrx h8 (hd.trans (lift64 h64)) hxy hyx
    refine ⟨Sum.inr ((a,b'),j), ?_⟩
    change t ≤ 64*|f (a,b') j x - f (a,b') j y|
    linarith only [h64, hj]

theorem doubling_lipschitz_menu_chart {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) {I J : Type*} (p : I → S → ℝ) (u : J → S → ℝ)
    (plip : ∀ i x y, |p i x - p i y| ≤ dist x y)
    (ulip : ∀ j x y, |u j x - u j y| ≤ dist x y)
    (menu : ∀ i x, ∃ j, u j x = p i x) (C : ℝ) (hC : 1 ≤ C)
    (detect : ∀ x y, ∃ i, dist x y ≤ C*|p i x - p i y|)
    (n : ℕ) (hn : 144*(2*(64*C)+8) < (2 : ℝ)^n) :
    ∃ F : J ⊕ ((J × J) × Fin (b^n+1)) → S → ℝ,
      (∀ j x y, |F j x - F j y| ≤ dist x y) ∧
      ∀ x y, ∃ j, dist x y ≤ (64*C)*|F j x - F j y| := by
  refine doubling_pairwise_menu_chart hb u ulip C hC ?_ n hn
  intro x y
  obtain ⟨i, hi⟩ := detect x y
  obtain ⟨a, ha⟩ := menu i x
  obtain ⟨b', hb'⟩ := menu i y
  refine ⟨a, b', ?_⟩
  rw [ha, hb']
  exact ⟨plip i x y, hi⟩
```
