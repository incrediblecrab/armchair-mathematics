```lean
private theorem isolatedPatch_color {X : Type*} (V : Finset X)
    (R : X → X → Prop) (hR : ∀ x y, R x y → R y x) (m : ℕ)
    (hcount : ∀ x (W : Finset X), W ⊆ V → (∀ y ∈ W, R x y) → W.card ≤ m) :
    ∃ c : X → Fin (m + 1),
      ∀ x ∈ V, ∀ y ∈ V, x ≠ y → R x y → c x ≠ c y := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
  | insert a V ha ih =>
    obtain ⟨c, hc⟩ := ih (fun x W hW hr =>
      hcount x W (fun y hy => Finset.mem_insert_of_mem (hW hy)) hr)
    let W := V.filter (R a)
    have hw : W.card ≤ m := hcount a W
      (fun y hy => Finset.mem_insert_of_mem (Finset.mem_filter.mp hy).1)
      (fun y hy => (Finset.mem_filter.mp hy).2)
    have unused : ∃ t : Fin (m + 1), t ∉ W.image c := by
      by_contra! hall
      have hle := Finset.card_le_card
        (show (Finset.univ : Finset (Fin (m + 1))) ⊆ W.image c from fun t _ => hall t)
      have him : (W.image c).card ≤ W.card := Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨t, ht⟩ := unused
    have side (y : X) (hy : y ∈ V) (hr : R a y) : t ≠ c y := by
      intro he
      apply ht
      rw [he]
      exact Finset.mem_image_of_mem c (show y ∈ W from Finset.mem_filter.mpr ⟨hy, hr⟩)
    let lab (x : X) := if x = a then t else c x
    refine ⟨lab, ?_⟩
    intro x hx y hy hne hr
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x
      have hya : y ≠ a := Ne.symm hne
      have hyV := (Finset.mem_insert.mp hy).resolve_left hya
      simpa [lab, hya] using side y hyV hr
    · have hxa : x ≠ a := fun he => ha (he ▸ hx)
      rcases Finset.mem_insert.mp hy with hy | hy
      · subst y
        simpa [lab, hxa] using Ne.symm (side x hx (hR _ _ hr))
      · have hya : y ≠ a := fun he => ha (he ▸ hy)
        simpa [lab, hxa, hya] using hc x hx y hy hne hr

private theorem isolatedPatch_palette {S : Set RealL2} [Fintype S] {b h : ℕ}
    (hb : DoublingAtMost S b) (H K s : ℝ) (hs : 0 < s)
    (hpack : 2 * H + K < (2 : ℝ)^h / 2) :
    ∃ code : S → Option (Fin (b^h + 1)),
      (∀ x y : S, dist x y < s → code x = code y) ∧
      ∀ A : Set S, (∀ u ∈ A, ∀ v ∉ A, s ≤ dist u v) →
        (∀ u ∈ A, ∀ v ∈ A, dist u v ≤ H * s) →
        ∀ x ∈ A, ∀ y ∉ A, dist x y ≤ K * s →
          ∃ j, code x = some j ∧ code y ≠ some j := by
  classical
  let iso (A : Set S) := ∀ u ∈ A, ∀ v ∉ A, s ≤ dist u v
  let T (x : S) : Set (Set S) := {A | x ∈ A ∧ iso A}
  have near (x y : S) (hxy : dist x y < s) : T x = T y := by
    have incl (u v : S) (hd : dist u v < s) : T u ⊆ T v := by
      intro A hA
      change u ∈ A ∧ iso A at hA
      change v ∈ A ∧ iso A
      refine ⟨?_, hA.2⟩
      by_contra hv
      exact (not_le_of_gt hd) (hA.2 u hA.1 v hv)
    exact Set.Subset.antisymm (incl x y hxy) (incl y x (by rwa [dist_comm y x]))
  let tag (x : S) : Set.range T := ⟨T x, x, rfl⟩
  let rep (x : S) : S := (tag x).property.choose
  have hr (x : S) : T (rep x) = T x := (tag x).property.choose_spec
  have identifies {x y : S} (he : T x = T y) : rep x = rep y := by
    have ht : tag x = tag y := Subtype.ext he
    exact congrArg (fun z : Set.range T => z.property.choose) ht
  have tags {x y : S} (he : rep x = rep y) : T x = T y :=
    (hr x).symm.trans ((congrArg T he).trans (hr y))
  have transfer {x y : S} (he : T x = T y) {A : Set S}
      (hA : iso A) (hx : x ∈ A) : y ∈ A := by
    have hm : A ∈ T x := ⟨hx, hA⟩
    rw [he] at hm
    exact hm.1
  let small (p : S) := ∀ z : S, rep z = p → dist z p ≤ H * s
  let V := Finset.univ.filter (fun p : S => rep p = p ∧ small p)
  have memV {p : S} (hp : p ∈ V) : rep p = p ∧ small p :=
    (Finset.mem_filter.mp hp).2
  let R (p q : S) := dist p q ≤ (2 * H + K) * s
  have count (p : S) (W : Finset S) (hW : W ⊆ V) (hR : ∀ q ∈ W, R p q) :
      W.card ≤ b^h := by
    apply prism_pack_labels hb (fun z : S => z) (s / 2) (by linarith) h p W
    · intro q hq
      have hd : dist q p ≤ (2 * H + K) * s := by
        rw [dist_comm q p]
        exact hR q hq
      linarith only [hd, mul_lt_mul_of_pos_right hpack hs]
    · intro u hu v hv hne
      have hd : s ≤ dist u v := by
        by_contra! hlt
        exact hne ((memV (hW hu)).1.symm.trans
          ((identifies (near u v hlt)).trans (memV (hW hv)).1))
      linarith only [hd]
  obtain ⟨c, hc⟩ := isolatedPatch_color V R
    (fun p q hpq => by
      change dist q p ≤ (2 * H + K) * s
      rw [dist_comm q p]
      exact hpq) (b^h) count
  let code (x : S) : Option (Fin (b^h + 1)) :=
    if rep x ∈ V then some (c (rep x)) else none
  refine ⟨code, ?_, ?_⟩
  · intro x y hxy
    simp only [code, identifies (near x y hxy)]
  · intro A hA hdiam x hx y hy hxy
    have hpx : rep x ∈ A := transfer (hr x).symm hA hx
    have hVx : rep x ∈ V := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, identifies (hr x), ?_⟩
      intro z hz
      exact hdiam z (transfer (tags hz.symm) hA hx) (rep x) hpx
    refine ⟨c (rep x), by simp [code, hVx], ?_⟩
    by_cases hVy : rep y ∈ V
    · have hne : rep x ≠ rep y := fun he => hy (transfer (tags he) hA hx)
      have edge : R (rep x) (rep y) := by
        have h₁ := dist_triangle (rep x) x y
        have h₂ := dist_triangle (rep x) y (rep y)
        rw [dist_comm (rep x) x] at h₁
        change dist (rep x) (rep y) ≤ (2 * H + K) * s
        linarith only [h₁, h₂, (memV hVx).2 x rfl, (memV hVy).2 y rfl, hxy]
      simpa [code, hVy] using Ne.symm (hc (rep x) hVx (rep y) hVy hne edge)
    · simp [code, hVy]

private theorem isolatedPatch_sum (s : ℕ → ℝ) (hs : ∀ i, 0 < s i)
    (step : ∀ i, s (i+1) = 4 * s i) (u : ℕ → ℝ)
    (digit : ∀ i, u i ≠ 0 → |u i| = s i) (d : ℝ) (hd : 0 ≤ d)
    (active : ∀ i, u i ≠ 0 → s i ≤ d) (n : ℕ) :
    |∑ i ∈ Finset.range n, u i| ≤ s n / 3 ∧
    |∑ i ∈ Finset.range n, u i| ≤ (4/3 : ℝ) * d ∧
    ∀ i < n, u i ≠ 0 → 2 * s i / 3 ≤ |∑ j ∈ Finset.range n, u j| := by
  have mono : Monotone s := monotone_nat_of_le_succ fun i => by
    rw [step i]
    linarith only [hs i]
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
    exact ⟨by linarith only [hs 0], by linarith only [hd], by omega⟩
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    by_cases hz : u n = 0
    · simp only [hz, add_zero]
      refine ⟨?_, ih.2.1, ?_⟩
      · rw [step n]
        linarith only [ih.1, hs n]
      · intro i hi hn
        have hine : i ≠ n := by
          rintro rfl
          exact hn hz
        exact ih.2.2 i (by omega) hn
    · let p := ∑ i ∈ Finset.range n, u i
      have hp : |p| ≤ s n / 3 := ih.1
      have up := abs_add_le p (u n)
      have lo := abs_add_le (p + u n) (-p)
      rw [show p + u n + -p = u n by ring, abs_neg, digit n hz] at lo
      rw [digit n hz] at up
      refine ⟨?_, ?_, ?_⟩
      · change |p + u n| ≤ s (n+1) / 3
        rw [step n]
        linarith only [up, hp]
      · change |p + u n| ≤ (4/3 : ℝ) * d
        linarith only [up, hp, active n hz]
      · intro i hi _
        change 2 * s i / 3 ≤ |p + u n|
        have him := mono (show i ≤ n by omega)
        linarith only [lo, hp, him]

/-- One fixed family of 1-Lipschitz coordinates detects exits from *every* small
isolated patch at *every* listed scale. Neither the number of patches nor the
number of scales enters the coordinate count. No condition is imposed on the
size of the component containing the other endpoint. -/
theorem simultaneous_isolated_patch_detectors {S : Set RealL2} [Fintype S]
    {b h : ℕ} (hb : DoublingAtMost S b) (H K δ : ℝ) (hδ : 0 < δ)
    (hpack : 2 * H + K < (2 : ℝ)^h / 2) (N : ℕ) :
    ∃ f : Fin (b^h + 1) → S → ℝ,
      (∀ j x y, |f j x - f j y| ≤ dist x y) ∧
      ∀ i < N, ∀ A : Set S,
        (∀ u ∈ A, ∀ v ∉ A, (4 : ℝ)^i * δ ≤ dist u v) →
        (∀ u ∈ A, ∀ v ∈ A, dist u v ≤ H * ((4 : ℝ)^i * δ)) →
        ∀ x ∈ A, ∀ y ∉ A, dist x y ≤ K * ((4 : ℝ)^i * δ) →
          ∃ j, (4 : ℝ)^i * δ / 2 ≤ |f j x - f j y| := by
  classical
  let s (i : ℕ) : ℝ := 4^i * δ
  have hs (i : ℕ) : 0 < s i := by dsimp [s]; positivity
  have step (i : ℕ) : s (i+1) = 4 * s i := by
    simp only [s, pow_succ]
    ring
  choose C hC hpatch using fun i : ℕ => isolatedPatch_palette hb H K (s i) (hs i) hpack
  let g (i : ℕ) (j : Fin (b^h + 1)) (x : S) : ℝ :=
    if C i x = some j then s i else 0
  let F (j : Fin (b^h + 1)) (x : S) := ∑ i ∈ Finset.range N, g i j x
  have key (j : Fin (b^h + 1)) (x y : S) :
      |F j x - F j y| ≤ (4/3 : ℝ) * dist x y ∧
      ∀ i < N, g i j x ≠ g i j y → 2 * s i / 3 ≤ |F j x - F j y| := by
    let u (i : ℕ) := g i j x - g i j y
    have digit (i : ℕ) (hne : u i ≠ 0) : |u i| = s i := by
      by_cases hx : C i x = some j <;> by_cases hy : C i y = some j <;>
        simp [u, g, hx, hy, abs_of_pos (hs i)] at hne ⊢
    have active (i : ℕ) (hne : u i ≠ 0) : s i ≤ dist x y := by
      by_contra! hlt
      exact hne (by simp only [u, g, hC i x y hlt, sub_self])
    obtain ⟨_, U, L⟩ := isolatedPatch_sum s hs step u digit (dist x y) dist_nonneg active N
    have he : F j x - F j y = ∑ i ∈ Finset.range N, u i := by
      simp only [F, u, Finset.sum_sub_distrib]
    rw [he]
    exact ⟨U, fun i hi hn => L i hi (sub_ne_zero.mpr hn)⟩
  have scale (j : Fin (b^h + 1)) (x y : S) :
      |(3/4 : ℝ) * F j x - (3/4 : ℝ) * F j y| = (3/4 : ℝ) * |F j x - F j y| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3/4)]
  refine ⟨fun j x => (3/4 : ℝ) * F j x, ?_, ?_⟩
  · intro j x y
    rw [scale]
    linarith only [(key j x y).1]
  · intro i hi A hA hdiam x hx y hy hd
    obtain ⟨j, hxj, hyj⟩ := hpatch i A hA hdiam x hx y hy hd
    have hn : g i j x ≠ g i j y := by
      simpa [g, hxj, hyj] using (hs i).ne'
    refine ⟨j, ?_⟩
    rw [scale]
    change s i / 2 ≤ (3/4 : ℝ) * |F j x - F j y|
    linarith only [(key j x y).2 i hi hn]
```
