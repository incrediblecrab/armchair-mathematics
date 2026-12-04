```lean
theorem finite_fiber_lipschitz_menu {X : Type*} [PseudoMetricSpace X]
    (n : ℕ) (V : X → Finset ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hne : ∀ x, (V x).Nonempty)
    (hcard : ∀ x, (V x).card ≤ n + 1)
    (hmove : ∀ x y, ∀ t ∈ V x, ∃ s ∈ V y, |t - s| ≤ L * dist x y) :
    ∃ U : Finset (X → ℝ), U.card ≤ 2 ^ n ∧
      (∀ f ∈ U, ∀ x y, |f x - f y| ≤ (3 : ℝ)^n * L * dist x y) ∧
      ∀ x, ∀ t ∈ V x, ∃ f ∈ U, f x = t := by
  classical
  induction n generalizing V L with
  | zero =>
    choose f hf using hne
    have unique (x : X) (t : ℝ) (ht : t ∈ V x) : f x = t :=
      Finset.card_le_one.mp (hcard x) (f x) (hf x) t ht
    refine ⟨{f}, by simp, ?_, fun x t ht => ⟨f, by simp, unique x t ht⟩⟩
    intro g hg x y
    have heq : g = f := Finset.mem_singleton.mp hg
    rw [heq]
    obtain ⟨s, hs, h⟩ := hmove x y (f x) (hf x)
    rw [← unique y s hs] at h
    simpa using h
  | succ n ih =>
    let a (x : X) := (V x).min' (hne x)
    let b (x : X) := (V x).max' (hne x)
    have ha (x : X) : a x ∈ V x := Finset.min'_mem _ _
    have hb (x : X) : b x ∈ V x := Finset.max'_mem _ _
    have lo (x : X) (t : ℝ) (ht : t ∈ V x) : a x ≤ t := Finset.min'_le _ _ ht
    have hi (x : X) (t : ℝ) (ht : t ∈ V x) : t ≤ b x := Finset.le_max' _ _ ht
    let c (x : X) := (a x + b x) / 2
    have cSide (x y : X) : c x - c y ≤ L * dist x y := by
      obtain ⟨s, hs, h₁⟩ := hmove y x (a y) (ha y)
      obtain ⟨t, ht, h₂⟩ := hmove x y (b x) (hb x)
      rw [dist_comm y x] at h₁
      dsimp only [c]
      linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2, lo x s hs, hi y t ht]
    have cLip (x y : X) : |c x - c y| ≤ L * dist x y := by
      have h := cSide y x
      rw [dist_comm y x] at h
      exact abs_le.mpr ⟨by linarith only [h], cSide x y⟩

    -- Folding about the midrange identifies the extremes without labeling the fiber.
    let φ (x : X) (t : ℝ) := |t - c x|
    let W (x : X) := (V x).image (φ x)
    have whne (x : X) : (W x).Nonempty :=
      ⟨φ x (a x), Finset.mem_image.mpr ⟨a x, ha x, rfl⟩⟩
    have wcard (x : X) : (W x).card ≤ n + 1 := by
      by_cases h : a x = b x
      · have eqA (t : ℝ) (ht : t ∈ V x) : t = a x :=
          le_antisymm ((hi x t ht).trans_eq h.symm) (lo x t ht)
        have hone : (V x).card ≤ 1 := Finset.card_le_one.mpr
          (fun p hp q hq => (eqA p hp).trans (eqA q hq).symm)
        have himage : (W x).card ≤ (V x).card := Finset.card_image_le
        omega
      · have he : φ x (a x) = φ x (b x) := by
          have e : a x - c x = -(b x - c x) := by dsimp only [c]; ring
          dsimp only [φ]
          rw [e, abs_neg]
        have hsub : W x ⊆ ((V x).erase (b x)).image (φ x) := by
          intro u hu
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
          by_cases heq : t = b x
          · subst t
            exact Finset.mem_image.mpr ⟨a x, Finset.mem_erase.mpr ⟨h, ha x⟩, he⟩
          · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨heq, ht⟩, rfl⟩
        have hle : (W x).card ≤ ((V x).erase (b x)).card :=
          (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [Finset.card_erase_of_mem (hb x)] at hle
        have hc := hcard x
        omega
    have revtri (u v : ℝ) : abs (|u| - |v|) ≤ |u - v| := by
      have h₁ := abs_add_le (u - v) v
      have h₂ := abs_add_le (v - u) u
      rw [sub_add_cancel] at h₁
      rw [sub_add_cancel, abs_sub_comm v u] at h₂
      exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩
    have wmove (x y : X) (u : ℝ) (hu : u ∈ W x) :
        ∃ v ∈ W y, |u - v| ≤ (2 * L) * dist x y := by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨s, hs, hts⟩ := hmove x y t ht
      refine ⟨φ y s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
      calc
        |φ x t - φ y s| ≤ |(t - c x) - (s - c y)| := revtri (t - c x) (s - c y)
        _ = |(t - s) + -(c x - c y)| := by congr 1 <;> ring
        _ ≤ |t - s| + |-(c x - c y)| := abs_add_le _ _
        _ ≤ (2 * L) * dist x y := by
          rw [abs_neg]
          linarith only [hts, cLip x y]

    obtain ⟨U, hsize, hLip, hcover⟩ := ih W (2 * L) (by positivity) whne wcard wmove
    let plus (g : X → ℝ) (x : X) := c x + g x
    let minus (g : X → ℝ) (x : X) := c x - g x
    have powge (k : ℕ) : (1 : ℝ) ≤ 3^k := by
      induction k with
      | zero => norm_num
      | succ k hk => rw [pow_succ]; linarith only [hk]
    have budget (x y : X) :
        L * dist x y + (3 : ℝ)^n * (2 * L) * dist x y ≤
          (3 : ℝ)^(n + 1) * L * dist x y := by
      have h := mul_le_mul_of_nonneg_right (powge n)
        (mul_nonneg hL (dist_nonneg : 0 ≤ dist x y))
      rw [pow_succ]
      nlinarith only [h]
    refine ⟨U.image plus ∪ U.image minus, ?_, ?_, ?_⟩
    · calc
        _ ≤ (U.image plus).card + (U.image minus).card := Finset.card_union_le _ _
        _ ≤ U.card + U.card := add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 2^n + 2^n := add_le_add hsize hsize
        _ = 2^(n+1) := by rw [pow_succ]; omega
    · intro f hf x y
      rcases Finset.mem_union.mp hf with h | h
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h
        calc
          |plus g x - plus g y| = |(c x - c y) + (g x - g y)| := by
            dsimp only [plus]; congr 1 <;> ring
          _ ≤ |c x - c y| + |g x - g y| := abs_add_le _ _
          _ ≤ _ := (add_le_add (cLip x y) (hLip g hg x y)).trans (budget x y)
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h
        calc
          |minus g x - minus g y| = |(c x - c y) + -(g x - g y)| := by
            dsimp only [minus]; congr 1 <;> ring
          _ ≤ |c x - c y| + |-(g x - g y)| := abs_add_le _ _
          _ ≤ _ := by
            rw [abs_neg]
            exact (add_le_add (cLip x y) (hLip g hg x y)).trans (budget x y)
    · intro x t ht
      obtain ⟨g, hg, hval⟩ := hcover x (φ x t)
        (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
      change g x = |t - c x| at hval
      by_cases h : c x ≤ t
      · refine ⟨plus g, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩), ?_⟩
        change c x + g x = t
        rw [abs_of_nonneg (sub_nonneg.mpr h)] at hval
        linarith only [hval]
      · refine ⟨minus g, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩), ?_⟩
        change c x - g x = t
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at hval
        linarith only [hval]
```
