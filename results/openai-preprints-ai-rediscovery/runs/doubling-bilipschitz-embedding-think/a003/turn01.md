```lean
set_option maxHeartbeats 1500000 in
theorem gapped_coordinate_spectra_chart
    {X I J : Type*} {k : ℕ}
    (p : I → X → ℝ) (axis : J → I) (L U : J → ℝ)
    (bands : Fin k → List J)
    (hpos : ∀ j, 0 < L j) (hlen : ∀ j, L j ≤ U j)
    (hlow : ∀ j x y, |p (axis j) x - p (axis j) y| < L j →
      |p (axis j) x - p (axis j) y| ≤ L j / 8)
    (hhigh : ∀ j x y, |p (axis j) x - p (axis j) y| ≤ 2 * U j →
      |p (axis j) x - p (axis j) y| ≤ U j)
    (hcolors : ∀ c, (bands c).Pairwise (fun j t => 16 * U t ≤ L j))
    (hcover : ∀ i x y, 0 < |p i x - p i y| →
      ∃ c : Fin k, ∃ j ∈ bands c, axis j = i ∧
        L j ≤ |p i x - p i y| ∧ |p i x - p i y| ≤ U j) :
    ∃ f : X → Fin k → ℝ,
      (∀ x y (R : ℝ), 0 ≤ R → (∀ i, |p i x - p i y| ≤ R) →
        ∀ c, |f x c - f y c| ≤ 4 * R) ∧
      ∀ x y i, 0 < |p i x - p i y| →
        (∀ a, |p a x - p a y| ≤ |p i x - p i y|) →
        ∃ c, |p i x - p i y| / 2 ≤ |f x c - f y c| := by
  classical
  -- A gap above r makes the closed r-balls equivalence classes.
  have snap (v : X → ℝ) (r : ℝ) (hr : 0 ≤ r)
      (gap : ∀ x y, |v x - v y| ≤ 2 * r → |v x - v y| ≤ r) :
      ∃ w : X → ℝ, (∀ x, |v x - w x| ≤ r) ∧
        ∀ x y, |v x - v y| ≤ r → w x = w y := by
    have tr (a b c : X) (hab : |v a - v b| ≤ r) (hbc : |v b - v c| ≤ r) :
        |v a - v c| ≤ r := by
      apply gap
      have ht := dist_triangle (v a) (v b) (v c)
      simp only [Real.dist_eq] at ht
      linarith
    let B (x : X) : Set X := {y | |v x - v y| ≤ r}
    have ne (x : X) : (B x).Nonempty := ⟨x, by simpa [B] using hr⟩
    let A (x : X) : {s : Set X // s.Nonempty} := ⟨B x, ne x⟩
    let pick (s : {s : Set X // s.Nonempty}) : ℝ := v (Classical.choose s.property)
    refine ⟨fun x => pick (A x), fun x => ?_, ?_⟩
    · exact Classical.choose_spec (ne x)
    · intro x y hxy
      apply congrArg pick
      apply Subtype.ext
      change B x = B y
      apply Set.ext
      intro z
      have hyx : |v y - v x| ≤ r := by rwa [abs_sub_comm (v y) (v x)]
      exact ⟨fun hz => tr y x z hyx hz, fun hz => tr x y z hxy hz⟩

  -- Subtract coarse representatives from fine ones. This retains the
  -- signed displacement in the band, vanishes below it, and is bounded above it.
  have coeff (j : J) : ∃ g : X → ℝ,
      (∀ x y, |p (axis j) x - p (axis j) y| < L j → g x = g y) ∧
      (∀ x y, |g x - g y| ≤ 3 * U j) ∧
      ∀ x y, |p (axis j) x - p (axis j) y| ≤ U j →
        |(g x - g y) - (p (axis j) x - p (axis j) y)| ≤ L j / 4 := by
    obtain ⟨lo, elo, clo⟩ := snap (p (axis j)) (L j / 8)
      (by linarith only [hpos j])
      (fun x y h => hlow j x y (by linarith only [h, hpos j]))
    obtain ⟨hi, ehi, chi⟩ := snap (p (axis j)) (U j)
      ((hpos j).le.trans (hlen j)) (hhigh j)
    refine ⟨fun x => lo x - hi x, ?_, ?_, ?_⟩
    · intro x y h
      change lo x - hi x = lo y - hi y
      rw [clo x y (hlow j x y h), chi x y (h.le.trans (hlen j))]
    · intro x y
      obtain ⟨a, b⟩ := abs_le.mp (elo x)
      obtain ⟨c, d⟩ := abs_le.mp (elo y)
      obtain ⟨e, f⟩ := abs_le.mp (ehi x)
      obtain ⟨s, t⟩ := abs_le.mp (ehi y)
      apply abs_le.mpr
      constructor <;> linarith only [a, b, c, d, e, f, s, t, hlen j, hpos j]
    · intro x y h
      change |((lo x - hi x) - (lo y - hi y)) -
        (p (axis j) x - p (axis j) y)| ≤ L j / 4
      rw [chi x y h]
      obtain ⟨a, b⟩ := abs_le.mp (elo x)
      obtain ⟨c, d⟩ := abs_le.mp (elo y)
      exact abs_le.mpr ⟨by linarith only [a, d], by linarith only [b, c]⟩
  choose g quiet amp err using coeff
  let V (l : List J) (x : X) : ℝ := (l.map (fun j => g j x)).sum
  have splitV (j : J) (l : List J) (x y : X) :
      V (j :: l) x - V (j :: l) y = (g j x - g j y) + (V l x - V l y) := by
    simp only [V, List.map_cons, List.sum_cons]
    ring
  have mass (x y : X) (l : List J) : ∀ M : ℝ, 0 ≤ M →
      l.Pairwise (fun j t => 16 * U t ≤ L j) → (∀ j ∈ l, U j ≤ M) →
      |V l x - V l y| ≤ 4 * M := by
    induction l with
    | nil =>
      intro M hM _ _
      simpa [V] using (show (0 : ℝ) ≤ 4 * M by linarith)
    | cons j l ih =>
      intro M hM hp hb
      obtain ⟨sep, hp'⟩ := List.pairwise_cons.mp hp
      have ht := ih (L j / 16) (by linarith only [hpos j]) hp'
        (fun a ha => by linarith only [sep a ha])
      rw [splitV]
      exact (abs_add_le _ _).trans (by
        linarith only [amp j x y, ht, hlen j, hb j (by simp), hM])
  have upper (x y : X) (R : ℝ) (hr : 0 ≤ R)
      (hb : ∀ i, |p i x - p i y| ≤ R) (l : List J) :
      l.Pairwise (fun j t => 16 * U t ≤ L j) → |V l x - V l y| ≤ 4 * R := by
    induction l with
    | nil =>
      intro _
      simpa [V] using (show (0 : ℝ) ≤ 4 * R by linarith)
    | cons j l ih =>
      intro hp
      obtain ⟨sep, hp'⟩ := List.pairwise_cons.mp hp
      by_cases h : R < L j
      · rw [splitV, quiet j x y ((hb _).trans_lt h), sub_self, zero_add]
        exact ih hp'
      · have hL : L j ≤ R := le_of_not_gt h
        have ht := mass x y l (L j / 16) (by linarith only [hpos j]) hp'
          (fun a ha => by linarith only [sep a ha])
        have hg : |g j x - g j y| ≤ 3 * R := by
          by_cases hd : |p (axis j) x - p (axis j) y| ≤ U j
          · obtain ⟨a, b⟩ := abs_le.mp (err j x y hd)
            obtain ⟨c, d⟩ := abs_le.mp (hb (axis j))
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · linarith only [lt_of_not_ge hd, hb (axis j), amp j x y]
        rw [splitV]
        exact (abs_add_le _ _).trans (by linarith only [hg, ht, hL, hr])
  have detect (x y : X) (R : ℝ) (hr : 0 < R)
      (hb : ∀ i, |p i x - p i y| ≤ R) (j : J)
      (he : |p (axis j) x - p (axis j) y| = R)
      (hl : L j ≤ R) (hu : R ≤ U j) (l : List J) :
      l.Pairwise (fun a t => 16 * U t ≤ L a) → j ∈ l →
        R / 2 ≤ |V l x - V l y| := by
    induction l with
    | nil => simp
    | cons t l ih =>
      intro hp hm
      obtain ⟨sep, hp'⟩ := List.pairwise_cons.mp hp
      rcases List.mem_cons.mp hm with eq | hm'
      · subst t
        obtain ⟨el, eu⟩ := abs_le.mp (err j x y (he.trans_le hu))
        obtain ⟨tl, tu⟩ := abs_le.mp (mass x y l (L j / 16)
          (by linarith only [hpos j]) hp' (fun a ha => by linarith only [sep a ha]))
        rw [splitV]
        by_cases s : 0 ≤ p (axis j) x - p (axis j) y
        · rw [abs_of_nonneg s] at he
          linarith only [he, el, tl, hl,
            le_abs_self ((g j x - g j y) + (V l x - V l y))]
        · rw [abs_of_neg (lt_of_not_ge s)] at he
          linarith only [he, eu, tu, hl,
            neg_abs_le ((g j x - g j y) + (V l x - V l y))]
      · have hq := quiet t x y ((hb _).trans_lt
          (show R < L t by linarith only [hr, hu, sep j hm']))
        rw [splitV, hq, sub_self, zero_add]
        exact ih hp' hm'
  refine ⟨fun x c => V (bands c) x,
    fun x y R hr hb c => upper x y R hr hb _ (hcolors c), ?_⟩
  intro x y i hi hb
  obtain ⟨c, j, hj, ha, hl, hu⟩ := hcover i x y hi
  exact ⟨c, detect x y _ hi hb j (by rw [ha]) hl hu _ (hcolors c) hj⟩
```
