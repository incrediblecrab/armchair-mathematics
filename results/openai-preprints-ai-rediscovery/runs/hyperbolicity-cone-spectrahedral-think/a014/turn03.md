```lean
theorem marked_root_selector_of_pencil {n : Type*} [Fintype n]
    (H A E : Matrix n n ℝ) (hH : H.IsSymm)
    (hA : A.PosSemidef) (hE : E.PosSemidef) (hnA : A ≠ 0)
    (K : ℝ≥0) (hdom : ((K : ℝ) • E - A).PosSemidef)
    (hbase : ∃ T : ℝ, (H + T • E).PosSemidef)
    (f a : ℝ → ℝ) (hf : Continuous f) (ha : Continuous a)
    (hsection : ∀ s t : ℝ, (H + s • A + t • E).PosSemidef ↔
      t ∈ upperBounds {r : ℝ | f r + s * a r = 0}) :
    ∃ u : ℝ → ℝ, LipschitzWith K u ∧ Antitone u ∧
      (∀ b : ℝ, ∃ s, b < u s) ∧
      (∀ s : ℝ, IsGreatest {r : ℝ | f r + s * a r = 0} (u s)) ∧
      (∀ s t : ℝ, u s ≤ t ↔ (H + s • A + t • E).PosSemidef) := by
  classical
  let S (s : ℝ) : Set ℝ := {r | f r + s * a r = 0}
  have qtest (s t : ℝ) : (H + s • A + t • E).PosSemidef ↔
      ∀ v, 0 ≤ glueQ H v + s * glueQ A v + t * glueQ E v := by
    constructor
    · intro h v
      simpa only [← glueQ_eq, glueQ_add, glueQ_smul] using h.dotProduct_mulVec_nonneg v
    · intro h
      have hs : (H + s • A).IsSymm := by
        change (H + s • A).transpose = H + s • A
        apply Matrix.ext
        intro i j
        have h₁ := congrFun (congrFun hH i) j
        have h₂ := congrFun (congrFun hA.isHermitian i) j
        change H j i = H i j at h₁
        change A j i = A i j at h₂
        change H j i + s * A j i = H i j + s * A i j
        rw [h₁, h₂]
      exact glue_shift_psd hs hE t (fun v => by simpa only [glueQ_add, glueQ_smul] using h v)
  have bounds (s t : ℝ) : t ∈ upperBounds (S s) ↔
      ∀ v, 0 ≤ glueQ H v + s * glueQ A v + t * glueQ E v :=
    (hsection s t).symm.trans (qtest s t)
  have qA (v : n → ℝ) : 0 ≤ glueQ A v := glueQ_eq A v ▸ hA.dotProduct_mulVec_nonneg v
  have qdom (v : n → ℝ) : glueQ A v ≤ (K : ℝ) * glueQ E v := by
    have hd : ((K : ℝ) • E + (-1 : ℝ) • A).PosSemidef := by
      simpa [sub_eq_add_neg] using hdom
    have h := hd.dotProduct_mulVec_nonneg v
    simp only [← glueQ_eq, glueQ_add, glueQ_smul] at h
    linarith
  have up (x y t : ℝ) (hxy : x ≤ y) (ht : t ∈ upperBounds (S x)) :
      t ∈ upperBounds (S y) := by
    apply (bounds y t).2
    intro w
    nlinarith only [(bounds x t).1 ht w, mul_nonneg (sub_nonneg.mpr hxy) (qA w)]
  have down (x y t : ℝ) (hxy : x ≤ y) (ht : t ∈ upperBounds (S y)) :
      t + (K : ℝ) * (y - x) ∈ upperBounds (S x) := by
    apply (bounds x _).2
    intro w
    nlinarith only [(bounds y t).1 ht w,
      mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (qdom w))]
  obtain ⟨T, hT⟩ := hbase
  have hT' : T ∈ upperBounds (S 0) := (hsection 0 T).1 (by simpa using hT)
  have bounded (s : ℝ) : BddAbove (S s) := by
    rcases le_total 0 s with h | h
    · exact ⟨T, up 0 s T h hT'⟩
    · exact ⟨_, down s 0 T h hT'⟩
  obtain ⟨w, hw⟩ := glueQ_exists_pos hA hnA
  have hwE : 0 < glueQ E w := by
    by_contra! h
    exact (hw.trans_le (qdom w)).not_ge (mul_nonpos_of_nonneg_of_nonpos K.property h)
  have nonemptyS (s : ℝ) : (S s).Nonempty := by
    by_contra hn
    let t := -(glueQ H w + s * glueQ A w + 1) / glueQ E w
    have ht : t ∈ upperBounds (S s) := fun _ hr => False.elim (hn ⟨_, hr⟩)
    have h := (bounds s t).1 ht w
    have he : t * glueQ E w = -(glueQ H w + s * glueQ A w + 1) :=
      div_mul_cancel₀ _ hwE.ne'
    linarith only [he, h]
  let u (s : ℝ) := sSup (S s)
  have greatest (s : ℝ) : IsGreatest (S s) (u s) := by
    have hc : IsClosed (S s) :=
      isClosed_eq (hf.add (continuous_const.mul ha)) continuous_const
    refine ⟨?_, fun _ hr => le_csSup (bounded s) hr⟩
    change sSup (S s) ∈ S s
    first
    | exact hc.csSup_mem (nonemptyS s) (bounded s)
    | exact hc.csSup_mem (bounded s) (nonemptyS s)
  have mono : Antitone u := by
    intro x y hxy
    exact (up x y (u x) hxy (greatest x).2) (greatest y).1
  have back {x y : ℝ} (hxy : x ≤ y) : u x ≤ u y + (K : ℝ) * (y - x) :=
    (down x y (u y) hxy (greatest y).2) (greatest x).1
  have lip : LipschitzWith K u := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (mono h)), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [back h]
    · rw [abs_of_nonpos (sub_nonpos.mpr (mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [back h]
  have sectionU (s t : ℝ) : u s ≤ t ↔ (H + s • A + t • E).PosSemidef := by
    rw [hsection]
    exact ⟨fun h _ hr => ((greatest s).2 hr).trans h, fun h => h (greatest s).1⟩
  refine ⟨u, lip, mono, ?_, greatest, sectionU⟩
  intro b
  let s := -(glueQ H w + b * glueQ E w + 1) / glueQ A w
  refine ⟨s, lt_of_not_ge ?_⟩
  intro h
  have hp := (qtest s b).1 ((sectionU s b).1 h) w
  have he : s * glueQ A w = -(glueQ H w + b * glueQ E w + 1) :=
    div_mul_cancel₀ _ hw.ne'
  linarith only [he, hp]
```
