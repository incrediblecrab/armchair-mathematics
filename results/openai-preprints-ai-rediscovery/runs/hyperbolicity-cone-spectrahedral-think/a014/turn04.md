```lean
theorem marked_closed_selector_of_pencil {n : Type*} [Fintype n]
    (H A E : Matrix n n ℝ) (hH : H.IsSymm)
    (hA : A.PosSemidef) (hE : E.PosSemidef) (hnA : A ≠ 0)
    (K : NNReal) (hdom : ((K : ℝ) • E - A).PosSemidef)
    (hbase : ∃ T : ℝ, (H + T • E).PosSemidef)
    (S : ℝ → Set ℝ) (hclosed : ∀ s, IsClosed (S s))
    (hsection : ∀ s t : ℝ, (H + s • A + t • E).PosSemidef ↔
      t ∈ upperBounds (S s)) :
    ∃ u : ℝ → ℝ, LipschitzWith K u ∧ Antitone u ∧
      (∀ b : ℝ, ∃ s, b < u s) ∧ (∀ s, IsGreatest (S s) (u s)) ∧
      (∀ s t : ℝ, u s ≤ t ↔ (H + s • A + t • E).PosSemidef) := by
  classical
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
    refine ⟨?_, fun _ hr => le_csSup (bounded s) hr⟩
    change sSup (S s) ∈ S s
    first
    | exact (hclosed s).csSup_mem (nonemptyS s) (bounded s)
    | exact (hclosed s).csSup_mem (bounded s) (nonemptyS s)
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
    · rw [abs_of_nonneg (sub_nonneg.mpr (mono h)), abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      apply sub_le_iff_le_add.mpr
      simpa only [add_comm] using back h
    · rw [abs_of_nonpos (sub_nonpos.mpr (mono h)), abs_of_nonneg (sub_nonneg.mpr h), neg_sub]
      apply sub_le_iff_le_add.mpr
      simpa only [add_comm] using back h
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

theorem marked_root_selector_of_pencil {n : Type*} [Fintype n]
    (H A E : Matrix n n ℝ) (hH : H.IsSymm)
    (hA : A.PosSemidef) (hE : E.PosSemidef) (hnA : A ≠ 0)
    (K : NNReal) (hdom : ((K : ℝ) • E - A).PosSemidef)
    (hbase : ∃ T : ℝ, (H + T • E).PosSemidef)
    (f a : ℝ → ℝ) (hf : Continuous f) (ha : Continuous a)
    (hsection : ∀ s t : ℝ, (H + s • A + t • E).PosSemidef ↔
      t ∈ upperBounds {r : ℝ | f r + s * a r = 0}) :
    ∃ u : ℝ → ℝ, LipschitzWith K u ∧ Antitone u ∧
      (∀ b : ℝ, ∃ s, b < u s) ∧
      (∀ s : ℝ, IsGreatest {r : ℝ | f r + s * a r = 0} (u s)) ∧
      (∀ s t : ℝ, u s ≤ t ↔ (H + s • A + t • E).PosSemidef) := by
  exact marked_closed_selector_of_pencil H A E hH hA hE hnA K hdom hbase
    (fun s => {r : ℝ | f r + s * a r = 0})
    (fun _ => isClosed_eq (hf.add (continuous_const.mul ha)) continuous_const) hsection

def markedNegRootSet {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) : Set ℝ :=
  {r | Polynomial.aeval (-(r : ℂ)) (linePolynomial p e x) = 0}

theorem marked_aeval_line_translate {ι : Type} (p : MvPolynomial ι ℝ)
    (e x : ι → ℝ) (s : ℝ) (w : ℂ) :
    Polynomial.aeval w (linePolynomial p e (x + s • e)) =
      Polynomial.aeval (w - (s : ℂ)) (linePolynomial p e x) := by
  let L (y : ι → ℝ) : MvPolynomial ι ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (y i))
  change Polynomial.aeval w (L (x + s • e) p) =
    Polynomial.aeval (w - (s : ℂ)) (L x p)
  have hX (i : ι) : Polynomial.aeval w (L (x + s • e) (MvPolynomial.X i)) =
      Polynomial.aeval (w - (s : ℂ)) (L x (MvPolynomial.X i)) := by
    simp [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> push_cast <;> ring
  induction p using MvPolynomial.induction_on
  · simp [L]
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p i hp
    simp only [map_mul, hp, hX]

theorem marked_cone_shift_upper {ι : Type} {p : MvPolynomial ι ℝ} {e : ι → ℝ}
    (hp : IsHyperbolic p e) (x : ι → ℝ) (t : ℝ) :
    x + t • e ∈ hyperbolicityCone p e ↔ t ∈ upperBounds (markedNegRootSet p e x) := by
  constructor
  · intro hx r hr
    have hz : Polynomial.aeval ((t : ℂ) - (r : ℂ)) (linePolynomial p e (x + t • e)) = 0 := by
      rw [marked_aeval_line_translate,
        show (t : ℂ) - (r : ℂ) - (t : ℂ) = -(r : ℂ) by ring]
      exact hr
    simpa [Complex.sub_re, sub_nonneg] using (hx _ hz).2
  · intro hb w hw
    rw [marked_aeval_line_translate] at hw
    have hi : w.im = 0 := by simpa [Complex.sub_im] using hp.2.2 x _ hw
    refine ⟨hi, ?_⟩
    have he : -((t - w.re : ℝ) : ℂ) = w - (t : ℂ) := by
      apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, hi] <;> ring
    have hr : t - w.re ∈ markedNegRootSet p e x := by
      change Polynomial.aeval (-((t - w.re : ℝ) : ℂ)) (linePolynomial p e x) = 0
      rw [he]
      exact hw
    have hle : t - w.re ≤ t := hb hr
    linarith

theorem markedNegRootSet_finite {ι : Type} {p : MvPolynomial ι ℝ} {e : ι → ℝ}
    (hp : IsHyperbolic p e) (x : ι → ℝ) : (markedNegRootSet p e x).Finite := by
  classical
  let q : Polynomial ℂ := (linePolynomial p e x).map (algebraMap ℝ ℂ)
  have hev (w : ℂ) : q.eval w = Polynomial.aeval w (linePolynomial p e x) := by
    simp only [q, Polynomial.eval_map, Polynomial.aeval_def]
  have hq : q ≠ 0 := by
    intro hz
    have hI : Polynomial.aeval Complex.I (linePolynomial p e x) = 0 := by
      simp only [← hev, hz, Polynomial.eval_zero]
    have h := hp.2.2 x Complex.I hI
    norm_num at h
  let B : Finset ℝ := q.roots.toFinset.image (fun w : ℂ => -w.re)
  apply B.finite_toSet.subset
  intro r hr
  change r ∈ q.roots.toFinset.image (fun w : ℂ => -w.re)
  refine Finset.mem_image.mpr ⟨-(r : ℂ), ?_, by simp⟩
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hq).mpr
  change q.eval (-(r : ℂ)) = 0
  rw [hev]
  exact hr

/-- For an exact cone pencil and a feasible mark with nonzero pencil image, the
largest negated line root is attained, antitone, unbounded above, and Lipschitz
with a constant independent of the base point. No pencil normalization is needed. -/
theorem marked_branch_of_cone_pencil {ι n : Type} [Fintype n]
    {p : MvPolynomial ι ℝ} {e : ι → ℝ} (hp : IsHyperbolic p e)
    (L : (ι → ℝ) →ₗ[ℝ] Matrix n n ℝ) (hs : ∀ y, (L y).IsSymm)
    (hL : ∀ y, y ∈ hyperbolicityCone p e ↔ (L y).PosSemidef)
    (m : ι → ℝ) (hm : m ∈ hyperbolicityCone p e) (hn : L m ≠ 0) :
    ∃ K : NNReal, ∀ x : ι → ℝ, ∃ u : ℝ → ℝ, LipschitzWith K u ∧ Antitone u ∧
      (∀ b : ℝ, ∃ s, b < u s) ∧
      (∀ s : ℝ, IsGreatest (markedNegRootSet p e (x + s • m)) (u s)) ∧
      (∀ s t : ℝ, u s ≤ t ↔ (L x + s • L m + t • L e).PosSemidef) := by
  have sec (y : ι → ℝ) (t : ℝ) :
      (L y + t • L e).PosSemidef ↔ t ∈ upperBounds (markedNegRootSet p e y) := by
    simpa only [map_add, map_smul] using
      ((hL (y + t • e)).symm.trans (marked_cone_shift_upper hp y t))
  obtain ⟨T, hT⟩ := (markedNegRootSet_finite hp (-m)).bddAbove
  let K : NNReal := ⟨max 1 T, le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)⟩
  have hK : T ≤ (K : ℝ) := le_max_right _ _
  have hKpos : 0 < (K : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left 1 T)
  have hA := (hL m).1 hm
  have hdom : ((K : ℝ) • L e - L m).PosSemidef := by
    have h := (sec (-m) (K : ℝ)).2 (fun _ hr => (hT hr).trans hK)
    simpa only [map_neg, sub_eq_add_neg, add_comm] using h
  have hE : (L e).PosSemidef := by
    have hscaled : ((K : ℝ) • L e).PosSemidef := by
      simpa only [sub_add_cancel] using hdom.add hA
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · apply Matrix.ext
      intro i j
      change (L e) j i = (L e) i j
      exact congrFun (congrFun (hs e) i) j
    · intro v
      have hv := hscaled.dotProduct_mulVec_nonneg v
      rw [← glueQ_eq, glueQ_smul] at hv
      rw [← glueQ_eq]
      exact nonneg_of_mul_nonneg_right hv hKpos
  refine ⟨K, ?_⟩
  intro x
  obtain ⟨U, hU⟩ := (markedNegRootSet_finite hp x).bddAbove
  apply marked_closed_selector_of_pencil (L x) (L m) (L e) (hs x) hA hE hn K hdom
    ⟨U, (sec x U).2 hU⟩ (fun s => markedNegRootSet p e (x + s • m))
    (fun s => (markedNegRootSet_finite hp _).isClosed)
  intro s t
  simpa only [map_add, map_smul] using sec (x + s • m) t
```
