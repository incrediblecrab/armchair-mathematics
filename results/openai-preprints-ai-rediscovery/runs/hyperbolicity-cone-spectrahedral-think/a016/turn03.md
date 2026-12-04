```lean
open scoped Kronecker BigOperators

def mgPoint {ι : Type} (s : ℝ) (x : ι → ℝ) : Option ι → ℝ
  | none => s
  | some i => x i

noncomputable def mgPoly {ι : Type} (a b : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some b + MvPolynomial.X none * MvPolynomial.rename some a

noncomputable def mgSample {ι : Type} (e x : ι → ℝ) (T : ℝ) :
    MvPolynomial ι ℝ →+* ℝ :=
  MvPolynomial.eval (fun i => -T * e i - x i)

private theorem mgSample_spec {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (T : ℝ) :
    Polynomial.aeval ((-T : ℝ) : ℂ) (linePolynomial p e x) =
      (mgSample e x T p : ℂ) := by
  let F : MvPolynomial ι ℝ →+* ℂ :=
    (Polynomial.aeval ((-T : ℝ) : ℂ) : Polynomial ℝ →ₐ[ℝ] ℂ).toRingHom.comp
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)))
  let G := Complex.ofRealHom.comp (mgSample e x T)
  have he : F = G := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [F, G, mgSample]
    · intro i
      change Polynomial.aeval ((-T : ℝ) : ℂ) (linePolynomial (MvPolynomial.X i) e x) =
        ((MvPolynomial.eval (fun j => -T * e j - x j) (MvPolynomial.X i) : ℝ) : ℂ)
      rw [MvPolynomial.eval_X]
      simp [linePolynomial] <;> ring
  exact DFunLike.congr_fun he p

private theorem mgSample_poly {ι : Type} (a b : MvPolynomial ι ℝ)
    (r s : ℝ) (e x : ι → ℝ) (T : ℝ) :
    mgSample (mgPoint r e) (mgPoint s x) T (mgPoly a b) =
      mgSample e x T b + (-T * r - s) * mgSample e x T a := by
  have hr (q : MvPolynomial ι ℝ) :
      mgSample (mgPoint r e) (mgPoint s x) T (MvPolynomial.rename some q) =
        mgSample e x T q := by
    change MvPolynomial.eval₂ (RingHom.id ℝ) _ (MvPolynomial.rename some q) = _
    rw [MvPolynomial.eval₂_rename] <;> rfl
  have hX : mgSample (mgPoint r e) (mgPoint s x) T (MvPolynomial.X none) =
      -T * r - s := by
    change MvPolynomial.eval _ (MvPolynomial.X none) = _
    rw [MvPolynomial.eval_X]
    rfl
  simp only [mgPoly, map_add, map_mul, hr, hX]

def mgBranch {ι : Type} (p : MvPolynomial (Option ι) ℝ) (r : ℝ) (e x : ι → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Continuous f ∧ Antitone f ∧ (∀ t, ∃ s, t < f s) ∧
    ∀ s, mgSample (mgPoint r e) (mgPoint s x) (f s) p = 0 ∧
      ∀ t, mgSample (mgPoint r e) (mgPoint s x) t p = 0 → t ≤ f s

private theorem mg_max_cone {ι : Type} {p : MvPolynomial ι ℝ} {e x : ι → ℝ}
    (hp : IsHyperbolic p e) {T : ℝ} (hz : mgSample e x T p = 0)
    (hm : ∀ t, mgSample e x t p = 0 → t ≤ T) :
    x ∈ hyperbolicityCone p e ↔ T ≤ 0 := by
  constructor
  · intro hx
    have h : Polynomial.aeval ((-T : ℝ) : ℂ) (linePolynomial p e x) = 0 := by
      rw [mgSample_spec, hz, Complex.ofReal_zero]
    simpa using (hx _ h).2
  · intro hT t ht
    have hi := hp.2.2 x t ht
    let u := -t.re
    have he : ((-u : ℝ) : ℂ) = t := by
      apply Complex.ext <;> simp [u, hi]
    have h : (mgSample e x u p : ℂ) = 0 := by
      rw [← mgSample_spec, he]
      exact ht
    have hu : mgSample e x u p = 0 := by exact_mod_cast h
    have hh : -t.re ≤ 0 := (hm u hu).trans hT
    exact ⟨hi, by linarith⟩

private theorem mg_cross {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfa : Antitone f) (hga : Antitone g)
    (hfu : ∀ t, ∃ s, t < f s) (hgu : ∀ t, ∃ s, t < g s) (z : ℝ) :
    ∃ s, f s = g (z - s) := by
  obtain ⟨l, hl⟩ := hfu (g z)
  obtain ⟨k, hk⟩ := hgu (f 0)
  let a := min l 0
  let b := max (z-k) 0
  have ha : a ≤ 0 := min_le_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have ha' : g (z-a) ≤ f a :=
    (hga (show z ≤ z-a by linarith)).trans (hl.le.trans (hfa (min_le_left _ _)))
  have hb' : f b ≤ g (z-b) := by
    have hk' : z-k ≤ b := le_max_left _ _
    exact (hfa hb).trans (hk.le.trans (hga (by linarith)))
  let D := fun s => g (z-s) - f s
  have hc : Continuous D := (hg.comp (continuous_const.sub continuous_id)).sub hf
  have h0 : (0 : ℝ) ∈ Set.Icc (D a) (D b) := ⟨sub_nonpos.mpr ha', sub_nonneg.mpr hb'⟩
  obtain ⟨v, _, hv⟩ := intermediate_value_Icc (ha.trans hb) hc.continuousOn h0
  exact ⟨v, (sub_eq_zero.mp hv).symm⟩

private theorem mg_hit {f : ℝ → ℝ} (hf : Continuous f) (ha : Antitone f)
    (hu : ∀ t, ∃ s, t < f s) {s t : ℝ} (hst : f s < t) :
    ∃ v, f v = t := by
  obtain ⟨l, hl⟩ := hu t
  have hls : l ≤ s := le_of_not_gt fun h => (not_lt_of_ge (ha h.le)) (hst.trans hl)
  have h : -t ∈ Set.Icc (-f l) (-f s) := ⟨neg_le_neg hl.le, neg_le_neg hst.le⟩
  obtain ⟨v, _, hv⟩ := intermediate_value_Icc hls hf.neg.continuousOn h
  change -f v = -t at hv
  exact ⟨v, by linarith⟩

theorem mg_glue_cone_iff {ι : Type} (a b c d : MvPolynomial ι ℝ)
    (e x : ι → ℝ) (r₁ r₂ z : ℝ)
    (hp : IsHyperbolic (mgPoly a b) (mgPoint r₁ e))
    (hq : IsHyperbolic (mgPoly c d) (mgPoint r₂ e))
    (hh : IsHyperbolic (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e))
    (hpf : mgBranch (mgPoly a b) r₁ e x) (hqg : mgBranch (mgPoly c d) r₂ e x) :
    mgPoint z x ∈ hyperbolicityCone (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e) ↔
      ∃ s, mgPoint s x ∈ hyperbolicityCone (mgPoly a b) (mgPoint r₁ e) ∧
        mgPoint (z-s) x ∈ hyperbolicityCone (mgPoly c d) (mgPoint r₂ e) := by
  obtain ⟨f, hfc, hfa, hfu, hfm⟩ := hpf
  obtain ⟨g, hgc, hga, hgu, hgm⟩ := hqg
  obtain ⟨u, hu⟩ := mg_cross hfc hgc hfa hga hfu hgu z
  let A := fun t => mgSample e x t a
  let C := fun t => mgSample e x t c
  let B := fun t => mgSample e x t b + (-t*r₁)*A t
  let D := fun t => mgSample e x t d + (-t*r₂)*C t
  have hF (s t : ℝ) : mgSample (mgPoint r₁ e) (mgPoint s x) t (mgPoly a b) =
      B t - s*A t := by
    rw [mgSample_poly]
    dsimp [A, B]
    ring
  have hG (s t : ℝ) : mgSample (mgPoint r₂ e) (mgPoint s x) t (mgPoly c d) =
      D t - s*C t := by
    rw [mgSample_poly]
    dsimp [C, D]
    ring
  have hH (t : ℝ) : mgSample (mgPoint (r₁+r₂) e) (mgPoint z x) t
      (mgPoly (a*c) (b*c+a*d)) = B t*C t + A t*D t - z*A t*C t := by
    rw [mgSample_poly]
    simp only [map_add, map_mul, B, D, A, C]
    ring
  have hf0 := (hfm u).1
  have hg0 := (hgm (z-u)).1
  rw [hF] at hf0
  rw [← hu, hG] at hg0
  have hzero : mgSample (mgPoint (r₁+r₂) e) (mgPoint z x) (f u)
      (mgPoly (a*c) (b*c+a*d)) = 0 := by
    rw [hH]
    linear_combination C (f u) * hf0 + A (f u) * hg0
  have hmax (t : ℝ) (ht : mgSample (mgPoint (r₁+r₂) e) (mgPoint z x) t
      (mgPoly (a*c) (b*c+a*d)) = 0) : t ≤ f u := by
    by_contra! hlt
    rw [hH] at ht
    have hn : A t ≠ 0 := by
      intro hn
      obtain ⟨v, hv⟩ := mg_hit hfc hfa hfu hlt
      have h := (hfm v).1
      rw [hv, hF, hn, mul_zero, sub_zero] at h
      exact hlt.not_ge ((hfm u).2 t (by rw [hF, hn, mul_zero, sub_zero, h]))
    let w := B t / A t
    have hw : B t - w*A t = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
    have hw' : D t - (z-w)*C t = 0 := by
      have h : A t * (D t - (z-w)*C t) = 0 := by
        linear_combination ht - C t * hw
      exact (mul_eq_zero.mp h).resolve_left hn
    rcases le_total u w with huw | hwu
    · exact hlt.not_ge (((hfm w).2 t (by rwa [hF])).trans (hfa huw))
    · apply hlt.not_ge
      rw [hu]
      exact ((hgm (z-w)).2 t (by rwa [hG])).trans (hga (by linarith))
  rw [mg_max_cone hh hzero hmax]
  have Fcone (s : ℝ) := mg_max_cone hp (hfm s).1 (hfm s).2
  have Gcone (s : ℝ) := mg_max_cone hq (hgm s).1 (hgm s).2
  constructor
  · intro h
    exact ⟨u, (Fcone u).2 h, (Gcone (z-u)).2 (hu ▸ h)⟩
  · rintro ⟨s, hs, hs'⟩
    rcases le_total s u with h | h
    · exact (hfa h).trans ((Fcone s).1 hs)
    · rw [hu]
      exact (hga (show z-s ≤ z-u by linarith)).trans ((Gcone (z-s)).1 hs')

private theorem mg_pack {ι n : Type} [Fintype ι] [Fintype n] [Nonempty n]
    {K : Set (ι → ℝ)} (A : ι → Matrix n n ℝ) (hs : ∀ i, (A i).IsSymm)
    (hK : ∀ x, x ∈ K ↔ (∑ i, x i • A i).PosSemidef) : IsSpectrahedral K := by
  classical
  let E := (Fintype.equivFin n).symm
  let B := fun i => (A i).submatrix E E
  refine ⟨Fintype.card n, Fintype.card_pos, B, ?_, ?_⟩
  · intro i
    apply Matrix.ext
    intro j k
    exact congrFun (congrFun (hs i) (E j)) (E k)
  · apply Set.ext
    intro x
    rw [hK]
    change (∑ i, x i • A i).PosSemidef ↔ (∑ i, x i • B i).PosSemidef
    let D := ∑ i, x i • A i
    have he : (∑ i, x i • B i) = D.submatrix E E := by
      ext j k
      simp only [B, D, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]
    rw [he]
    constructor
    · intro h
      first | exact h.submatrix E | exact?
    · intro h
      have hh : ((D.submatrix E E).submatrix E.symm E.symm).PosSemidef := by
        first | exact h.submatrix E.symm | exact?
      have hid : (D.submatrix E E).submatrix E.symm E.symm = D := by
        ext i j
        simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
      rwa [hid] at hh

private theorem mg_pencil_split {ι n : Type} [Fintype ι]
    (A : Option ι → Matrix n n ℝ) (s : ℝ) (x : ι → ℝ) :
    (∑ i, mgPoint s x i • A i) = (∑ i, x i • A (some i)) + s • A none := by
  simp only [Fintype.sum_option, mgPoint, add_comm]

private theorem mg_base_symm {ι n : Type} [Fintype ι]
    (A : Option ι → Matrix n n ℝ) (hs : ∀ i, (A i).IsSymm) (x : ι → ℝ) :
    (∑ i, x i • A (some i)).IsSymm := by
  apply Matrix.ext
  intro j k
  change (∑ i, x i • A (some i)) k j = (∑ i, x i • A (some i)) j k
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun v : ℝ => x i • v) (congrFun (congrFun (hs (some i)) j) k)

/-- Eliminating the split mark of two spectrahedra needs no projection:
the resulting fiber sum has an explicit product-size pencil. -/
theorem mg_fiber_sum_spectrahedral {ι : Type} [Fintype ι]
    (K J M : Set (Option ι → ℝ)) (hK : IsSpectrahedral K) (hJ : IsSpectrahedral J)
    (kpos : mgPoint 1 0 ∈ K) (kneg : mgPoint (-1) 0 ∉ K)
    (jpos : mgPoint 1 0 ∈ J) (jneg : mgPoint (-1) 0 ∉ J)
    (hM : ∀ z x, mgPoint z x ∈ M ↔ ∃ s, mgPoint s x ∈ K ∧ mgPoint (z-s) x ∈ J) :
    IsSpectrahedral M := by
  classical
  obtain ⟨N, hN, A, hA, heA⟩ := hK
  obtain ⟨L, hL, B, hB, heB⟩ := hJ
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have pf (s : ℝ) (x : ι → ℝ) : mgPoint s x ∈ K ↔
      ((∑ i, x i • A (some i)) + s • A none).PosSemidef := by
    rw [heA]
    change (∑ i, mgPoint s x i • A i).PosSemidef ↔ _
    rw [mg_pencil_split]
  have qf (s : ℝ) (x : ι → ℝ) : mgPoint s x ∈ J ↔
      ((∑ i, x i • B (some i)) + s • B none).PosSemidef := by
    rw [heB]
    change (∑ i, mgPoint s x i • B i).PosSemidef ↔ _
    rw [mg_pencil_split]
  have hAp : (A none).PosSemidef := by simpa using (pf 1 0).1 kpos
  have hBp : (B none).PosSemidef := by simpa using (qf 1 0).1 jpos
  have hnA : A none ≠ 0 := by
    intro hz
    apply kneg
    apply (pf (-1) 0).2
    simpa [hz] using hAp
  have hnB : B none ≠ 0 := by
    intro hz
    apply jneg
    apply (qf (-1) 0).2
    simpa [hz] using hBp
  let U : Option ι → Matrix (Fin N × Fin L) (Fin N × Fin L) ℝ
    | none => A none ⊗ₖ B none
    | some i => (A (some i) ⊗ₖ B none) + (A none ⊗ₖ B (some i))
  have symA (i : Option ι) (j k : Fin N) : A i k j = A i j k :=
    congrFun (congrFun (hA i) j) k
  have symB (i : Option ι) (j k : Fin L) : B i k j = B i j k :=
    congrFun (congrFun (hB i) j) k
  have hU (i : Option ι) : (U i).IsSymm := by
    apply Matrix.ext
    intro j k
    change U i k j = U i j k
    cases i <;> simp only [U, Matrix.add_apply, Matrix.kronecker_apply, symA, symB]
  have hsum (s : ℝ) (x : ι → ℝ) : (∑ i, mgPoint s x i • U i) =
      ((∑ i, x i • A (some i)) ⊗ₖ B none) +
        (A none ⊗ₖ (∑ i, x i • B (some i))) + s • (A none ⊗ₖ B none) := by
    rw [mg_pencil_split]
    ext j k
    simp only [U, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kronecker_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  apply mg_pack U hU
  intro y
  obtain ⟨z, x, rfl⟩ : ∃ (z : ℝ) (x : ι → ℝ), y = mgPoint z x :=
    ⟨y none, y ∘ some, by funext i; cases i <;> rfl⟩
  rw [hM, hsum, marked_kronecker_psd_iff _ _ _ _ z (mg_base_symm A hA x)
    (mg_base_symm B hB x) hAp hBp hnA hnB]
  constructor
  · rintro ⟨s, hs, ht⟩
    exact ⟨s, z-s, by ring, (pf s x).1 hs, (qf (z-s) x).1 ht⟩
  · rintro ⟨s, t, he, hs, ht⟩
    refine ⟨s, (pf s x).2 hs, ?_⟩
    rw [show z-s = t by linarith]
    exact (qf t x).2 ht

theorem mg_glue_spectrahedral {ι : Type} [Fintype ι] (a b c d : MvPolynomial ι ℝ)
    (e : ι → ℝ) (r₁ r₂ : ℝ)
    (hp : IsHyperbolic (mgPoly a b) (mgPoint r₁ e))
    (hq : IsHyperbolic (mgPoly c d) (mgPoint r₂ e))
    (hh : IsHyperbolic (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e))
    (hpf : ∀ x, mgBranch (mgPoly a b) r₁ e x)
    (hqg : ∀ x, mgBranch (mgPoly c d) r₂ e x)
    (kp : IsSpectrahedral (hyperbolicityCone (mgPoly a b) (mgPoint r₁ e)))
    (jq : IsSpectrahedral (hyperbolicityCone (mgPoly c d) (mgPoint r₂ e)))
    (kpos : mgPoint 1 0 ∈ hyperbolicityCone (mgPoly a b) (mgPoint r₁ e))
    (kneg : mgPoint (-1) 0 ∉ hyperbolicityCone (mgPoly a b) (mgPoint r₁ e))
    (jpos : mgPoint 1 0 ∈ hyperbolicityCone (mgPoly c d) (mgPoint r₂ e))
    (jneg : mgPoint (-1) 0 ∉ hyperbolicityCone (mgPoly c d) (mgPoint r₂ e)) :
    IsSpectrahedral (hyperbolicityCone (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e)) :=
  mg_fiber_sum_spectrahedral _ _ _ kp jq kpos kneg jpos jneg
    (fun z x => mg_glue_cone_iff a b c d e x r₁ r₂ z hp hq hh (hpf x) (hqg x))
```
