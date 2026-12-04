```lean
open scoped Kronecker BigOperators

def mgPoint {ι : Type} (s : ℝ) (x : ι → ℝ) : Option ι → ℝ
  | none => s
  | some i => x i

noncomputable def mgPoly {ι : Type} (a b : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some b + MvPolynomial.X none * MvPolynomial.rename some a

private theorem mgPoly_eval {ι : Type} (a b : MvPolynomial ι ℝ)
    (s : ℝ) (x : ι → ℝ) :
    MvPolynomial.eval (mgPoint s x) (mgPoly a b) =
      MvPolynomial.eval x b + s * MvPolynomial.eval x a := by
  have hr (q : MvPolynomial ι ℝ) :
      MvPolynomial.eval (mgPoint s x) (MvPolynomial.rename some q) =
        MvPolynomial.eval x q := by
    change MvPolynomial.eval₂ (RingHom.id ℝ) _ (MvPolynomial.rename some q) = _
    rw [MvPolynomial.eval₂_rename] <;> rfl
  simp only [mgPoly, map_add, map_mul, hr, MvPolynomial.eval_X] <;> rfl

private noncomputable def mgLineValue {ι : Type} (e x : ι → ℝ) (t : ℂ) :
    MvPolynomial ι ℝ →+* ℂ :=
  (Polynomial.aeval t : Polynomial ℝ →ₐ[ℝ] ℂ).toRingHom.comp
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)))

private theorem mgLine_poly {ι : Type} (a b : MvPolynomial ι ℝ)
    (r s : ℝ) (e x : ι → ℝ) (t : ℂ) :
    mgLineValue (mgPoint r e) (mgPoint s x) t (mgPoly a b) =
      mgLineValue e x t b + ((r : ℂ) * t - (s : ℂ)) * mgLineValue e x t a := by
  have hr (q : MvPolynomial ι ℝ) :
      mgLineValue (mgPoint r e) (mgPoint s x) t (MvPolynomial.rename some q) =
        mgLineValue e x t q := by
    change Polynomial.aeval t (linePolynomial (MvPolynomial.rename some q) _ _) =
      Polynomial.aeval t (linePolynomial q e x)
    rw [linePolynomial_rename] <;> rfl
  have hX : mgLineValue (mgPoint r e) (mgPoint s x) t (MvPolynomial.X none) =
      (r : ℂ) * t - (s : ℂ) := by
    change Polynomial.aeval t
      (linePolynomial (MvPolynomial.X none) (mgPoint r e) (mgPoint s x)) = _
    simp [linePolynomial, mgPoint]
  simp only [mgPoly, map_add, map_mul, hr, hX]

private theorem mg_split_zero {K : Type*} [Field K] {a b c d z : K}
    (ha : a ≠ 0) (hz : b * c + a * d + z * (a * c) = 0) :
    ∃ w, b + w * a = 0 ∧ d + (z - w) * c = 0 := by
  let w := -(b / a)
  have hw : b + w * a = 0 := by
    dsimp [w]
    rw [neg_mul, div_mul_cancel₀ _ ha, add_neg_cancel]
  have hh : a * (d + (z - w) * c) = 0 := by
    linear_combination hz - c * hw
  exact ⟨w, hw, (mul_eq_zero.mp hh).resolve_left ha⟩

theorem mg_glue_hyperbolic {ι : Type} {m n : ℕ}
    (a b c d : MvPolynomial ι ℝ) (e : ι → ℝ) (r : ℝ)
    (ha : a.IsHomogeneous m) (hb : b.IsHomogeneous (m + 1))
    (hc : c.IsHomogeneous n) (hd : d.IsHomogeneous (n + 1))
    (hA : IsHyperbolic a e)
    (hcover : ∀ ρ : ℝ, IsHyperbolic (mgPoly a b) (mgPoint ρ e) ∨
      IsHyperbolic (mgPoly c d) (mgPoint (r - ρ) e)) :
    IsHyperbolic (mgPoly (a*c) (b*c+a*d)) (mgPoint r e) := by
  classical
  refine ⟨⟨m + n + 1, ?_⟩, ?_, ?_⟩
  · have ren {q : MvPolynomial ι ℝ} {k : ℕ} (hq : q.IsHomogeneous k) :
        (MvPolynomial.rename (some : ι → Option ι) q).IsHomogeneous k := by
      exact MvPolynomial.IsHomogeneous.rename_isHomogeneous hq
    have hbc : (b*c).IsHomogeneous (m+n+1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb.mul hc
    have had : (a*d).IsHomogeneous (m+n+1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha.mul hd
    have hX : (MvPolynomial.X none : MvPolynomial (Option ι) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ _
    unfold mgPoly
    apply (ren (hbc.add had)).add
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hX.mul (ren (ha.mul hc))
  · intro hz
    rw [mgPoly_eval] at hz
    simp only [map_add, map_mul] at hz
    obtain ⟨w, hw, hw'⟩ := mg_split_zero hA.2.1 hz
    rcases hcover w with h | h
    · exact h.2.1 (by rwa [mgPoly_eval])
    · exact h.2.1 (by rwa [mgPoly_eval])
  · intro y t hy
    by_contra ht
    let x := y ∘ some
    let s := y none
    have hη : mgPoint s x = y := by funext i; cases i <;> rfl
    have hz : mgLineValue (mgPoint r e) (mgPoint s x) t
        (mgPoly (a*c) (b*c+a*d)) = 0 := by
      rw [hη]
      exact hy
    rw [mgLine_poly] at hz
    simp only [map_add, map_mul] at hz
    have hne : mgLineValue e x t a ≠ 0 := fun h => ht (hA.2.2 x t h)
    obtain ⟨w, hw, hw'⟩ := mg_split_zero hne hz
    let ρ := w.im / t.im
    let σ := ρ * t.re - w.re
    have hmatch : (ρ : ℂ) * t - (σ : ℂ) = w := by
      apply Complex.ext
      · simp [σ, Complex.mul_re] <;> ring
      · simp [ρ, Complex.mul_im, div_mul_cancel₀ _ ht]
    rcases hcover ρ with h | h
    · apply ht
      apply h.2.2 (mgPoint σ x) t
      change mgLineValue _ _ t (mgPoly a b) = 0
      rwa [mgLine_poly, hmatch]
    · apply ht
      apply h.2.2 (mgPoint (s-σ) x) t
      change mgLineValue _ _ t (mgPoly c d) = 0
      rw [mgLine_poly]
      have hmatch' : ((r-ρ : ℝ) : ℂ) * t - ((s-σ : ℝ) : ℂ) =
          (r : ℂ) * t - (s : ℂ) - w := by
        rw [← hmatch]
        push_cast <;> ring
      rwa [hmatch']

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
      exact h.submatrix E
    · intro h
      have hh := h.submatrix E.symm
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

/-- The sum of the two feasible mark fibers is represented by a pencil on
the product of the original matrix index sets. -/
theorem mg_fiber_sum_spectrahedral {ι : Type} [Fintype ι]
    (K J M : Set (Option ι → ℝ)) (hK : IsSpectrahedral K) (hJ : IsSpectrahedral J)
    (kpos : mgPoint 1 0 ∈ K) (kproper : ∃ s, mgPoint s 0 ∉ K)
    (jpos : mgPoint 1 0 ∈ J) (jproper : ∃ s, mgPoint s 0 ∉ J)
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
    obtain ⟨s, hs⟩ := kproper
    apply hs
    apply (pf s 0).2
    simpa [hz] using hAp
  have hnB : B none ≠ 0 := by
    intro hz
    obtain ⟨s, hs⟩ := jproper
    apply hs
    apply (qf s 0).2
    simpa [hz] using hBp
  let U : Option ι → Matrix (Fin N × Fin L) (Fin N × Fin L) ℝ
    | none => A none ⊗ₖ B none
    | some i => (A (some i) ⊗ₖ B none) + (A none ⊗ₖ B (some i))
  have symA (i : Option ι) (j k : Fin N) : A i k j = A i j k :=
    congrFun (congrFun (hA i) j) k
  have symB (i : Option ι) (j k : Fin L) : B i k j = B i j k :=
    congrFun (congrFun (hB i) j) k
  have entry (P : Matrix (Fin N) (Fin N) ℝ) (Q : Matrix (Fin L) (Fin L) ℝ)
      (j k : Fin N × Fin L) : (P ⊗ₖ Q) j k = P j.1 k.1 * Q j.2 k.2 := by
    cases j
    cases k
    rfl
  have hU (i : Option ι) : (U i).IsSymm := by
    apply Matrix.ext
    rintro ⟨j₁,j₂⟩ ⟨k₁,k₂⟩
    cases i with
    | none =>
      change A none k₁ j₁ * B none k₂ j₂ = A none j₁ k₁ * B none j₂ k₂
      rw [symA none j₁ k₁, symB none j₂ k₂]
    | some i =>
      change A (some i) k₁ j₁ * B none k₂ j₂ + A none k₁ j₁ * B (some i) k₂ j₂ =
        A (some i) j₁ k₁ * B none j₂ k₂ + A none j₁ k₁ * B (some i) j₂ k₂
      rw [symA (some i) j₁ k₁, symB none j₂ k₂, symA none j₁ k₁, symB (some i) j₂ k₂]
  have hsum (s : ℝ) (x : ι → ℝ) : (∑ i, mgPoint s x i • U i) =
      ((∑ i, x i • A (some i)) ⊗ₖ B none) +
        (A none ⊗ₖ (∑ i, x i • B (some i))) + s • (A none ⊗ₖ B none) := by
    rw [mg_pencil_split]
    apply Matrix.ext
    intro j k
    simp only [U, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, entry,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    all_goals simp only [mul_assoc, mul_left_comm, mul_comm]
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

private theorem mg_mark_tests {ι : Type} [Fintype ι] {p : MvPolynomial (Option ι) ℝ}
    {r : ℝ} {e : ι → ℝ} (hp : IsHyperbolic p (mgPoint r e))
    (hf : mgBranch p r e 0) (hk : IsSpectrahedral (hyperbolicityCone p (mgPoint r e))) :
    mgPoint 1 0 ∈ hyperbolicityCone p (mgPoint r e) ∧
      ∃ s, mgPoint s 0 ∉ hyperbolicityCone p (mgPoint r e) := by
  classical
  obtain ⟨f, _, hfa, hfu, hfm⟩ := hf
  have hcone (s : ℝ) := mg_max_cone hp (hfm s).1 (hfm s).2
  have h0 : mgPoint 0 0 ∈ hyperbolicityCone p (mgPoint r e) := by
    obtain ⟨N, _, A, _, hK⟩ := hk
    rw [hK]
    change (∑ i, mgPoint (0 : ℝ) (0 : ι → ℝ) i • A i).PosSemidef
    rw [mg_pencil_split]
    have hz : (0 : Matrix (Fin N) (Fin N) ℝ).PosSemidef := by
      first | exact Matrix.PosSemidef.zero | exact?
    simpa using hz
  obtain ⟨s, hs⟩ := hfu 0
  exact ⟨(hcone 1).2 ((hfa zero_le_one).trans ((hcone 0).1 h0)),
    s, fun h => hs.not_ge ((hcone s).1 h)⟩

theorem mg_glue_spectrahedral {ι : Type} [Fintype ι] (a b c d : MvPolynomial ι ℝ)
    (e : ι → ℝ) (r₁ r₂ : ℝ)
    (hp : IsHyperbolic (mgPoly a b) (mgPoint r₁ e))
    (hq : IsHyperbolic (mgPoly c d) (mgPoint r₂ e))
    (hh : IsHyperbolic (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e))
    (hpf : ∀ x, mgBranch (mgPoly a b) r₁ e x)
    (hqg : ∀ x, mgBranch (mgPoly c d) r₂ e x)
    (kp : IsSpectrahedral (hyperbolicityCone (mgPoly a b) (mgPoint r₁ e)))
    (jq : IsSpectrahedral (hyperbolicityCone (mgPoly c d) (mgPoint r₂ e))) :
    IsSpectrahedral (hyperbolicityCone (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e)) := by
  obtain ⟨kpos, kproper⟩ := mg_mark_tests hp (hpf 0) kp
  obtain ⟨jpos, jproper⟩ := mg_mark_tests hq (hqg 0) jq
  exact mg_fiber_sum_spectrahedral _ _ _ kp jq kpos kproper jpos jproper
    (fun z x => mg_glue_cone_iff a b c d e x r₁ r₂ z hp hq hh (hpf x) (hqg x))

/-- A closure theorem whose assumptions concern only the input polynomials,
their directions, and their cone certificates. -/
theorem mg_glue_of_cover {ι : Type} [Fintype ι] {m n : ℕ}
    (a b c d : MvPolynomial ι ℝ) (e : ι → ℝ) (r₁ r₂ : ℝ)
    (ha : a.IsHomogeneous m) (hb : b.IsHomogeneous (m+1))
    (hc : c.IsHomogeneous n) (hd : d.IsHomogeneous (n+1)) (hA : IsHyperbolic a e)
    (hp : IsHyperbolic (mgPoly a b) (mgPoint r₁ e))
    (hq : IsHyperbolic (mgPoly c d) (mgPoint r₂ e))
    (hcover : ∀ ρ : ℝ, IsHyperbolic (mgPoly a b) (mgPoint ρ e) ∨
      IsHyperbolic (mgPoly c d) (mgPoint (r₁+r₂-ρ) e))
    (hpf : ∀ x, mgBranch (mgPoly a b) r₁ e x)
    (hqg : ∀ x, mgBranch (mgPoly c d) r₂ e x)
    (kp : IsSpectrahedral (hyperbolicityCone (mgPoly a b) (mgPoint r₁ e)))
    (jq : IsSpectrahedral (hyperbolicityCone (mgPoly c d) (mgPoint r₂ e))) :
    IsHyperbolic (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e) ∧
      IsSpectrahedral (hyperbolicityCone (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e)) := by
  have hh := mg_glue_hyperbolic a b c d e (r₁+r₂) ha hb hc hd hA hcover
  exact ⟨hh, mg_glue_spectrahedral a b c d e r₁ r₂ hp hq hh hpf hqg kp jq⟩
```
