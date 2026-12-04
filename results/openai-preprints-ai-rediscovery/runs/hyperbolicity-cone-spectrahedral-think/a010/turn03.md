```lean
open scoped Kronecker

theorem marked_line_morphism {ι K : Type} [CommRing K]
    (p : MvPolynomial ι ℝ) (e x : ι → ℝ)
    (f : Polynomial ℝ →+* K) (v : MvPolynomial ι ℝ →+* K)
    (hC : ∀ a : ℝ, f (Polynomial.C a) = v (MvPolynomial.C a))
    (hX : ∀ i, f (Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) =
      v (MvPolynomial.X i)) :
    f (linePolynomial p e x) = v p := by
  let L : MvPolynomial ι ℝ →+* Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))
  change f (L p) = v p
  have hc (a : ℝ) : f (L (MvPolynomial.C a)) = v (MvPolynomial.C a) := by
    simpa [L] using hC a
  have hx (i : ι) : f (L (MvPolynomial.X i)) = v (MvPolynomial.X i) := by
    simpa [L] using hX i
  induction p using MvPolynomial.induction_on
  · exact hc _
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p i hp
    simp only [map_mul, hp, hx]

theorem marked_line_translate {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ)
    (r : ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e (fun i => x i + r * e i)) =
      Polynomial.aeval (t - (r : ℂ)) (linePolynomial p e x) := by
  let L : MvPolynomial ι ℝ →+* Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))
  let v : MvPolynomial ι ℝ →+* ℂ := (Polynomial.aeval (t - (r : ℂ))).toRingHom.comp L
  change _ = v p
  apply marked_line_morphism p e _ (Polynomial.aeval t).toRingHom v
  · intro a
    simp [v, L]
  · intro i
    simp [v, L] <;> ring

theorem marked_line_eval_real {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (r : ℝ) :
    (linePolynomial p e x).eval r = MvPolynomial.eval (fun i => e i * r - x i) p := by
  apply marked_line_morphism p e x (Polynomial.evalRingHom r)
    (MvPolynomial.eval (fun i => e i * r - x i))
  · intro a
    simp
  · intro i
    simp

theorem marked_aeval_ofReal (q : Polynomial ℝ) (y : ℝ) :
    Polynomial.aeval (y : ℂ) q = ((q.eval y : ℝ) : ℂ) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp

theorem marked_section_of_cone_pencil {ι n : Type} [Fintype n]
    (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (hp : IsHyperbolic p e)
    (M V : Matrix n n ℝ) (hV : V.PosSemidef) (hnV : V ≠ 0)
    (hpen : ∀ r : ℝ, (fun i => x i + r * e i) ∈ hyperbolicityCone p e ↔
      (M + r • V).PosSemidef) :
    ∃ u : ℝ,
      IsGreatest {s : ℝ | MvPolynomial.eval (fun i => e i * (-s) - x i) p = 0} u ∧
      ∀ r : ℝ, (M + r • V).PosSemidef ↔ u ≤ r := by
  classical
  let q := linePolynomial p e x
  have hq : q ≠ 0 := by
    intro hz
    have ht : Polynomial.aeval Complex.I q = 0 := by rw [hz, map_zero]
    simpa using hp.2.2 x Complex.I ht
  let R : Finset ℝ := q.roots.toFinset.image (fun t : ℝ => -t)
  have memR (s : ℝ) : s ∈ R ↔ q.eval (-s) = 0 := by
    constructor
    · intro h
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      change q.eval (- -t) = 0
      rw [neg_neg]
      exact (Polynomial.mem_roots hq).mp (Multiset.mem_toFinset.mp ht)
    · intro h
      exact Finset.mem_image.mpr
        ⟨-s, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h), neg_neg s⟩
  have sec (r : ℝ) : (M + r • V).PosSemidef ↔ ∀ s ∈ R, s ≤ r := by
    rw [← hpen r]
    constructor
    · intro hm s hs
      have hz : Polynomial.aeval ((r : ℂ) - (s : ℂ))
          (linePolynomial p e (fun i => x i + r * e i)) = 0 := by
        rw [marked_line_translate,
          show (r : ℂ) - (s : ℂ) - (r : ℂ) = ((-s : ℝ) : ℂ) by push_cast; ring]
        change Polynomial.aeval ((-s : ℝ) : ℂ) q = 0
        simp only [marked_aeval_ofReal, (memR s).mp hs, Complex.ofReal_zero]
      have h := (hm _ hz).2
      simpa only [Complex.sub_re, Complex.ofReal_re, sub_nonneg] using h
    · intro hb t ht
      rw [marked_line_translate] at ht
      have him : t.im = 0 := by simpa using hp.2.2 x _ ht
      have hc : ((-(r - t.re) : ℝ) : ℂ) = t - (r : ℂ) := by
        apply Complex.ext
        · simp <;> ring
        · simp [him]
      have hz : ((q.eval (-(r - t.re)) : ℝ) : ℂ) = 0 := by
        rw [← marked_aeval_ofReal, hc]
        exact ht
      have h := hb (r - t.re) ((memR _).mpr (by exact_mod_cast hz))
      exact ⟨him, by linarith⟩
  have hRn : R.Nonempty := by
    by_contra hn
    obtain ⟨v, hv⟩ := glueQ_exists_pos hV hnV
    let r := -(glueQ M v + 1) / glueQ V v
    have hps := (sec r).2 (fun s hs => (hn ⟨s, hs⟩).elim)
    have h := hps.dotProduct_mulVec_nonneg v
    simp only [← glueQ_eq, glueQ_add, glueQ_smul] at h
    have hr : r * glueQ V v = -(glueQ M v + 1) := div_mul_cancel₀ _ hv.ne'
    linarith only [h, hr]
  have hS (s : ℝ) : s ∈ R ↔ MvPolynomial.eval (fun i => e i * (-s) - x i) p = 0 := by
    rw [memR]
    change (linePolynomial p e x).eval (-s) = 0 ↔ _
    rw [marked_line_eval_real]
  refine ⟨R.max' hRn, ⟨(hS _).mp (R.max'_mem hRn), ?_⟩, ?_⟩
  · intro s hs
    exact R.le_max' s ((hS s).mpr hs)
  · intro r
    exact (sec r).trans ⟨fun h => h _ (R.max'_mem hRn),
      fun h s hs => (R.le_max' s hs).trans h⟩

theorem marked_glue_ray_of_pencil_sections
    {n m : Type} [Fintype n] [Fintype m]
    (H A E : Matrix n n ℝ) (J C D : Matrix m m ℝ)
    (hH : H.IsSymm) (hJ : J.IsSymm)
    (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hEA : (E - A).PosSemidef) (hDC : (D - C).PosSemidef)
    (hnA : A ≠ 0) (hnC : C ≠ 0)
    (a b c d : ℝ → ℝ)
    (hF : ∀ s : ℝ, ∃ u : ℝ, IsGreatest {r : ℝ | b r + s * a r = 0} u ∧
      ∀ r : ℝ, (H + s • A + r • E).PosSemidef ↔ u ≤ r)
    (hG : ∀ t : ℝ, ∃ u : ℝ, IsGreatest {r : ℝ | d r + t * c r = 0} u ∧
      ∀ r : ℝ, (J + t • C + r • D).PosSemidef ↔ u ≤ r)
    (z : ℝ) :
    ((H ⊗ₖ C) + (A ⊗ₖ J) + z • (A ⊗ₖ C)).PosSemidef ↔
      ∀ r : ℝ, z * a r * c r + b r * c r + a r * d r = 0 → r ≤ 0 := by
  classical
  choose f hfr hf using hF
  choose g hgr hg using hG
  have regular (k : Type) [Fintype k] (M U V : Matrix k k ℝ) (u : ℝ → ℝ)
      (hU : U.PosSemidef) (hVU : (V - U).PosSemidef) (hn : U ≠ 0)
      (he : ∀ s r : ℝ, (M + s • U + r • V).PosSemidef ↔ u s ≤ r) :
      Antitone u ∧ Continuous u ∧ ∀ r : ℝ, ∃ s : ℝ, r ≤ u s := by
    have sm (B : Matrix k k ℝ) (hB : B.PosSemidef) {q : ℝ} (hq : 0 ≤ q) :
        (q • B).PosSemidef := by
      simpa only [zero_add] using
        (glue_shift_psd (H := (0 : Matrix k k ℝ)) (by rfl) hB q (fun v => by
          have hv : 0 ≤ glueQ B v := by
            rw [glueQ_eq]
            exact hB.dotProduct_mulVec_nonneg v
          simpa [glueQ] using mul_nonneg hq hv))
    have base (s : ℝ) : (M + s • U + u s • V).PosSemidef := (he s _).2 le_rfl
    have anti : Antitone u := by
      intro s t hst
      apply (he t _).1
      rw [show M + t • U + u s • V =
          M + s • U + u s • V + (t - s) • U by rw [sub_smul]; abel]
      exact (base s).add (sm U hU (sub_nonneg.mpr hst))
    have slope {s t : ℝ} (hst : s ≤ t) : u s ≤ u t + (t - s) := by
      apply (he s _).1
      rw [show M + s • U + (u t + (t - s)) • V =
          M + t • U + u t • V + (t - s) • (V - U) by
            simp only [add_smul, sub_smul, smul_sub]
            abel]
      exact (base t).add (sm (V - U) hVU (sub_nonneg.mpr hst))
    refine ⟨anti, ?_, ?_⟩
    · apply Metric.continuous_iff.mpr
      intro x ε hε
      refine ⟨ε, hε, ?_⟩
      intro y hy
      rw [Real.dist_eq, abs_lt] at hy ⊢
      rcases le_total x y with h | h <;>
        constructor <;> linarith only [anti h, slope h, hy.1, hy.2]
    · obtain ⟨v, hv⟩ := glueQ_exists_pos hU hn
      intro r
      let s := -(glueQ M v + r * glueQ V v + 1) / glueQ U v
      refine ⟨s, le_of_not_gt ?_⟩
      intro hlt
      have hp := ((he s r).2 hlt.le).dotProduct_mulVec_nonneg v
      simp only [← glueQ_eq, glueQ_add, glueQ_smul] at hp
      have hs : s * glueQ U v = -(glueQ M v + r * glueQ V v + 1) :=
        div_mul_cancel₀ _ hv.ne'
      linarith only [hp, hs]
  obtain ⟨af, cf, uf⟩ := regular n H A E f hA hEA hnA hf
  obtain ⟨ag, cg, ug⟩ := regular m J C D g hC hDC hnC hg
  have hit (k : ℝ → ℝ) (hk : Continuous k) (hm : Antitone k)
      (hu : ∀ y : ℝ, ∃ v : ℝ, y ≤ k v) (s r : ℝ) (hl : k s < r) :
      ∃ q : ℝ, q < s ∧ k q = r := by
    obtain ⟨v, hv⟩ := hu r
    have hvs : v < s := lt_of_not_ge (fun h => hl.not_ge (hv.trans (hm h)))
    have hi : -r ∈ Set.Icc (-k v) (-k s) := ⟨neg_le_neg hv, neg_le_neg hl.le⟩
    obtain ⟨q, hq, he⟩ := intermediate_value_Icc hvs.le hk.neg.continuousOn hi
    have he' : k q = r := neg_inj.mp (show -(k q) = -r from he)
    exact ⟨q, lt_of_le_of_ne hq.2 (fun h => hl.ne (h ▸ he')), he'⟩
  rw [marked_kronecker_psd_iff H A J C z hH hJ hA hC hnA hnC]
  constructor
  · rintro ⟨s, t, hst, hs, ht⟩ r hroot
    by_contra! hr
    have hfs : f s < r := lt_of_le_of_lt ((hf s 0).1 (by simpa using hs)) hr
    have hgt : g t < r := lt_of_le_of_lt ((hg t 0).1 (by simpa using ht)) hr
    obtain ⟨q, hqs, hqr⟩ := hit f cf af uf s r hfs
    obtain ⟨v, hvt, hvr⟩ := hit g cg ag ug t r hgt
    have hb : b r + q * a r = 0 := by rw [← hqr]; exact (hfr q).1
    have hd : d r + v * c r = 0 := by rw [← hvr]; exact (hgr v).1
    have ha : a r ≠ 0 := by
      intro h
      apply hfs.not_ge
      apply (hfr s).2
      change b r + s * a r = 0
      simpa only [h, mul_zero, add_zero] using hb
    have hc : c r ≠ 0 := by
      intro h
      apply hgt.not_ge
      apply (hgr t).2
      change d r + t * c r = 0
      simpa only [h, mul_zero, add_zero] using hd
    have hne : z - q - v ≠ 0 := by linarith only [hst, hqs, hvt]
    apply mul_ne_zero (mul_ne_zero hne ha) hc
    linear_combination hroot - c r * hb - a r * hd
  · intro hroot
    obtain ⟨l, hl⟩ := uf (g z)
    obtain ⟨v, hv⟩ := ug (f 0)
    let L := min 0 l
    let R := max 0 (z - v)
    have hL : L ≤ 0 := min_le_left _ _
    have hR : 0 ≤ R := le_max_left _ _
    have hLl : L ≤ l := min_le_right _ _
    have hRv : z - R ≤ v := by
      have hh : z - v ≤ R := le_max_right _ _
      linarith
    have hLz : z ≤ z - L := by linarith
    have hlo : g (z - L) ≤ f L := (ag hLz).trans (hl.trans (af hLl))
    have hhi : f R ≤ g (z - R) := (af hR).trans (hv.trans (ag hRv))
    let k (s : ℝ) := g (z - s) - f s
    have hk : Continuous k := (cg.comp (continuous_const.sub continuous_id)).sub cf
    have hi : (0 : ℝ) ∈ Set.Icc (k L) (k R) := ⟨sub_nonpos.mpr hlo, sub_nonneg.mpr hhi⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (hL.trans hR) hk.continuousOn hi
    have he : g (z - s) = f s := sub_eq_zero.mp hs
    have hb : b (f s) + s * a (f s) = 0 := (hfr s).1
    have hd : d (f s) + (z - s) * c (f s) = 0 := by
      rw [← he]
      exact (hgr (z - s)).1
    have hle : f s ≤ 0 := hroot (f s) (by
      linear_combination c (f s) * hb + a (f s) * hd)
    refine ⟨s, z - s, by ring, ?_, ?_⟩
    · simpa only [zero_smul, add_zero] using (hf s 0).2 hle
    · simpa only [zero_smul, add_zero] using (hg (z - s) 0).2 (he.trans_le hle)

def markedVec {ι : Type} (x : ι → ℝ) (s : ℝ) : Option ι → ℝ
  | none => s
  | some i => x i

noncomputable def markedLinearForm {ι : Type} (a b : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some b + MvPolynomial.X none * MvPolynomial.rename some a

theorem markedLinearForm_eval {ι : Type} (a b : MvPolynomial ι ℝ) (v : Option ι → ℝ) :
    MvPolynomial.eval v (markedLinearForm a b) =
      MvPolynomial.eval (fun i => v (some i)) b +
      v none * MvPolynomial.eval (fun i => v (some i)) a := by
  have ren (p : MvPolynomial ι ℝ) :
      MvPolynomial.eval v (MvPolynomial.rename some p) =
      MvPolynomial.eval (fun i => v (some i)) p := by
    induction p using MvPolynomial.induction_on
    · simp
    · rename_i p q hp hq
      simp only [map_add, hp, hq]
    · rename_i p i hp
      simp [hp]
  simp only [markedLinearForm, map_add, map_mul, MvPolynomial.eval_X, ren]

noncomputable def markedBaseEval {ι : Type} (p : MvPolynomial ι ℝ)
    (e x : ι → ℝ) (r : ℝ) : ℝ :=
  MvPolynomial.eval (fun i => e i * (-r) - x i) p

theorem markedForm_pencil_section {ι n : Type} [Fintype n]
    (a b : MvPolynomial ι ℝ) (e : ι → ℝ)
    (hp : IsHyperbolic (markedLinearForm a b) (markedVec e 1))
    (H : (ι → ℝ) →ₗ[ℝ] Matrix n n ℝ) (A : Matrix n n ℝ)
    (hE : (H e).PosSemidef) (hA : A.PosSemidef) (hnA : A ≠ 0)
    (hpen : ∀ x s, markedVec x s ∈ hyperbolicityCone (markedLinearForm a b) (markedVec e 1) ↔
      (H x + s • A).PosSemidef)
    (x : ι → ℝ) (s : ℝ) :
    ∃ u : ℝ, IsGreatest {r : ℝ |
      (markedBaseEval b e x r - r * markedBaseEval a e x r) +
        s * (-markedBaseEval a e x r) = 0} u ∧
      ∀ r : ℝ, (H x + s • A + r • (H e + A)).PosSemidef ↔ u ≤ r := by
  have hn : H e + A ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := glueQ_exists_pos hA hnA
    have he : 0 ≤ glueQ (H e) v := by
      rw [glueQ_eq]
      exact hE.dotProduct_mulVec_nonneg v
    have hzero : glueQ (H e + A) v = 0 := by rw [hz]; simp [glueQ]
    rw [glueQ_add] at hzero
    linarith
  have hsection (r : ℝ) :
      (fun i => markedVec x s i + r * markedVec e 1 i) ∈
          hyperbolicityCone (markedLinearForm a b) (markedVec e 1) ↔
        (H x + s • A + r • (H e + A)).PosSemidef := by
    have heq : (fun i => markedVec x s i + r * markedVec e 1 i) =
        markedVec (x + r • e) (s + r) := by
      funext i
      cases i <;> simp [markedVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq, hpen, map_add, map_smul, add_smul, smul_add,
      show H x + r • H e + (s • A + r • A) = H x + s • A + (r • H e + r • A) by abel]
  obtain ⟨u, hroot, hup⟩ := marked_section_of_cone_pencil (markedLinearForm a b)
    (markedVec e 1) (markedVec x s) hp (H x + s • A) (H e + A) (hE.add hA) hn hsection
  have ev (r : ℝ) : MvPolynomial.eval
      (fun i => markedVec e 1 i * (-r) - markedVec x s i) (markedLinearForm a b) =
      (markedBaseEval b e x r - r * markedBaseEval a e x r) +
        s * (-markedBaseEval a e x r) := by
    rw [markedLinearForm_eval]
    change markedBaseEval b e x r + (1 * (-r) - s) * markedBaseEval a e x r = _
    ring
  exact ⟨u, by simpa only [ev] using hroot, hup⟩

theorem marked_cone_real_section {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ)
    (hreal : ∀ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0) :
    x ∈ hyperbolicityCone p e ↔
      ∀ r : ℝ, MvPolynomial.eval (fun i => e i * (-r) - x i) p = 0 → r ≤ 0 := by
  constructor
  · intro hm r hr
    have hq : (linePolynomial p e x).eval (-r) = 0 := by rwa [marked_line_eval_real]
    have hc : Polynomial.aeval ((-r : ℝ) : ℂ) (linePolynomial p e x) = 0 := by
      rw [marked_aeval_ofReal, hq, Complex.ofReal_zero]
    simpa using (hm _ hc).2
  · intro h t ht
    have hi := hreal t ht
    have he : (t.re : ℂ) = t := by
      apply Complex.ext <;> simp [hi]
    have hq : (((linePolynomial p e x).eval t.re : ℝ) : ℂ) = 0 := by
      rw [← marked_aeval_ofReal, he]
      exact ht
    have hz : MvPolynomial.eval (fun i => e i * t.re - x i) p = 0 := by
      rw [← marked_line_eval_real]
      exact_mod_cast hq
    have hneg : -t.re ≤ 0 := h (-t.re) (by simpa only [neg_neg] using hz)
    exact ⟨hi, neg_nonpos.mp hneg⟩

theorem marked_glued_cone_pencil {ι n m : Type} [Fintype n] [Fintype m]
    (a b c d : MvPolynomial ι ℝ) (e : ι → ℝ)
    (hF : IsHyperbolic (markedLinearForm a b) (markedVec e 1))
    (hG : IsHyperbolic (markedLinearForm c d) (markedVec e 1))
    (H : (ι → ℝ) →ₗ[ℝ] Matrix n n ℝ) (A : Matrix n n ℝ)
    (J : (ι → ℝ) →ₗ[ℝ] Matrix m m ℝ) (C : Matrix m m ℝ)
    (hH : ∀ x, (H x).IsSymm) (hJ : ∀ x, (J x).IsSymm)
    (hE : (H e).PosSemidef) (hD : (J e).PosSemidef)
    (hA : A.PosSemidef) (hC : C.PosSemidef) (hnA : A ≠ 0) (hnC : C ≠ 0)
    (hpF : ∀ x s, markedVec x s ∈ hyperbolicityCone (markedLinearForm a b) (markedVec e 1) ↔
      (H x + s • A).PosSemidef)
    (hpG : ∀ x s, markedVec x s ∈ hyperbolicityCone (markedLinearForm c d) (markedVec e 1) ↔
      (J x + s • C).PosSemidef)
    (x : ι → ℝ) (z : ℝ)
    (hreal : ∀ t : ℂ, Polynomial.aeval t (linePolynomial
      (markedLinearForm (a * c) (b * c + a * d)) (markedVec e 2) (markedVec x z)) = 0 →
      t.im = 0) :
    markedVec x z ∈ hyperbolicityCone (markedLinearForm (a * c) (b * c + a * d))
      (markedVec e 2) ↔
      ((H x ⊗ₖ C) + (A ⊗ₖ J x) + z • (A ⊗ₖ C)).PosSemidef := by
  let aa := fun r => -markedBaseEval a e x r
  let bb := fun r => markedBaseEval b e x r - r * markedBaseEval a e x r
  let cc := fun r => -markedBaseEval c e x r
  let dd := fun r => markedBaseEval d e x r - r * markedBaseEval c e x r
  have hk := marked_glue_ray_of_pencil_sections (H x) A (H e + A) (J x) C (J e + C)
    (hH x) (hJ x) hA hC (by simpa using hE) (by simpa using hD) hnA hnC aa bb cc dd
    (markedForm_pencil_section a b e hF H A hE hA hnA hpF x)
    (markedForm_pencil_section c d e hG J C hD hC hnC hpG x) z
  have ev (r : ℝ) : MvPolynomial.eval
      (fun i => markedVec e 2 i * (-r) - markedVec x z i)
      (markedLinearForm (a * c) (b * c + a * d)) =
      -(z * aa r * cc r + bb r * cc r + aa r * dd r) := by
    rw [markedLinearForm_eval]
    simp only [map_add, map_mul]
    change markedBaseEval b e x r * markedBaseEval c e x r +
      markedBaseEval a e x r * markedBaseEval d e x r +
      (2 * (-r) - z) * (markedBaseEval a e x r * markedBaseEval c e x r) = _
    dsimp only [aa, bb, cc, dd]
    ring
  rw [marked_cone_real_section _ _ _ hreal, hk]
  simp only [ev, neg_eq_zero]
```
