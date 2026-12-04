```lean
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem garding_transport_aux
    {S : Type*} [TopologicalSpace S] [PreconnectedSpace S] {d : ℕ}
    (F : S → ℂ → ℝ → ℂ)
    (hc : Continuous (fun q : S × (ℂ × ℝ) => F q.1 q.2.1 q.2.2))
    (hfac : ∀ s, ∃ r : Fin d → ℂ, ∀ (z : ℂ) (v : ℝ),
      F s z v = ∏ j, (z - (v : ℂ) * r j))
    (hreal : ∀ s z, F s z 1 = 0 → z.im ≠ 0)
    (s₀ : S) (h₀ : ∀ z, F s₀ z 1 = 0 → z.im < 0) :
    ∀ s (z : ℂ), 0 < z.im → z.im ^ d ≤ ‖F s z 1‖ := by
  classical
  choose r hr using hfac
  have hroot (s : S) (j : Fin d) : F s (r s j) 1 = 0 := by
    rw [hr]
    simp only [Complex.ofReal_one, one_mul]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  let G : Set S := {s | ∀ j, (r s j).im < 0}
  let H : Set S := ⋂ z : {z : ℂ // 0 < z.im},
    {s | z.val.im ^ d ≤ ‖F s z.val 1‖}
  have hGH : G = H := by
    ext s
    constructor
    · intro hs
      apply Set.mem_iInter.mpr
      intro z
      have hi (j : Fin d) : z.val.im ≤ ‖z.val - r s j‖ := by
        calc
          z.val.im ≤ (z.val - r s j).im := by
            rw [Complex.sub_im]
            linarith [show (r s j).im < 0 from hs j]
          _ ≤ _ := Complex.im_le_norm _
      have hprod (T : Finset (Fin d)) :
          (∏ _j ∈ T, z.val.im) ≤ ∏ j ∈ T, ‖z.val - r s j‖ := by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert j T hj ih =>
          simp only [Finset.prod_insert hj]
          exact mul_le_mul (hi j) ih
            (Finset.prod_nonneg fun _ _ => z.property.le) (norm_nonneg _)
      change z.val.im ^ d ≤ ‖F s z.val 1‖
      simpa [hr, norm_prod] using hprod Finset.univ
    · intro hs j
      by_contra! hj
      have hp : 0 < (r s j).im :=
        lt_of_le_of_ne hj (Ne.symm (hreal s _ (hroot s j)))
      have hb : (r s j).im ^ d ≤ ‖F s (r s j) 1‖ :=
        Set.mem_iInter.mp hs ⟨r s j, hp⟩
      rw [hroot, norm_zero] at hb
      exact (not_lt_of_ge hb) (pow_pos hp d)
  have hclosed : IsClosed G := by
    rw [hGH]
    apply isClosed_iInter
    intro z
    exact isClosed_le continuous_const
      (hc.comp (continuous_id.prodMk
        (continuous_const : Continuous (fun _ : S => (z.val, (1 : ℝ)))))).norm
  let K : Set (ℂ × ℝ) :=
    (Metric.closedBall (0 : ℂ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩
      {q | 0 ≤ q.1.im ∧ ‖q.1‖ + q.2 = 1}
  have hK : IsCompact K := by
    apply ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))).inter_right
    exact (isClosed_le continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (isClosed_eq (continuous_fst.norm.add continuous_snd) continuous_const)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Z : Set (S × K) := {q | F q.1 q.2.val.1 q.2.val.2 = 0}
  have hZ : IsClosed Z := by
    exact isClosed_eq
      (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      continuous_const
  have hproj : IsClosedMap (Prod.fst : S × K → S) := isClosedMap_fst_of_compactSpace
  have hcomp : G = (Prod.fst '' Z)ᶜ := by
    ext s
    constructor
    · intro hs hbad
      obtain ⟨⟨t, q⟩, hz, hts⟩ := hbad
      change t = s at hts
      subst t
      change F s q.val.1 q.val.2 = 0 at hz
      rw [hr] at hz
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hz
      have hu := sub_eq_zero.mp hj
      have hq := q.property
      change ((_ ∧ (0 ≤ q.val.2 ∧ q.val.2 ≤ 1)) ∧
        0 ≤ q.val.1.im ∧ ‖q.val.1‖ + q.val.2 = 1) at hq
      have hv : 0 < q.val.2 := by
        apply lt_of_le_of_ne hq.1.2.1
        intro he
        have hu0 : q.val.1 = 0 := by simpa [← he] using hu
        have hn := hq.2.2
        simp [hu0, ← he] at hn
      have him : q.val.1.im = q.val.2 * (r s j).im := by
        rw [hu]
        simp [Complex.mul_im]
      exact (not_lt_of_ge hq.2.1)
        (him.trans_lt (mul_neg_of_pos_of_neg hv (hs j)))
    · intro hs j
      by_contra! hj
      let z := r s j
      let v : ℝ := (‖z‖ + 1)⁻¹
      let u : ℂ := (v : ℂ) * z
      have hv : 0 < v := inv_pos.mpr (by positivity)
      have hn : ‖u‖ = v * ‖z‖ := by
        simp [u, Real.norm_eq_abs, abs_of_pos hv]
      have he : ‖u‖ + v = 1 := by
        calc
          ‖u‖ + v = v * (‖z‖ + 1) := by rw [hn]; ring
          _ = 1 := inv_mul_cancel₀ (by positivity : ‖z‖ + 1 ≠ 0)
      have huim : 0 ≤ u.im := by
        simpa [u, Complex.mul_im] using
          mul_nonneg hv.le (show 0 ≤ z.im from hj)
      have hk : (u, v) ∈ K := by
        refine ⟨⟨?_, hv.le, ?_⟩, huim, he⟩
        · change dist u 0 ≤ 1
          rw [dist_zero_right]
          linarith
        · linarith [norm_nonneg u]
      apply hs
      refine ⟨(s, ⟨(u, v), hk⟩), ?_, rfl⟩
      change F s u v = 0
      rw [hr]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  have hopen : IsOpen G := hcomp ▸ (hproj Z hZ).isOpen_compl
  have hcl : IsClopen G := ⟨by assumption, by assumption⟩
  have hne : G.Nonempty := ⟨s₀, fun j => h₀ _ (hroot s₀ j)⟩
  have hall : G = Set.univ := hcl.eq_univ hne
  intro s z hz
  have hs : s ∈ H := by rw [← hGH, hall]; exact Set.mem_univ _
  exact Set.mem_iInter.mp hs ⟨z, hz⟩

private theorem garding_cont_eval_complex {ι : Type} (q : MvPolynomial ι ℝ) :
    Continuous (fun w : ι → ℂ => MvPolynomial.eval₂Hom Complex.ofRealHom w q) := by
  induction q using MvPolynomial.induction_on
  · rename_i a
    simpa using (continuous_const : Continuous (fun _ : ι → ℂ => (a : ℂ)))
  · rename_i f g hf hg
    simp only [map_add]
    exact continuous_add.comp (hf.prodMk hg)
  · rename_i f i hf
    have hi : Continuous (fun w : ι → ℂ =>
        MvPolynomial.eval₂Hom Complex.ofRealHom w (MvPolynomial.X i)) := by
      simpa using (continuous_apply i : Continuous (fun w : ι → ℂ => w i))
    simp only [map_mul]
    exact continuous_mul.comp (hf.prodMk hi)

private theorem garding_cont_eval_real {ι : Type} (q : MvPolynomial ι ℝ) :
    Continuous (fun w : ι → ℝ => MvPolynomial.eval w q) := by
  induction q using MvPolynomial.induction_on
  · rename_i a
    simpa using (continuous_const : Continuous (fun _ : ι → ℝ => a))
  · rename_i f g hf hg
    simp only [map_add]
    exact continuous_add.comp (hf.prodMk hg)
  · rename_i f i hf
    have hi : Continuous (fun w : ι → ℝ => MvPolynomial.eval w (MvPolynomial.X i)) := by
      simpa using (continuous_apply i : Continuous (fun w : ι → ℝ => w i))
    simp only [map_mul]
    exact continuous_mul.comp (hf.prodMk hi)

private theorem garding_line_eval_aux {ι : Type} (q : MvPolynomial ι ℝ)
    (a b : ι → ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial q a b) =
      MvPolynomial.eval₂Hom Complex.ofRealHom
        (fun i => t * (a i : ℂ) - (b i : ℂ)) q := by
  let L : MvPolynomial ι ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (a i) * Polynomial.X - Polynomial.C (b i))
  let R : MvPolynomial ι ℝ →+* ℂ :=
    MvPolynomial.eval₂Hom Complex.ofRealHom (fun i => t * (a i : ℂ) - (b i : ℂ))
  change Polynomial.aeval t (L q) = R q
  have hX (i : ι) : Polynomial.aeval t (L (MvPolynomial.X i)) = R (MvPolynomial.X i) := by
    simp [L, R] <;> ring
  induction q using MvPolynomial.induction_on
  · simp [L, R]
  · rename_i f g hf hg
    simp only [map_add, hf, hg]
  · rename_i f i hf
    simp only [map_mul, hf, hX]

private theorem garding_aeval_star_aux (t : ℂ) (q : Polynomial ℝ) :
    Polynomial.aeval (star t) q = star (Polynomial.aeval t q) := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, star_add, hf, hg]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow]
    simp [Complex.star_def, mul_comm]

theorem garding_changeDirection_of_binary_factorization
    {ι S : Type} [TopologicalSpace S] [PreconnectedSpace S]
    (p : MvPolynomial ι ℝ) (e : ι → ℝ) (hp : IsHyperbolic p e)
    (y : S → ι → ℝ) (hy : Continuous y)
    (hn : ∀ s, MvPolynomial.eval (y s) p ≠ 0)
    (s₀ : S) (h₀ : y s₀ = e) (d : ℕ)
    (hsplit : ∀ (s : S) (b : ι → ℂ), ∃ r : Fin d → ℂ,
      ∀ (z : ℂ) (v : ℝ),
        MvPolynomial.eval₂Hom Complex.ofRealHom
          (fun i => z * (y s i : ℂ) + (v : ℂ) * b i) p =
          (MvPolynomial.eval (y s) p : ℂ) * ∏ j, (z - (v : ℂ) * r j)) :
    ∀ s, IsHyperbolic p (y s) := by
  classical
  let E (w : ι → ℂ) := MvPolynomial.eval₂Hom Complex.ofRealHom w p
  let c (s : S) : ℂ := (MvPolynomial.eval (y s) p : ℂ)
  have hE : Continuous E := garding_cont_eval_complex p
  have hc : Continuous c := Complex.continuous_ofReal.comp ((garding_cont_eval_real p).comp hy)
  have hc0 (s : S) : c s ≠ 0 := by simpa [c] using hn s
  have upper (x : ι → ℝ) (s : S) (t : ℂ) (ht : 0 < t.im) :
      Polynomial.aeval t (linePolynomial p (y s) x) ≠ 0 := by
    let B (a : ℝ) (i : ι) : ℂ := Complex.I * (a : ℂ) * (e i : ℂ) - (x i : ℂ)
    let F (a : ℝ) (q : S) (z : ℂ) (v : ℝ) :=
      E (fun i => z * (y q i : ℂ) + (v : ℂ) * B a i) / c q
    have hF (a : ℝ) :
        Continuous (fun q : S × (ℂ × ℝ) => F a q.1 q.2.1 q.2.2) := by
      let w (q : S × (ℂ × ℝ)) (i : ι) :=
        q.2.1 * (y q.1 i : ℂ) + (q.2.2 : ℂ) * B a i
      have hw : Continuous w := by
        apply continuous_pi
        intro i
        dsimp only [w]
        have hyi : Continuous (fun q : S × (ℂ × ℝ) => y q.1 i) :=
          ((continuous_apply i).comp hy).comp continuous_fst
        fun_prop
      have hnum : Continuous (fun q : S × (ℂ × ℝ) => E (w q)) := hE.comp hw
      have hden : Continuous (fun q : S × (ℂ × ℝ) => c q.1) := hc.comp continuous_fst
      change Continuous (fun q : S × (ℂ × ℝ) => E (w q) / c q.1)
      exact hnum.div hden (fun q => hc0 q.1)
    have hzero (a : ℝ) (q : S) (z : ℂ) (hz : F a q z 1 = 0) :
        E (fun i => z * (y q i : ℂ) + B a i) = 0 := by
      dsimp only [F] at hz
      simpa only [Complex.ofReal_one, one_mul, zero_mul] using
        (div_eq_iff (hc0 q)).mp hz
    have bound (a : ℝ) (ha : 0 < a) :
        ∀ q (z : ℂ), 0 < z.im → z.im ^ d ≤ ‖F a q z 1‖ := by
      refine garding_transport_aux (F a) (hF a) ?_ ?_ s₀ ?_
      · intro q
        obtain ⟨r, hr⟩ := hsplit q (B a)
        refine ⟨r, ?_⟩
        intro z v
        apply (div_eq_iff (hc0 q)).2
        exact (hr z v).trans (mul_comm _ _)
      · intro q z hz him
        have hzre : (z.re : ℂ) = z := by
          apply Complex.ext <;> simp [him]
        have heval : Polynomial.aeval (Complex.I * (a : ℂ))
            (linePolynomial p e (fun i => x i - z.re * y q i)) = 0 := by
          rw [garding_line_eval_aux]
          change E _ = 0
          refine (congrArg E ?_).trans (hzero a q z hz)
          funext i
          simp only [B, Complex.ofReal_sub, Complex.ofReal_mul, hzre]
          ring
        have him' := hp.2.2 _ _ heval
        exact ha.ne' (by simpa [Complex.mul_im] using him')
      · intro z hz
        have heval : Polynomial.aeval (z + Complex.I * (a : ℂ))
            (linePolynomial p e x) = 0 := by
          rw [garding_line_eval_aux]
          change E _ = 0
          refine (congrArg E ?_).trans (hzero a s₀ z hz)
          funext i
          dsimp only [B]
          rw [h₀]
          ring
        have him' := hp.2.2 _ _ heval
        simp [Complex.add_im, Complex.mul_im] at him'
        linarith
    have hwA : Continuous (fun a : ℝ => fun i : ι =>
        t * (y s i : ℂ) + ((1 : ℝ) : ℂ) * B a i) := by
      apply continuous_pi
      intro i
      dsimp only [B]
      fun_prop
    have hcA : Continuous (fun a : ℝ => F a s t 1) :=
      (hE.comp hwA).div (continuous_const : Continuous (fun _ : ℝ => c s)) (fun _ => hc0 s)
    have hcl : IsClosed {a : ℝ | t.im ^ d ≤ ‖F a s t 1‖} :=
      isClosed_le continuous_const hcA.norm
    have hmem : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact le_rfl
    have hsub : Set.Ioi (0 : ℝ) ⊆ {a : ℝ | t.im ^ d ≤ ‖F a s t 1‖} :=
      fun a ha => bound a ha s t ht
    have hlim : t.im ^ d ≤ ‖F 0 s t 1‖ := closure_minimal hsub hcl hmem
    intro hz
    rw [garding_line_eval_aux] at hz
    change E _ = 0 at hz
    have hval : F 0 s t 1 = 0 := by
      apply (div_eq_iff (hc0 s)).2
      simpa only [B, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul,
        zero_sub, one_mul, ← sub_eq_add_neg] using hz
    rw [hval, norm_zero] at hlim
    exact (not_lt_of_ge hlim) (pow_pos ht d)
  intro s
  refine ⟨hp.1, hn s, ?_⟩
  intro x t hz
  rcases lt_trichotomy t.im 0 with ht | ht | ht
  · exfalso
    apply upper x s (star t) (by simpa [Complex.star_def] using neg_pos.mpr ht)
    rw [garding_aeval_star_aux, hz, star_zero]
  · exact ht
  · exact (upper x s t ht hz).elim
```
