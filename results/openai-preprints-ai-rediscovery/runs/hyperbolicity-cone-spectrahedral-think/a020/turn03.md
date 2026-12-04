```lean
namespace MarkedGluing

open scoped Kronecker

noncomputable def marked {ι : Type} (a b : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some b + MvPolynomial.X none * MvPolynomial.rename some a

def marker (ι : Type) : Option ι → ℝ
  | none => 1
  | some _ => 0

private theorem shift {ι : Type} (p : MvPolynomial ι ℝ)
    (e y : ι → ℝ) (r : ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e (y + r • e)) =
      Polynomial.aeval (t - (r : ℂ)) (linePolynomial p e y) := by
  let F (v : ι → ℝ) (z : ℂ) : MvPolynomial ι ℝ →+* ℂ :=
    (Polynomial.aeval z : Polynomial ℝ →ₐ[ℝ] ℂ).toRingHom.comp
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (v i)))
  change F (y + r • e) t p = F y (t - (r : ℂ)) p
  have hX (i : ι) : F (y + r • e) t (MvPolynomial.X i) =
      F y (t - (r : ℂ)) (MvPolynomial.X i) := by
    simp [F, smul_eq_mul] <;> push_cast <;> ring
  induction p using MvPolynomial.induction_on
  · simp [F]
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p i hp
    simp only [map_mul, hp, hX]

private theorem profile {ι n : Type} [Fintype n]
    (p : MvPolynomial ι ℝ) (e x m : ι → ℝ) (hp : IsHyperbolic p e)
    (L : (ι → ℝ) →ₗ[ℝ] Matrix n n ℝ)
    (hL : ∀ y, y ∈ hyperbolicityCone p e ↔ (L y).PosSemidef)
    (hA : (L m).PosSemidef) (hA0 : L m ≠ 0) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Antitone f ∧ (∀ u : ℝ, ∃ s, u < f s) ∧
      (∀ s : ℝ, IsGreatest
        {u : ℝ | Polynomial.aeval (-(u : ℂ)) (linePolynomial p e (x + s • m)) = 0}
        (f s)) ∧
      ∀ s R : ℝ, f s ≤ R ↔ (L (x + s • m + R • e)).PosSemidef := by
  classical
  let q (y : ι → ℝ) := (linePolynomial p e y).map (algebraMap ℝ ℂ)
  have ev (y : ι → ℝ) (t : ℂ) :
      (q y).eval t = Polynomial.aeval t (linePolynomial p e y) := by
    simp only [q, Polynomial.eval_map, Polynomial.aeval_def]
  have qne (y : ι → ℝ) : q y ≠ 0 := by
    intro hz
    have h : Polynomial.aeval Complex.I (linePolynomial p e y) = 0 := by
      rw [← ev, hz, Polynomial.eval_zero]
    simpa using hp.2.2 y Complex.I h
  let T (y : ι → ℝ) : Finset ℝ := (q y).roots.toFinset.image (fun t => -t.re)
  have mem (y : ι → ℝ) (u : ℝ) :
      u ∈ T y ↔ Polynomial.aeval (-(u : ℂ)) (linePolynomial p e y) = 0 := by
    simp only [T, Finset.mem_image, Multiset.mem_toFinset, Polynomial.mem_roots (qne y),
      Polynomial.IsRoot, ev]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hi := hp.2.2 y t ht
      have he : -((-t.re : ℝ) : ℂ) = t := by
        apply Complex.ext <;> simp [hi]
      rwa [he]
    · intro h
      exact ⟨_, h, by simp⟩
  have epi (y : ι → ℝ) (r : ℝ) :
      (∀ u ∈ T y, u ≤ r) ↔ (L (y + r • e)).PosSemidef := by
    rw [← hL]
    constructor
    · intro h t ht
      rw [shift] at ht
      have hi : t.im = 0 := by simpa using hp.2.2 y (t - (r : ℂ)) ht
      refine ⟨hi, ?_⟩
      have he : -((r - t.re : ℝ) : ℂ) = t - (r : ℂ) := by
        apply Complex.ext <;> simp [hi] <;> ring
      have hu := h (r - t.re) ((mem y _).2 (by rw [he]; exact ht))
      linarith
    · intro h u hu
      have ht : Polynomial.aeval ((r : ℂ) - (u : ℂ))
          (linePolynomial p e (y + r • e)) = 0 := by
        rw [shift, show (r : ℂ) - (u : ℂ) - r = -(u : ℂ) by ring]
        exact (mem y u).1 hu
      simpa [sub_nonneg] using (h _ ht).2
  have absorb (y : ι → ℝ) : ∃ r : ℝ, (L (y + r • e)).PosSemidef := by
    by_cases h : (T y).Nonempty
    · exact ⟨(T y).max' h, (epi y _).1 fun u hu => Finset.le_max' _ _ hu⟩
    · exact ⟨0, (epi y _).1 fun u hu => (h ⟨u, hu⟩).elim⟩
  obtain ⟨w, hw⟩ := glueQ_exists_pos hA hA0
  have hno : ¬ (L (-m)).PosSemidef := by
    intro h
    have hh := h.dotProduct_mulVec_nonneg w
    rw [← glueQ_eq, show L (-m) = (-1 : ℝ) • L m by simp, glueQ_smul] at hh
    linarith
  have tn (y : ι → ℝ) : (T y).Nonempty := by
    by_contra h
    obtain ⟨r, hr⟩ := absorb (-m - y)
    have hs := (epi y (-r)).1 (fun u hu => (h ⟨u, hu⟩).elim)
    apply hno
    have he : -m - y + r • e + (y + (-r) • e) = -m := by rw [neg_smul]; abel
    rw [← he, map_add]
    exact hr.add hs
  let f (s : ℝ) : ℝ := (T (x + s • m)).max' (tn _)
  have bound (s R : ℝ) : f s ≤ R ↔ (L (x + s • m + R • e)).PosSemidef := by
    rw [← epi]
    constructor
    · exact fun h u hu => (Finset.le_max' _ _ hu).trans h
    · exact fun h => h _ (Finset.max'_mem _ _)
  have step {y v : ι → ℝ} (hy : (L y).PosSemidef) (hv : (L v).PosSemidef)
      {t : ℝ} (ht : 0 ≤ t) : (L (y + t • v)).PosSemidef := by
    rw [map_add, map_smul]
    exact hy.add (hv.smul ht)
  have anti : Antitone f := by
    intro i j hij
    apply (bound j (f i)).2
    rw [show x + j • m + f i • e = (x + i • m + f i • e) + (j-i) • m by module]
    exact step ((bound i _).1 le_rfl) hA (sub_nonneg.mpr hij)
  obtain ⟨k, hk⟩ := absorb (-m)
  have back (i j : ℝ) (hij : i ≤ j) : f i ≤ f j + (j-i)*k := by
    apply (bound i _).2
    rw [show x + i • m + (f j + (j-i)*k) • e =
      (x + j • m + f j • e) + (j-i) • (-m + k • e) by module]
    exact step ((bound j _).1 le_rfl) hk (sub_nonneg.mpr hij)
  have dl (i j : ℝ) (hij : i ≤ j) : dist (f i) (f j) ≤ |k| * dist i j := by
    simp only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (anti hij)),
      abs_of_nonpos (sub_nonpos.mpr hij)]
    linarith only [back i j hij,
      mul_le_mul_of_nonneg_left (le_abs_self k) (sub_nonneg.mpr hij)]
  have lip : LipschitzWith ⟨|k|, abs_nonneg k⟩ f := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro i j
    rcases le_total i j with hij | hji
    · exact dl i j hij
    · rw [dist_comm (f i) (f j), dist_comm i j]
      exact dl j i hji
  refine ⟨f, lip.continuous, anti, ?_, ?_, bound⟩
  · intro R
    let s := -(glueQ (L (x + R • e)) w + 1) / glueQ (L m) w
    refine ⟨s, lt_of_not_ge fun h => ?_⟩
    have hh := ((bound s R).1 h).dotProduct_mulVec_nonneg w
    rw [← glueQ_eq, add_right_comm x (s • m) (R • e), map_add, map_smul,
      glueQ_add, glueQ_smul] at hh
    have he : s * glueQ (L m) w = -(glueQ (L (x + R • e)) w + 1) :=
      div_mul_cancel₀ _ hw.ne'
    linarith only [hh, he]
  · intro s
    exact ⟨(mem _ _).1 (Finset.max'_mem _ _), fun u hu => Finset.le_max' _ _ ((mem _ u).2 hu)⟩

private theorem crossing
    (a b c d f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfanti : Antitone f) (hganti : Antitone g)
    (hfup : ∀ u : ℝ, ∃ s, u < f s) (hgup : ∀ u : ℝ, ∃ t, u < g t)
    (hF : ∀ s : ℝ, IsGreatest {u : ℝ | b u + s * a u = 0} (f s))
    (hG : ∀ t : ℝ, IsGreatest {u : ℝ | d u + t * c u = 0} (g t))
    (z : ℝ) :
    ∃ s : ℝ,
      IsGreatest {u : ℝ | z * a u * c u + b u * c u + a u * d u = 0} (f s) ∧
      ∀ R : ℝ, f s ≤ R ↔ ∃ l r : ℝ, l + r = z ∧ f l ≤ R ∧ g r ≤ R := by
  have hit_left (F : ℝ → ℝ) (hcont : Continuous F) (hanti : Antitone F)
      (hup : ∀ u : ℝ, ∃ q, u < F q) {s u : ℝ} (hu : F s < u) :
      ∃ q : ℝ, q < s ∧ F q = u := by
    obtain ⟨l, hl⟩ := hup u
    have hls : l < s := lt_of_not_ge fun h => (hu.trans hl).not_ge (hanti h)
    have hc : Continuous (fun q => -(F q)) := hcont.neg
    obtain ⟨q, hq, he⟩ := intermediate_value_Icc hls.le hc.continuousOn
      (show -u ∈ Set.Icc (-(F l)) (-(F s)) from ⟨neg_le_neg hl.le, neg_le_neg hu.le⟩)
    change -(F q) = -u at he
    have heq : F q = u := by linarith only [he]
    refine ⟨q, lt_of_le_of_ne hq.2 ?_, heq⟩
    rintro rfl
    exact hu.ne heq
  obtain ⟨l, hl⟩ := hfup (g z)
  obtain ⟨r, hr⟩ := hgup (f 0)
  let L : ℝ := min 0 l
  let U : ℝ := max 0 (z - r)
  have hL : L ≤ 0 := min_le_left _ _
  have hLl : L ≤ l := min_le_right _ _
  have hU : 0 ≤ U := le_max_left _ _
  have hUr : z - r ≤ U := le_max_right _ _
  let k : ℝ → ℝ := fun s => g (z - s) - f s
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hkL : k L ≤ 0 :=
    sub_nonpos.mpr (((hganti (show z ≤ z - L by linarith)).trans hl.le).trans (hfanti hLl))
  have hkU : 0 ≤ k U :=
    sub_nonneg.mpr (((hfanti hU).trans hr.le).trans (hganti (show z - U ≤ r by linarith)))
  obtain ⟨s, _, hks⟩ := intermediate_value_Icc (hL.trans hU) hk.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (k L) (k U) from ⟨hkL, hkU⟩)
  change g (z - s) - f s = 0 at hks
  have he : f s = g (z - s) := (sub_eq_zero.mp hks).symm
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · have hb : b (f s) + s * a (f s) = 0 := (hF s).1
    have hd : d (f s) + (z - s) * c (f s) = 0 := by
      rw [he]
      exact (hG (z - s)).1
    change z * a (f s) * c (f s) + b (f s) * c (f s) + a (f s) * d (f s) = 0
    linear_combination c (f s) * hb + a (f s) * hd
  · intro u hu
    change z * a u * c u + b u * c u + a u * d u = 0 at hu
    by_contra! h
    have h' : g (z - s) < u := he ▸ h
    obtain ⟨i, hi, hfi⟩ := hit_left f hf hfanti hfup h
    obtain ⟨j, hj, hgj⟩ := hit_left g hg hganti hgup h'
    have hb : b u + i * a u = 0 := by rw [← hfi]; exact (hF i).1
    have hd : d u + j * c u = 0 := by rw [← hgj]; exact (hG j).1
    have ha : a u ≠ 0 := by
      intro hz
      have hh : b u + s * a u = 0 := by simpa [hz] using hb
      exact h.not_ge ((hF s).2 hh)
    have hc : c u ≠ 0 := by
      intro hz
      have hh : d u + (z - s) * c u = 0 := by simpa [hz] using hd
      exact h'.not_ge ((hG (z - s)).2 hh)
    have hp : (z - i - j) * (a u * c u) = 0 := by
      linear_combination hu - c u * hb - a u * hd
    exact (mul_ne_zero (show z - i - j ≠ 0 by linarith only [hi, hj])
      (mul_ne_zero ha hc)) hp
  · intro R
    constructor
    · intro h
      exact ⟨s, z - s, by ring, h, he.ge.trans h⟩
    · rintro ⟨i, j, hij, hi, hj⟩
      by_cases his : i ≤ s
      · exact (hfanti his).trans hi
      · have hjs : j ≤ z - s := by linarith only [hij, lt_of_not_ge his]
        exact he.le.trans ((hganti hjs).trans hj)

private theorem realLine {ι : Type} (p : MvPolynomial ι ℝ) (e y : ι → ℝ) (t : ℝ) :
    Polynomial.aeval (t : ℂ) (linePolynomial p e y) =
      ((MvPolynomial.eval (fun i => e i * t - y i) p : ℝ) : ℂ) := by
  let F : MvPolynomial ι ℝ →+* ℂ :=
    (Polynomial.aeval (t : ℂ) : Polynomial ℝ →ₐ[ℝ] ℂ).toRingHom.comp
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (y i)))
  let G := Complex.ofRealHom.comp (MvPolynomial.eval (fun i => e i * t - y i))
  change F p = G p
  have hX (i : ι) : F (MvPolynomial.X i) = G (MvPolynomial.X i) := by
    simp [F, G] <;> push_cast <;> ring
  induction p using MvPolynomial.induction_on
  · simp [F, G]
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p i hp
    simp only [map_mul, hp, hX]

private theorem test {ι : Type} (a b : MvPolynomial ι ℝ)
    (e y : ι → ℝ) (s u : ℝ) :
    Polynomial.aeval (-(u : ℂ))
      (linePolynomial (marked a b) (pairSection e) (pairSection y + s • marker ι)) = 0 ↔
    MvPolynomial.eval (fun i => e i * (-u) - y i) b +
      s * (-(MvPolynomial.eval (fun i => e i * (-u) - y i) a)) = 0 := by
  rw [← Complex.ofReal_neg, realLine, Complex.ofReal_eq_zero]
  have ren (v : Option ι → ℝ) (p : MvPolynomial ι ℝ) :
      MvPolynomial.eval v (MvPolynomial.rename some p) = MvPolynomial.eval (v ∘ some) p := by
    change MvPolynomial.eval₂ (RingHom.id ℝ) v (MvPolynomial.rename some p) = _
    simp only [MvPolynomial.eval₂_rename] <;> rfl
  simp [marked, ren, Function.comp_def, pairSection, marker, smul_eq_mul, neg_mul, mul_neg]

theorem pencil_exact {ι n m : Type} [Fintype n] [Fintype m]
    (a b c d : MvPolynomial ι ℝ) (e : ι → ℝ)
    (hp : IsHyperbolic (marked a b) (pairSection e))
    (hq : IsHyperbolic (marked c d) (pairSection e))
    (hreal : ∀ (x : Option ι → ℝ) (t : ℂ),
      Polynomial.aeval t (linePolynomial (marked (a*c) (b*c+a*d)) (pairSection e) x) = 0 →
        t.im = 0)
    (L : (Option ι → ℝ) →ₗ[ℝ] Matrix n n ℝ)
    (M : (Option ι → ℝ) →ₗ[ℝ] Matrix m m ℝ)
    (hL : ∀ y, y ∈ hyperbolicityCone (marked a b) (pairSection e) ↔ (L y).PosSemidef)
    (hM : ∀ y, y ∈ hyperbolicityCone (marked c d) (pairSection e) ↔ (M y).PosSemidef)
    (hsL : ∀ y, (L y).IsSymm) (hsM : ∀ y, (M y).IsSymm)
    (hA : (L (marker ι)).PosSemidef) (hnA : L (marker ι) ≠ 0)
    (hC : (M (marker ι)).PosSemidef) (hnC : M (marker ι) ≠ 0)
    (x : Option ι → ℝ) :
    x ∈ hyperbolicityCone (marked (a*c) (b*c+a*d)) (pairSection e) ↔
      ((L (pairSection (x ∘ some)) ⊗ₖ M (marker ι)) +
       (L (marker ι) ⊗ₖ M (pairSection (x ∘ some))) +
       x none • (L (marker ι) ⊗ₖ M (marker ι))).PosSemidef := by
  let y := x ∘ some
  let E (u : ℝ) := MvPolynomial.eval (fun i => e i * (-u) - y i)
  have hpoint : pairSection y + x none • marker ι = x := by
    funext j
    cases j <;> simp [pairSection, marker, y, Function.comp_def]
  obtain ⟨f, hf, hfa, hfu, hF, bf⟩ :=
    profile _ _ (pairSection y) _ hp L hL hA hnA
  obtain ⟨g, hg, hga, hgu, hG, bg⟩ :=
    profile _ _ (pairSection y) _ hq M hM hC hnC
  simp only [test] at hF hG
  obtain ⟨s, hgr, hsplit⟩ := crossing
    (fun u => -(E u a)) (fun u => E u b) (fun u => -(E u c)) (fun u => E u d)
    f g hf hg hfa hga hfu hgu hF hG (x none)
  have root (u : ℝ) :
      Polynomial.aeval (-(u : ℂ))
        (linePolynomial (marked (a*c) (b*c+a*d)) (pairSection e) x) = 0 ↔
      x none * (-(E u a)) * (-(E u c)) + E u b * (-(E u c)) + (-(E u a)) * E u d = 0 := by
    have hh := test (a*c) (b*c+a*d) e y (x none) u
    rw [hpoint] at hh
    rw [hh]
    change E u (b*c+a*d) + x none * (-(E u (a*c))) = 0 ↔ _
    simp only [map_add, map_mul]
    constructor <;> intro h <;> linear_combination -h
  have cut : x ∈ hyperbolicityCone (marked (a*c) (b*c+a*d)) (pairSection e) ↔ f s ≤ 0 := by
    constructor
    · intro hx
      have h := (hx (-(f s : ℂ)) ((root _).2 hgr.1)).2
      simpa using h
    · intro h t ht
      have hi := hreal x t ht
      refine ⟨hi, ?_⟩
      have he : -((-t.re : ℝ) : ℂ) = t := by apply Complex.ext <;> simp [hi]
      have hu : -t.re ≤ f s := hgr.2 ((root _).1 (by rwa [he]))
      linarith
  rw [cut, hsplit 0, marked_kronecker_psd_iff _ _ _ _ _ (hsL _) (hsM _) hA hC hnA hnC]
  simp only [bf, bg, zero_smul, add_zero, map_add, map_smul, y]

end MarkedGluing
```
