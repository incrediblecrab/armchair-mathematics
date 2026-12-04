```lean
private theorem real_aeval_ofReal (f : Polynomial ℝ) (r : ℝ) :
    Polynomial.aeval (r : ℂ) f = ((f.eval r : ℝ) : ℂ) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, Polynomial.eval_add, Complex.ofReal_add, hf, hg]
  | monomial n a =>
    simp [Polynomial.aeval_def, Polynomial.eval₂_monomial, Polynomial.eval_monomial]

theorem hyperbolicityCone_threshold_iff {ι : Type}
    (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (hp : IsHyperbolic p e) (m : ℝ) :
    (∀ s : ℝ, x - s • e ∈ hyperbolicityCone p e ↔ s ≤ m) ↔
      (linePolynomial p e x).eval m = 0 ∧
        ∀ r : ℝ, (linePolynomial p e x).eval r = 0 → m ≤ r := by
  classical
  have shift (f : MvPolynomial ι ℝ) (s : ℝ) (z : ℂ) :
      Polynomial.aeval z (linePolynomial f e (x - s • e)) =
        Polynomial.aeval (z + (s : ℂ)) (linePolynomial f e x) := by
    induction f using MvPolynomial.induction_on
    · simp [linePolynomial]
    · rename_i f g hf hg
      simp only [linePolynomial, MvPolynomial.eval₂_add, map_add] at hf hg ⊢
      rw [hf, hg]
    · rename_i f i hf
      simp only [linePolynomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hf ⊢
      rw [hf]
      congr 1
      change (e i : ℂ) * z - ((x i : ℂ) - (s : ℂ) * (e i : ℂ)) =
        (e i : ℂ) * (z + (s : ℂ)) - (x i : ℂ)
      ring
  have cut (s : ℝ) :
      x - s • e ∈ hyperbolicityCone p e ↔
        ∀ r : ℝ, (linePolynomial p e x).eval r = 0 → s ≤ r := by
    constructor
    · intro h r hr
      have hz : Polynomial.aeval ((r : ℂ) - (s : ℂ))
          (linePolynomial p e (x - s • e)) = 0 := by
        rw [shift, sub_add_cancel, real_aeval_ofReal, hr, Complex.ofReal_zero]
      simpa only [Complex.sub_re, Complex.ofReal_re, sub_nonneg] using (h _ hz).2
    · intro h t ht
      rw [shift] at ht
      have ti : t.im = 0 := by simpa using hp.2.2 x _ ht
      have he : ((t.re + s : ℝ) : ℂ) = t + (s : ℂ) := by
        apply Complex.ext <;> simp [ti]
      have hz : (linePolynomial p e x).eval (t.re + s) = 0 := by
        apply Complex.ofReal_injective
        rw [← real_aeval_ofReal, he, ht, Complex.ofReal_zero]
      exact ⟨ti, by linarith [h _ hz]⟩
  constructor
  · intro hm
    have low := (cut m).1 ((hm m).2 le_rfl)
    refine ⟨?_, low⟩
    have hn : linePolynomial p e x ≠ 0 := by
      intro hzero
      have hi := hp.2.2 x Complex.I (by simp only [hzero, map_zero])
      simpa using hi
    let S := (linePolynomial p e x).roots.toFinset
    have hS (r : ℝ) : r ∈ S ↔ (linePolynomial p e x).eval r = 0 := by
      simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot]
    have hSn : S.Nonempty := by
      by_contra h
      have he : x - (m + 1) • e ∈ hyperbolicityCone p e :=
        (cut _).2 (fun r hr => (h ⟨r, (hS r).2 hr⟩).elim)
      linarith [(hm _).1 he]
    let r := S.min' hSn
    have hh : (linePolynomial p e x).eval r = 0 :=
      (hS r).1 (S.min'_mem hSn)
    have hr : r ≤ m :=
      (hm r).1 ((cut r).2 (fun u hu => S.min'_le u ((hS u).2 hu)))
    exact le_antisymm hr (low r hh) ▸ hh
  · rintro ⟨hm, hlo⟩ s
    rw [cut]
    exact ⟨fun h => h m hm, fun hs r hr => hs.trans (hlo r hr)⟩

private theorem axis_dvd_of_common_root {ι : Type}
    (p D : Polynomial (MvPolynomial ι ℝ)) (hp : Irreducible p)
    (hroot : ∀ x : ι → ℝ, ∃ t : ℝ,
      p.eval₂ (MvPolynomial.eval x) t = 0 ∧ D.eval₂ (MvPolynomial.eval x) t = 0) :
    p ∣ D := by
  classical
  let R := MvPolynomial ι ℝ
  let F := FractionRing R
  let f : R →+* F := algebraMap R F
  have hf : Function.Injective f := IsFractionRing.injective R F
  have hprim : p.IsPrimitive := by
    intro r hr
    obtain ⟨q, hq⟩ := hr
    rcases hp.isUnit_or_isUnit hq with hu | hu
    · simpa using hu.map (Polynomial.evalRingHom (0 : R))
    · have hr0 : r = 0 := by
        apply MvPolynomial.funext_set (fun _ : ι => Set.univ) (fun _ => Set.infinite_univ)
        intro x _
        obtain ⟨t, hpt, _⟩ := hroot x
        have hn : q.eval₂ (MvPolynomial.eval x) t ≠ 0 :=
          (hu.map (Polynomial.eval₂RingHom (MvPolynomial.eval x) t)).ne_zero
        rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hpt
        simpa only [map_zero] using (mul_eq_zero.mp hpt).resolve_right hn
      exact (hp.ne_zero (by simp [hq, hr0])).elim
  have hi : Irreducible (p.map f) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hp
  have clearDen (w : Polynomial F) :
      ∃ (a : R) (W : Polynomial R), a ≠ 0 ∧
        W.map f = Polynomial.C (f a) * w := by
    induction w using Polynomial.induction_on' with
    | add u v ih₁ ih₂ =>
      obtain ⟨a, U, ha, hU⟩ := ih₁
      obtain ⟨b, V, hb, hV⟩ := ih₂
      refine ⟨a * b, Polynomial.C b * U + Polynomial.C a * V, mul_ne_zero ha hb, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU, hV, map_mul]
      ring
    | monomial n c =>
      obtain ⟨v, hv⟩ := IsLocalization.surj (nonZeroDivisors R) c
      have hb : (v.2 : R) ≠ 0 := nonZeroDivisors.ne_zero v.2.property
      have hc : f v.1 = f (v.2 : R) * c := by
        simpa only [f, mul_comm] using hv.symm
      refine ⟨v.2, Polynomial.monomial n v.1, hb, ?_⟩
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, hc, map_mul]
      ring
  apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := F)
  change p.map f ∣ D.map f
  by_contra hn
  obtain ⟨u, v, huv⟩ := (hi.isRelPrime_iff_not_dvd.mpr hn).isCoprime
  obtain ⟨a, U, ha, hU⟩ := clearDen u
  obtain ⟨b, V, hb, hV⟩ := clearDen v
  have hgeneric :
      (Polynomial.C b * U * p + Polynomial.C a * V * D).map f =
        (Polynomial.C (a * b)).map f := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU, hV, map_mul]
    calc
      _ = Polynomial.C (f a) * Polynomial.C (f b) *
          (u * p.map f + v * D.map f) := by ring
      _ = _ := by rw [huv, mul_one]
  have hid : Polynomial.C b * U * p + Polynomial.C a * V * D =
      Polynomial.C (a * b) := by
    apply Polynomial.ext
    intro n
    apply hf
    simpa only [Polynomial.coeff_map] using
      congrArg (fun w : Polynomial F => w.coeff n) hgeneric
  have hab : a * b = (0 : R) := by
    apply MvPolynomial.funext_set (fun _ : ι => Set.univ) (fun _ => Set.infinite_univ)
    intro x _
    obtain ⟨t, hpt, hDt⟩ := hroot x
    simpa only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hpt, hDt, mul_zero, add_zero, map_zero] using
      congrArg (fun w : Polynomial R => w.eval₂ (MvPolynomial.eval x) t) hid.symm
  exact (mul_ne_zero ha hb) hab

noncomputable def axisForm {ι : Type} :
    Polynomial (MvPolynomial ι ℝ) →+* MvPolynomial (Option ι) ℝ :=
  Polynomial.eval₂RingHom (MvPolynomial.rename (R := ℝ) (some : ι → Option ι)).toRingHom
    (MvPolynomial.X none)

def axisDir {ι : Type} : Option ι → ℝ := fun j => j.elim 1 (fun _ => 0)

private theorem axisForm_slice {ι : Type} (p : Polynomial (MvPolynomial ι ℝ)) (y : ι → ℝ) :
    linePolynomial (axisForm p) axisDir (fun j => j.elim 0 (fun i => -y i)) =
      p.map (MvPolynomial.eval y) := by
  let L : MvPolynomial (Option ι) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun j => Polynomial.C (axisDir j) * Polynomial.X -
        Polynomial.C (j.elim 0 (fun i => -y i)))
  change L (axisForm p) = _
  have hx : L (MvPolynomial.X none) = Polynomial.X := by simp [L, axisDir, Option.elim]
  have hc (a : MvPolynomial ι ℝ) :
      L (MvPolynomial.rename some a) = Polynomial.C (MvPolynomial.eval y a) := by
    induction a using MvPolynomial.induction_on
    · simp [L]
    · rename_i a b ha hb
      simp only [map_add, ha, hb]
    · rename_i a i ha
      simp only [map_mul, ha, MvPolynomial.rename_X, MvPolynomial.eval_X]
      simp [L, axisDir, Option.elim]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a =>
    have hC : axisForm (Polynomial.C a) = MvPolynomial.rename some a := by simp [axisForm]
    have hX : axisForm (Polynomial.X : Polynomial (MvPolynomial ι ℝ)) =
        MvPolynomial.X none := by simp [axisForm]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, hC, hX, hc, hx]

theorem irreducible_axisForm_dvd_of_cone_eq {ι : Type}
    (p D : Polynomial (MvPolynomial ι ℝ)) (hi : Irreducible p) (hm : p.Monic)
    (hd : p.natDegree ≠ 0) (hp : IsHyperbolic (axisForm p) axisDir)
    (hD : IsHyperbolic (axisForm D) axisDir)
    (heq : hyperbolicityCone (axisForm p) axisDir = hyperbolicityCone (axisForm D) axisDir) :
    p ∣ D := by
  classical
  apply axis_dvd_of_common_root p D hi
  intro y
  let b : Option ι → ℝ := fun j => j.elim 0 (fun i => -y i)
  let f := p.map (MvPolynomial.eval y)
  let g := f.map (algebraMap ℝ ℂ)
  have hpf : linePolynomial (axisForm p) axisDir b = f := axisForm_slice p y
  have hdeg : g.natDegree ≠ 0 := by
    dsimp only [g, f]
    rwa [(hm.map (MvPolynomial.eval y)).natDegree_map, hm.natDegree_map]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, g.IsRoot z := by
    first
    | exact IsAlgClosed.exists_root g hdeg
    | exact IsAlgClosed.exists_root g (Nat.pos_of_ne_zero hdeg)
    | exact IsAlgClosed.exists_root g
        (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)).ne'
  have hz' : Polynomial.aeval z f = 0 := by
    simpa only [g, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hz
  have him := hp.2.2 b z (by rwa [hpf])
  have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
  have hr : f.eval z.re = 0 := by
    apply Complex.ofReal_injective
    rw [← real_aeval_ofReal, he, hz', Complex.ofReal_zero]
  let S := f.roots.toFinset
  have hn : f ≠ 0 := (hm.map (MvPolynomial.eval y)).ne_zero
  have hS (r : ℝ) : r ∈ S ↔ f.eval r = 0 := by
    simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot]
  have hSn : S.Nonempty := ⟨z.re, (hS _).2 hr⟩
  let m := S.min' hSn
  have hmf : f.eval m = 0 := (hS _).1 (S.min'_mem hSn)
  have hcut := (hyperbolicityCone_threshold_iff _ _ b hp m).2 (by
    rw [hpf]
    exact ⟨hmf, fun r h => S.min'_le r ((hS r).2 h)⟩)
  rw [heq] at hcut
  have hmD := ((hyperbolicityCone_threshold_iff _ _ b hD m).1 hcut).1
  change (linePolynomial (axisForm D) axisDir (fun j => j.elim 0 (fun i => -y i))).eval m = 0 at hmD
  rw [axisForm_slice, Polynomial.eval_map] at hmD
  exact ⟨m, by simpa only [f, Polynomial.eval_map] using hmf, hmD⟩
```
