```lean
open MvPolynomial

private noncomputable abbrev twistEquation {m : ℕ} (a b : MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin (m + 1)) ℂ :=
  rename Fin.succ a * X 0 + rename Fin.succ b

private theorem twist_transfer {m : ℕ} (a b b' u v k d : MvPolynomial (Fin m) ℂ)
    (huv : u * v = 1 + a * k) (hb : b' = u * b + a * d)
    (hq : QuotientIsPolynomialRing (m + 1) (twistEquation a b)) :
    QuotientIsPolynomialRing (m + 1) (twistEquation a b') := by
  classical
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let r := rename (R := ℂ) (Fin.succ : Fin m → Fin (m + 1))
  let x : R := X 0
  let f : R := r a * x + r b
  let g : R := r a * x + r b'
  let s : R := r u * x - r d
  let t : R := r v * x + r k * r b + r v * r d
  have hr : r u * r v = 1 + r a * r k := by
    simpa only [map_mul, map_add, map_one] using congrArg r huv
  have hb' : r b' = r u * r b + r a * r d := by simp only [hb, map_add, map_mul]
  let S (w : R) : R →ₐ[ℂ] R := aeval (Fin.cases w (fun j => X j.succ))
  have sx (w : R) (i : Fin (m + 1)) :
      S w (X i) = (Fin.cases w (fun j => X j.succ) : Fin (m + 1) → R) i :=
    MvPolynomial.aeval_X _ _
  have s0 (w : R) : S w x = w := by simpa [x] using sx w 0
  have ss (w : R) (j : Fin m) : S w (X j.succ) = X j.succ := by
    simpa using sx w j.succ
  have fixed (w : R) (p : MvPolynomial (Fin m) ℂ) : S w (r p) = r p := by
    have he : (S w).comp r = r := by
      apply MvPolynomial.algHom_ext
      intro i
      change S w (rename Fin.succ (X i)) = rename Fin.succ (X i)
      simpa only [rename_X] using ss w i
    exact DFunLike.congr_fun he p
  let Q (h : R) := Ideal.Quotient.mkₐ ℂ (Ideal.span {h})
  have descend (h e w : R) (hd : h ∣ S w e) :
      ∃ l : (R ⧸ Ideal.span {e}) →ₐ[ℂ] (R ⧸ Ideal.span {h}),
        ∀ p : R, l (Q e p) = Q h (S w p) := by
    have hz : Q h (S w e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
    have kills (p : R) (hp : p ∈ Ideal.span {e}) : ((Q h).comp (S w)) p = 0 := by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hp
      change Q h (S w p) = 0
      rw [hc, map_mul, map_mul, hz, zero_mul]
    exact ⟨Ideal.Quotient.liftₐ _ _ kills, fun p =>
      DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp _ _ kills) p⟩
  have inverse (h e w y : R)
      (l : (R ⧸ Ideal.span {e}) →ₐ[ℂ] (R ⧸ Ideal.span {h}))
      (n : (R ⧸ Ideal.span {h}) →ₐ[ℂ] (R ⧸ Ideal.span {e}))
      (hl : ∀ p : R, l (Q e p) = Q h (S w p))
      (hn : ∀ p : R, n (Q h p) = Q e (S y p))
      (hc : h ∣ S w y - x) : l.comp n = AlgHom.id ℂ _ := by
    have he : (l.comp n).comp (Q h) = Q h := by
      apply MvPolynomial.algHom_ext
      intro i
      change l (n (Q h (X i))) = Q h (X i)
      rw [hn, hl]
      refine Fin.cases ?_ (fun j => ?_) i
      · change Q h (S w (S y x)) = Q h x
        rw [s0]
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hc)
      · simp only [ss]
    apply AlgHom.ext
    intro p
    obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span {h}) p
    exact DFunLike.congr_fun he b₀
  obtain ⟨l, hl⟩ := descend f g s ⟨r u, by
    simp only [g, f, map_add, map_mul, fixed, s0, s, hb']
    ring⟩
  obtain ⟨n, hn⟩ := descend g f t ⟨r v, by
    simp only [g, f, map_add, map_mul, fixed, s0, t, hb']
    linear_combination -(r b) * hr⟩
  have hln := inverse f g s t l n hl hn ⟨r k, by
    simp only [t, map_add, map_mul, fixed, s0, s, f]
    linear_combination x * hr⟩
  have hnl := inverse g f t s n l hn hl ⟨r k, by
    simp only [s, map_sub, map_mul, fixed, s0, t, g, hb']
    linear_combination (x + r d) * hr⟩
  obtain ⟨e⟩ := hq
  exact ⟨(AlgEquiv.ofAlgHom l n hln hnl).trans e⟩

private theorem twist_translate {n : ℕ} (f : MvPolynomial (Fin n) ℂ)
    (hc : IsCoordinate n f) (hq : QuotientIsPolynomialRing n f) (c : ℂ) :
    QuotientIsPolynomialRing n (f + C c) := by
  let R := MvPolynomial (Fin n) ℂ
  obtain ⟨φ, j, hj⟩ := hc
  let S (d : ℂ) : R →ₐ[ℂ] R := aeval (fun i => X i + C d)
  have sX (d : ℂ) (i : Fin n) : S d (X i) = X i + C d := aeval_X _ _
  have sC (d t : ℂ) : S d (C t) = C t := (S d).commutes t
  have inv (d e : ℂ) (h : d + e = 0) : (S d).comp (S e) = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    change S d (S e (X i)) = X i
    rw [sX, map_add, sX, sC, add_assoc, ← map_add, h, map_zero, add_zero]
  let τ := (φ.symm.trans (AlgEquiv.ofAlgHom (S c) (S (-c))
    (inv _ _ (by simp)) (inv _ _ (by simp)))).trans φ
  have hτ : τ f = f + C c := by
    change φ (S c (φ.symm f)) = f + C c
    rw [← hj, AlgEquiv.symm_apply_apply, sX, map_add, show φ (C c) = C c from φ.commutes c]
  let Q (d : R) := Ideal.Quotient.mkₐ ℂ (Ideal.span {d})
  have liftQ (d t : R) (σ : R ≃ₐ[ℂ] R) (hσ : σ d = t) :
      ∃ l : (R ⧸ Ideal.span {d}) →ₐ[ℂ] (R ⧸ Ideal.span {t}),
        ∀ p : R, l (Q d p) = Q t (σ p) := by
    have hz : Q t t = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t))
    have kills (p : R) (hp : p ∈ Ideal.span {d}) : ((Q t).comp σ.toAlgHom) p = 0 := by
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hp
      change Q t (σ p) = 0
      simp only [hs, map_mul, hσ, hz, zero_mul]
    exact ⟨Ideal.Quotient.liftₐ _ _ kills, fun p =>
      DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp _ _ kills) p⟩
  obtain ⟨l, hl⟩ := liftQ f (f + C c) τ hτ
  obtain ⟨n', hn⟩ := liftQ (f + C c) f τ.symm (by rw [← hτ, AlgEquiv.symm_apply_apply])
  have hln : l.comp n' = AlgHom.id ℂ _ := by
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span {f + C c}) x
    change l (n' (Q (f + C c) p)) = Q (f + C c) p
    rw [hn, hl, AlgEquiv.apply_symm_apply]
  have hnl : n'.comp l = AlgHom.id ℂ _ := by
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span {f}) x
    change n' (l (Q f p)) = Q f p
    rw [hl, hn, AlgEquiv.symm_apply_apply]
  obtain ⟨e⟩ := hq
  exact ⟨(AlgEquiv.ofAlgHom n' l hnl hln).trans e⟩

private theorem twist_critical_not_coordinate {n : ℕ} (g : MvPolynomial (Fin n) ℂ)
    (z : Fin n → ℂ) (hz : ∀ i, eval z (pderiv i g) = 0) : ¬ IsCoordinate n g := by
  classical
  rintro ⟨φ, j, hj⟩
  let R := MvPolynomial (Fin n) ℂ
  let D (p : R) : ℂ := eval z (φ (pderiv j (φ.symm p)))
  let J (p : R) : ℂ := ∑ i : Fin n, eval z (pderiv i p) * D (X i)
  have jx (i : Fin n) : J (X i) = D (X i) := by
    unfold J
    rw [Finset.sum_eq_single i]
    · simp [MvPolynomial.pderiv_X]
    · intro l _ hl
      simp [MvPolynomial.pderiv_X, hl, Ne.symm hl]
    · simp
  have dm (p q : R) : D (p * q) = eval z p * D q + eval z q * D p := by
    simp [D, Derivation.leibniz, smul_eq_mul]
  have jm (p q : R) : J (p * q) = eval z p * J q + eval z q * J p := by
    dsimp only [J]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have chain (p : R) : D p = J p := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : φ.symm (C c) = C c := φ.symm.commutes c
      simp [D, J, hc]
    | add p q hp hq =>
      have ha : D (p + q) = D p + D q := by simp only [D, map_add]
      rw [ha, hp, hq]
      simp only [J, map_add, add_mul, Finset.sum_add_distrib]
    | mul_X p i hp => rw [dm, jm, hp, jx]
  have hone : D g = 1 := by
    change eval z (φ (pderiv j (φ.symm g))) = 1
    rw [← hj, AlgEquiv.symm_apply_apply]
    simp [MvPolynomial.pderiv_X]
  have hzero : J g = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hz i, zero_mul]
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (hone.symm.trans ((chain g).trans hzero))

theorem unit_twist_span_counterexample {m t : ℕ} (a b : MvPolynomial (Fin m) ℂ)
    (hq : QuotientIsPolynomialRing (m + 1) (rename Fin.succ a * X 0 + rename Fin.succ b))
    (u v k : Fin t → MvPolynomial (Fin m) ℂ) (c : Fin t → ℂ)
    (huv : ∀ i, u i * v i = 1 + a * k i)
    (w : Fin m → ℂ) (ha : eval w a = 0) (α : ℂ)
    (hdb : ∀ j : Fin m,
      eval w (pderiv j (b + ∑ i, C (c i) * u i)) = α * eval w (pderiv j a)) :
    ¬ P := by
  classical
  intro hP
  let A := MvPolynomial (Fin m) ℂ
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let r := rename (R := ℂ) (Fin.succ : Fin m → Fin (m + 1))
  have rC (s : ℂ) : r (C s) = C s := r.commutes s
  have rX (i : Fin m) : r (X i) = X i.succ := by simp [r]
  have addUnit (p : A) (hp : QuotientIsPolynomialRing (m + 1) (twistEquation a p))
      (i : Fin t) :
      QuotientIsPolynomialRing (m + 1) (twistEquation a (p + C (c i) * u i)) := by
    have hv := twist_transfer a p (v i * p) (v i) (u i) (k i) 0
      ((mul_comm _ _).trans (huv i)) (by ring) hp
    have ht := twist_translate _ (hP _ (by omega) _ hv) hv (c i)
    have he : twistEquation a (v i * p + C (c i)) =
        twistEquation a (v i * p) + C (c i) := by
      change r a * X 0 + r (v i * p + C (c i)) = (r a * X 0 + r (v i * p)) + C (c i)
      rw [map_add, rC, add_assoc]
    rw [← he] at ht
    apply twist_transfer a (v i * p + C (c i)) _ (u i) (v i) (k i) (-(k i * p))
      (huv i) _ ht
    linear_combination -p * huv i
  have carry (s : Finset (Fin t)) :
      QuotientIsPolynomialRing (m + 1)
        (twistEquation a (b + ∑ i ∈ s, C (c i) * u i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, add_zero] using hq
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_left_comm b, add_comm (C (c i) * u i)]
      exact addUnit _ ih i
  let B := b + ∑ i, C (c i) * u i
  have hc : IsCoordinate (m + 1) (twistEquation a B) :=
    hP _ (by omega) _ (carry Finset.univ)
  let z : Fin (m + 1) → ℂ := Fin.cases (-α) w
  have e0 : eval z (X 0 : R) = -α := by simp [z]
  have ev (p : A) : eval z (r p) = eval w p := by
    induction p using MvPolynomial.induction_on with
    | C s => simp only [rC, eval_C]
    | add p q hp hq' => simp only [map_add, hp, hq']
    | mul_X p i hp => simp only [map_mul, rX, hp, eval_X, z, Fin.cases_succ]
  have der0 (p : A) : pderiv 0 (r p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C s => simp [rC]
    | add p q hp hq' => simp only [map_add, hp, hq', add_zero]
    | mul_X p i hp =>
      simp [rX, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, hp]
  have derS (i : Fin m) (p : A) : pderiv i.succ (r p) = r (pderiv i p) := by
    induction p using MvPolynomial.induction_on with
    | C s => simp [rC]
    | add p q hp hq' => simp only [map_add, hp, hq']
    | mul_X p j hp =>
      by_cases hj : j = i
      · subst j
        simp [rX, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, hp]
      · simp [rX, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, hp, hj, Ne.symm hj]
  have hdB (j : Fin m) : eval w (pderiv j B) = α * eval w (pderiv j a) := hdb j
  refine (twist_critical_not_coordinate _ z ?_) hc
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change eval z (pderiv 0 (r a * X 0 + r B)) = 0
    simp [Derivation.leibniz, smul_eq_mul, der0, ev, ha, MvPolynomial.pderiv_X]
  · change eval z (pderiv j.succ (r a * X 0 + r B)) = 0
    simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul, derS, ev,
      e0, ha, zero_mul, zero_add, hdB]
    ring
```
