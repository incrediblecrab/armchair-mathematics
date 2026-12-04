```lean
namespace SixfoldAffine

open MvPolynomial

set_option maxHeartbeats 1500000

private abbrev Plane (R : Type) [CommRing R] := MvPolynomial (Fin 2) R

private noncomputable def dir {R : Type} [CommRing R] (i j : R) (p : Plane R) :
    Plane R := C i * pderiv 0 p + C j * pderiv 1 p

section
variable {R : Type} [CommRing R]

private theorem dC (i j k : R) : dir i j (C k) = 0 := by simp [dir]
private theorem dX₀ (i j : R) : dir i j (X 0) = C i := by simp [dir, pderiv_X]
private theorem dX₁ (i j : R) : dir i j (X 1) = C j := by simp [dir, pderiv_X]
private theorem dadd (i j : R) (p q : Plane R) :
    dir i j (p + q) = dir i j p + dir i j q := by simp [dir]; ring
private theorem dsub (i j : R) (p q : Plane R) :
    dir i j (p - q) = dir i j p - dir i j q := by simp [dir]; ring
private theorem dmul (i j : R) (p q : Plane R) :
    dir i j (p * q) = dir i j p * q + p * dir i j q := by
  simp only [dir, Derivation.leibniz, smul_eq_mul]
  ring
private theorem dscale (i j k : R) (q : Plane R) :
    dir i j (C k * q) = C k * dir i j q := by rw [dmul, dC, zero_mul, zero_add]
private theorem dsq (i j : R) (q : Plane R) :
    dir i j (q ^ 2) = dir i j q * q + q * dir i j q := by rw [pow_two, dmul]
private theorem dcomm (i j k l : R) (q : Plane R) :
    dir i j (dir k l q) = dir k l (dir i j q) := by
  simp only [dir, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
  rw [pderiv_comm (1 : Fin 2) (0 : Fin 2) q]
  ring

private theorem constant_factor [IsDomain R] {f : Plane R} {c : R}
    (hc : c ≠ 0) (hd : f ∣ C c) : f = C (eval (0 : Fin 2 → R) f) := by
  classical
  obtain ⟨g, hg⟩ := hd
  let L : Plane R →ₐ[R] Polynomial (Plane R) :=
    aeval fun i => Polynomial.C (X i) * Polynomial.X
  have lC (z : R) : L (C z) = Polynomial.C (C z) := L.commutes z
  have lX (i : Fin 2) : L (X i) = Polynomial.C (X i) * Polynomial.X :=
    aeval_X _ _
  have he := congrArg L hg
  rw [lC, map_mul] at he
  have hn : L f * L g ≠ 0 := by rw [← he]; simp [hc]
  have hf : L f ≠ 0 := by intro h; simp [h] at hn
  have hg' : L g ≠ 0 := by intro h; simp [h] at hn
  have hdeg := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hf hg'] at hdeg
  have hconst := Polynomial.eq_C_of_natDegree_eq_zero
    (show (L f).natDegree = 0 by omega)
  have ev (p : Plane R) :
      (L p).eval 1 = p ∧ (L p).eval 0 = C (eval (0 : Fin 2 → R) p) := by
    induction p using MvPolynomial.induction_on with
    | C z => simp [lC]
    | add p q hp hq => simp [hp.1, hp.2, hq.1, hq.2]
    | mul_X p i hp => simp [lX, hp.1, hp.2]
  have h : (L f).eval 1 = (L f).eval 0 := by rw [hconst]; simp
  simpa only [(ev f).1, (ev f).2] using h

private theorem affine_obstruction [IsDomain R] {a b r c l m : R}
    (ha : Prime a) (hab : ¬ a ∣ b) (T p q : Plane R)
    (hT : T = C c + (C l * X 0 + C m * X 1))
    (hF : C a * p + C b * q = T + C r * T ^ 2)
    (hgen : ∀ i : Fin 2, ∃ G : MvPolynomial (Fin 3) R, aeval ![T,p,q] G = X i)
    (h₁ : ∃ e f : R, a = l * e + m * f)
    (h₂ : ∃ g h : R, b = l * g + m * h) :
    ∃ u v : R, 2 * r = a * u + b * v := by
  classical
  obtain ⟨e, f, he⟩ := h₁
  obtain ⟨g, h, hh⟩ := h₂
  have hb : b ≠ 0 := by rintro rfl; exact hab (dvd_zero _)
  have dt (i j : R) : dir i j T = C (l * i + m * j) := by
    simp only [hT, dadd, dC, dscale, dX₀, dX₁, zero_add, map_add, map_mul]
  have dt₀ : dir m (-l) T = 0 := by
    rw [dt, show l * m + m * (-l) = 0 by ring, map_zero]
  have dt₁ : dir e f T = C a := (dt e f).trans (congrArg C he.symm)
  obtain ⟨i, k, hk, hi⟩ :
      ∃ (i : Fin 2) (k : R), k ≠ 0 ∧ dir m (-l) (X i) = C k := by
    by_cases hm : m = 0
    · refine ⟨1, -l, neg_ne_zero.mpr ?_, dX₁ _ _⟩
      intro hl
      exact ha.ne_zero (by simp [he, hl, hm])
    · exact ⟨0, m, hm, dX₀ _ _⟩
  let y : Fin 3 → Plane R := ![T,p,q]
  obtain ⟨G, hG⟩ := hgen i
  have hG' : aeval y G = X i := hG
  have propagate (E : Plane R) (n : R)
      (hp : E ∣ C n * dir m (-l) p) (hq : E ∣ C n * dir m (-l) q) :
      E ∣ C (n * k) := by
    have hy (j : Fin 3) : E ∣ C n * dir m (-l) (y j) := by
      fin_cases j
      · change E ∣ C n * dir m (-l) T
        rw [dt₀, mul_zero]; exact dvd_zero _
      · exact hp
      · exact hq
    have step (z : MvPolynomial (Fin 3) R) : E ∣ C n * dir m (-l) (aeval y z) := by
      induction z using MvPolynomial.induction_on with
      | C t =>
        have hc : aeval y (C t) = C t := (aeval y).commutes t
        rw [hc, dC, mul_zero]; exact dvd_zero _
      | add u v hu hv =>
        rw [map_add, dadd, mul_add]
        exact dvd_add hu hv
      | mul_X u j hu =>
        rw [map_mul, aeval_X, dmul]
        calc
          E ∣ (C n * dir m (-l) (aeval y u)) * y j +
              (C n * dir m (-l) (y j)) * aeval y u :=
            dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left (hy j) _)
          _ = _ := by ring
    calc
      E ∣ C n * dir m (-l) (aeval y G) := step G
      _ = C (n * k) := by rw [hG', hi, map_mul]
  have rel : C a * dir m (-l) p + C b * dir m (-l) q = 0 := by
    calc
      _ = dir m (-l) (C a * p + C b * q) := by rw [dadd, dscale, dscale]
      _ = dir m (-l) (T + C r * T ^ 2) := congrArg _ hF
      _ = 0 := by rw [dadd, dscale, dsq, dt₀]; simp
  have hp : dir m (-l) p ∣ C (b * k) := by
    refine propagate _ b ⟨C b, mul_comm _ _⟩ ⟨-C a, ?_⟩
    linear_combination rel
  have hq : dir m (-l) q ∣ C (a * k) := by
    refine propagate _ a ⟨-C b, ?_⟩ ⟨C a, mul_comm _ _⟩
    linear_combination rel
  have mix (z : Plane R) :
      C b * dir e f z - C a * dir g h z = C (e * h - f * g) * dir m (-l) z := by
    rw [he, hh]
    simp only [dir, map_add, map_sub, map_mul, map_neg]
    ring
  let J (z : Plane R) := eval (0 : Fin 2 → R) (dir e f (dir e f z))
  have strip {z : R} (hz : a ∣ b * z) : a ∣ z := (ha.dvd_or_dvd hz).resolve_left hab
  have square_dvd (z : Plane R)
      (hz : dir m (-l) z = C (eval (0 : Fin 2 → R) (dir m (-l) z))) : a ^ 2 ∣ J z := by
    let H (i j k l : R) := eval (0 : Fin 2 → R) (dir i j (dir k l z))
    have eqn (i j : R) : b * H i j e f = a * H i j g h := by
      have hz' : dir i j (dir m (-l) z) = 0 :=
        (congrArg (dir i j) hz).trans (dC i j _)
      have hd := congrArg (dir i j) (mix z)
      simp only [dsub, dscale, hz', mul_zero, sub_eq_zero] at hd
      simpa only [H, map_mul, eval_C] using congrArg (eval (0 : Fin 2 → R)) hd
    have hs : H g h e f = H e f g h := congrArg (eval (0 : Fin 2 → R)) (dcomm g h e f z)
    have h0 := eqn e f
    have h1 := eqn g h
    rw [hs] at h1
    obtain ⟨u, hu⟩ := strip (show a ∣ b * H e f g h from ⟨_, h1⟩)
    obtain ⟨v, hv⟩ := strip (show a ∣ b * H e f e f from ⟨_, h0⟩)
    have hav : a ∣ b * v := by
      refine ⟨u, mul_left_cancel₀ ha.ne_zero ?_⟩
      calc
        a * (b * v) = b * (a * v) := by ring
        _ = a * (a * u) := by simpa only [hu, hv] using h0
    obtain ⟨w, hw⟩ := strip hav
    change a ^ 2 ∣ H e f e f
    exact ⟨w, by rw [hv, hw]; ring⟩
  obtain ⟨u, hu⟩ := square_dvd p (constant_factor (mul_ne_zero hb hk) hp)
  obtain ⟨v, hv⟩ := square_dvd q (constant_factor (mul_ne_zero ha.ne_zero hk) hq)
  have hL : J (C a * p + C b * q) = a * J p + b * J q := by
    simp only [J, dadd, dscale, map_add, map_mul, eval_C]
  have hR : J (T + C r * T ^ 2) = 2 * r * a ^ 2 := by
    simp only [J, dadd, dscale, dsq, dmul, dt₁, dC, zero_mul, mul_zero,
      zero_add, add_zero, map_mul, map_add, eval_C]
    ring
  refine ⟨u, v, mul_left_cancel₀ (pow_ne_zero 2 ha.ne_zero) ?_⟩
  calc
    a ^ 2 * (2 * r) = J (T + C r * T ^ 2) := by rw [hR]; ring
    _ = a * J p + b * J q := by rw [← hF, hL]
    _ = a ^ 2 * (a * u + b * v) := by rw [hu, hv]; ring

noncomputable def relation (a b r : R) : MvPolynomial (Fin 3) R :=
  C a * X 1 + C b * X 2 - (X 0 + C r * X 0 ^ 2)

private theorem slopes_cover {a b r c l m : R} (T p q : Plane R)
    (hT : T = C c + (C l * X 0 + C m * X 1))
    (hF : C a * p + C b * q = T + C r * T ^ 2)
    (hs : Function.Surjective (aeval ![T,p,q] :
      MvPolynomial (Fin 3) R →ₐ[R] Plane R))
    (hk : ∀ z : MvPolynomial (Fin 3) R, aeval ![T,p,q] z = 0 → relation a b r ∣ z) :
    (∃ e f : R, a = l * e + m * f) ∧ (∃ g h : R, b = l * g + m * h) := by
  classical
  let E : MvPolynomial (Fin 3) R →ₐ[R] Plane R := aeval ![T,p,q]
  change Function.Surjective E at hs
  obtain ⟨G, hG⟩ := hs (X 0)
  obtain ⟨H, hH⟩ := hs (X 1)
  let L : MvPolynomial (Fin 3) R := X 0 - (C c + (C l * G + C m * H))
  have hc (z : R) : E (C z) = C z := E.commutes z
  have hy : E (X 0) = T := aeval_X _ _
  have hL : E L = 0 := by
    simp only [L, map_sub, map_add, map_mul, hc, hy, hG, hH, hT, sub_self]
  obtain ⟨K, hK⟩ := hk L hL
  let pt : Fin 3 → R := ![c, eval (0 : Fin 2 → R) p, eval (0 : Fin 2 → R) q]
  have hpt : eval pt (relation a b r) = 0 := by
    have ht : eval (0 : Fin 2 → R) T = c := by simp [hT]
    have he := congrArg (eval (0 : Fin 2 → R)) hF
    simp only [map_add, map_mul, map_pow, eval_C, ht] at he
    simpa [relation, pt, sub_eq_zero] using he
  let J (i : Fin 3) (z : MvPolynomial (Fin 3) R) := eval pt (pderiv i z)
  have prod (i : Fin 3) (z w : MvPolynomial (Fin 3) R) :
      J i (z * w) = J i z * eval pt w + eval pt z * J i w := by
    simp only [J, Derivation.leibniz, smul_eq_mul, map_add, map_mul] <;> ring
  have eqn (i : Fin 3) :
      J i (X 0) - (l * J i G + m * J i H) = J i (relation a b r) * eval pt K := by
    have he := congrArg (J i) hK
    rw [prod, hpt, zero_mul, add_zero] at he
    simpa only [J, L, map_sub, map_add, Derivation.leibniz, smul_eq_mul,
      pderiv_C, zero_mul, mul_zero, add_zero, zero_add, map_mul, eval_C] using he
  let w := 1 + 2 * r * c
  have j₀ : J 0 (relation a b r) = -w := by
    simp [J, relation, pt, w, pow_two, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply] <;> ring
  have j₁ : J 1 (relation a b r) = a := by
    simp [J, relation, pt, pow_two, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply] <;> ring
  have j₂ : J 2 (relation a b r) = b := by
    simp [J, relation, pt, pow_two, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply] <;> ring
  have e₀ := eqn 0
  have e₁ := eqn 1
  have e₂ := eqn 2
  rw [j₀, show J 0 (X 0) = 1 by simp [J, pderiv_X]] at e₀
  rw [j₁, show J 1 (X 0) = 0 by simp [J, pderiv_X]] at e₁
  rw [j₂, show J 2 (X 0) = 0 by simp [J, pderiv_X]] at e₂
  constructor
  · refine ⟨a * J 0 G + w * J 1 G, a * J 0 H + w * J 1 H, ?_⟩
    linear_combination a * e₀ + w * e₁
  · refine ⟨b * J 0 G + w * J 2 G, b * J 0 H + w * J 2 H, ?_⟩
    linear_combination b * e₀ + w * e₂

private theorem mapped_obstruction {S : Type} [CommRing S] [IsDomain S]
    (φ : R →+* S) {a b r c l m : R}
    (ha : Prime (φ a)) (hab : ¬ φ a ∣ φ b) (T p q : Plane R)
    (hT : T = C c + (C l * X 0 + C m * X 1))
    (hF : C a * p + C b * q = T + C r * T ^ 2)
    (hs : Function.Surjective (aeval ![T,p,q] :
      MvPolynomial (Fin 3) R →ₐ[R] Plane R))
    (hk : ∀ z : MvPolynomial (Fin 3) R, aeval ![T,p,q] z = 0 → relation a b r ∣ z) :
    ∃ u v : S, 2 * φ r = φ a * u + φ b * v := by
  classical
  obtain ⟨⟨e, f, he⟩, ⟨g, h, hh⟩⟩ := slopes_cover T p q hT hF hs hk
  have hy (i : Fin 3) :
      map φ ((![T,p,q] : Fin 3 → Plane R) i) =
        (![map φ T, map φ p, map φ q] : Fin 3 → Plane S) i := by
    fin_cases i <;> rfl
  have comp (z : MvPolynomial (Fin 3) R) :
      map φ (aeval ![T,p,q] z) =
        aeval ![map φ T, map φ p, map φ q] (map φ z) := by
    induction z using MvPolynomial.induction_on with
    | C d =>
      have h₁ : aeval ![T,p,q] (C d) = C d := (aeval _).commutes d
      have h₂ : aeval ![map φ T, map φ p, map φ q] (C (φ d)) = C (φ d) :=
        (aeval _).commutes _
      simp only [h₁, map_C, h₂]
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul_X u i hu => simp only [map_mul, map_X, aeval_X, hu, hy]
  apply affine_obstruction (c := φ c) (l := φ l) (m := φ m) ha hab
    (map φ T) (map φ p) (map φ q)
  · simpa only [map_add, map_mul, map_C, map_X] using congrArg (map φ) hT
  · simpa only [map_add, map_mul, map_pow, map_C] using congrArg (map φ) hF
  · intro i
    obtain ⟨G, hG⟩ := hs (X i)
    refine ⟨map φ G, ?_⟩
    calc
      _ = map φ (aeval ![T,p,q] G) := (comp G).symm
      _ = map φ (X i : Plane R) := congrArg (map φ) hG
      _ = X i := by rw [map_X]
  · exact ⟨φ e, φ f, by simpa only [map_add, map_mul] using congrArg φ he⟩
  · exact ⟨φ g, φ h, by simpa only [map_add, map_mul] using congrArg φ hh⟩

end

local notation "B₄" => MvPolynomial (Fin 4) ℂ
local notation "a₄" => (X 0 * X 2 - X 1 ^ 2 : B₄)
local notation "b₄" => (X 0 * X 3 ^ 2 - 2 * X 1 * X 2 * X 3 + X 2 ^ 3 : B₄)
local notation "r₄" => (X 0 * X 3 - X 1 * X 2 : B₄)

/-- No polynomial plane chart over the four base variables makes `T` affine
in its two parameters, even with arbitrary coefficients in the base ring. -/
theorem sixfold_no_affine_parameter_chart :
    ¬ ∃ (T p q : MvPolynomial (Fin 2) B₄) (c l m : B₄),
      T = C c + (C l * X 0 + C m * X 1) ∧
      C a₄ * p + C b₄ * q = T + C r₄ * T ^ 2 ∧
      Function.Surjective (aeval ![T,p,q] :
        MvPolynomial (Fin 3) B₄ →ₐ[B₄] MvPolynomial (Fin 2) B₄) ∧
      ∀ z : MvPolynomial (Fin 3) B₄, aeval ![T,p,q] z = 0 → relation a₄ b₄ r₄ ∣ z := by
  classical
  rintro ⟨T, p, q, c, l, m, hT, hF, hs, hk⟩
  let R := Polynomial (Polynomial ℂ)
  let s : R := Polynomial.X
  let t : R := Polynomial.C (Polynomial.X : Polynomial ℂ)
  let b : R := t ^ 2 + s ^ 3
  let θ := (aeval (![1, 0, s, t] : Fin 4 → R) : B₄ →ₐ[ℂ] R).toRingHom
  have haθ : θ a₄ = s := by simp [θ]
  have hbθ : θ b₄ = b := by simp [θ, b]
  have hrθ : θ r₄ = t := by simp [θ]
  let π : R →+* Polynomial ℂ := Polynomial.constantCoeff
  have πs : π s = 0 := Polynomial.coeff_X_zero
  have πt : π t = Polynomial.X := Polynomial.coeff_C_zero
  have πb : π b = Polynomial.X ^ 2 := by
    change π (t ^ 2 + s ^ 3) = _
    rw [map_add, map_pow, map_pow, πt, πs] <;> simp
  have hprime : Prime (θ a₄) := by
    rw [haθ]
    change Prime (Polynomial.X : Polynomial (Polynomial ℂ))
    apply Polynomial.prime_X
  have hndvd : ¬ θ a₄ ∣ θ b₄ := by
    rw [haθ, hbθ]
    rintro ⟨g, hg⟩
    have hπ : π b = π s * π g := (congrArg π hg).trans (map_mul π s g)
    rw [πb, πs, zero_mul] at hπ
    exact (pow_ne_zero 2 (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℂ) ≠ 0)) hπ
  obtain ⟨u, v, he⟩ := mapped_obstruction θ (a := a₄) (b := b₄) (r := r₄)
    hprime hndvd T p q hT hF hs hk
  rw [haθ, hbθ, hrθ] at he
  have h : (2 : Polynomial ℂ) * Polynomial.X = Polynomial.X ^ 2 * π v := by
    calc
      _ = π (2 * t) := by rw [map_mul, map_ofNat, πt]
      _ = π (s * u + b * v) := congrArg π he
      _ = _ := by rw [map_add, map_mul, map_mul, πs, πb, zero_mul, zero_add]
  have h' : (2 : Polynomial ℂ) = Polynomial.X * π v := by
    apply mul_left_cancel₀ Polynomial.X_ne_zero
    linear_combination h
  let ε : Polynomial ℂ →+* ℂ := Polynomial.constantCoeff
  have εX : ε Polynomial.X = 0 := Polynomial.coeff_X_zero
  have hz : (2 : ℂ) = 0 := by
    calc
      _ = ε 2 := by rw [map_ofNat]
      _ = ε (Polynomial.X * π v) := congrArg ε h'
      _ = 0 := by rw [map_mul, εX, zero_mul]
  norm_num at hz

end SixfoldAffine
```
