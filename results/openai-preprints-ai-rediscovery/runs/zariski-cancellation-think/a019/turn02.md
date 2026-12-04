```lean
namespace SixfoldParameter

open MvPolynomial

private abbrev Plane (R : Type) [CommRing R] := MvPolynomial (Fin 2) R

private noncomputable def lin {R : Type} [CommRing R] (a b : R) : Plane R :=
  C a * X 0 + C b * X 1

private theorem constant_factor {R : Type} [CommRing R] [IsDomain R]
    {f : Plane R} {c : R} (hc : c ≠ 0) (hd : f ∣ C c) :
    f = C (eval (0 : Fin 2 → R) f) := by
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

set_option maxHeartbeats 1000000 in
private theorem parameter_obstruction {R : Type} [CommRing R] [IsDomain R]
    {a b r : R} (ha : Prime a) (hab : ¬ a ∣ b)
    (p q : Plane R) (G : MvPolynomial (Fin 3) R)
    (hF : C a * p + C b * q = lin a b + C r * (lin a b) ^ 2)
    (hG : aeval ![lin a b, p, q] G = X (0 : Fin 2)) :
    ∃ m n : R, 2 * r = a * m + b * n := by
  classical
  have hb : b ≠ 0 := by rintro rfl; exact hab (dvd_zero _)
  let D (f : Plane R) := C b * pderiv 0 f - C a * pderiv 1 f
  have dC (c : R) : D (C c) = 0 := by simp [D]
  have dadd (f g : Plane R) : D (f + g) = D f + D g := by
    simp [D] <;> ring
  have dmul (f g : Plane R) : D (f * g) = D f * g + f * D g := by
    simp only [D, Derivation.leibniz, smul_eq_mul]; ring
  have dCm (c : R) (f : Plane R) : D (C c * f) = C c * D f := by
    rw [dmul, dC, zero_mul, zero_add]
  have dT : D (lin a b) = 0 := by
    simp [D, lin, Derivation.leibniz, smul_eq_mul, pderiv_X] <;> ring
  have dT2 : D ((lin a b) ^ 2) = 0 := by
    calc
      _ = D (lin a b * lin a b) := congrArg D (pow_two (lin a b))
      _ = D (lin a b) * lin a b + lin a b * D (lin a b) := dmul _ _
      _ = 0 := by rw [dT, zero_mul, mul_zero, add_zero]
  have dX : D (X 0) = C b := by simp [D, pderiv_X]
  have rel : C a * D p + C b * D q = 0 := by
    calc
      _ = D (C a * p + C b * q) := by rw [dadd, dCm a p, dCm b q]
      _ = D (lin a b + C r * (lin a b) ^ 2) := congrArg D hF
      _ = 0 := by rw [dadd, dCm, dT2, dT, mul_zero, add_zero]
  have propagate (E : Plane R) (k : R)
      (hp : E ∣ C k * D p) (hq : E ∣ C k * D q) : E ∣ C (k * b) := by
    let y : Fin 3 → Plane R := ![lin a b, p, q]
    have hy (i : Fin 3) : E ∣ C k * D (y i) := by
      fin_cases i
      · change E ∣ C k * D (lin a b)
        simp [dT]
      · exact hp
      · exact hq
    have step (g : MvPolynomial (Fin 3) R) : E ∣ C k * D (aeval y g) := by
      induction g using MvPolynomial.induction_on with
      | C c =>
        have hc : aeval y (C c) = C c := (aeval y).commutes c
        rw [hc, dC, mul_zero]
        exact dvd_zero _
      | add f g hf hg =>
        rw [map_add, dadd, mul_add]
        exact dvd_add hf hg
      | mul_X f i hf =>
        rw [map_mul, aeval_X, dmul]
        calc
          E ∣ (C k * D (aeval y f)) * y i + (C k * D (y i)) * aeval y f :=
            dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_left (hy i) _)
          _ = _ := by ring
    have he : aeval y G = X (0 : Fin 2) := hG
    calc
      E ∣ C k * D (aeval y G) := step G
      _ = C (k * b) := by rw [he, dX, map_mul]
  have hp : D p ∣ C (b * b) := by
    refine propagate (D p) b ⟨C b, mul_comm _ _⟩ ⟨-C a, ?_⟩
    linear_combination rel
  have hq : D q ∣ C (a * b) := by
    refine propagate (D q) a ⟨-C b, ?_⟩ ⟨C a, mul_comm _ _⟩
    linear_combination rel
  let H (i j : Fin 2) (f : Plane R) := eval (0 : Fin 2 → R) (pderiv i (pderiv j f))
  have strip {z : R} (hz : a ∣ b * z) : a ∣ z := by
    first
    | exact (ha.dvd_or_dvd hz).resolve_left hab
    | exact (ha.dvd_mul.mp hz).resolve_left hab
  have square_dvd (f : Plane R) (hf : D f = C (eval (0 : Fin 2 → R) (D f))) :
      a ^ 2 ∣ H 0 0 f := by
    have h (i : Fin 2) : b * H i 0 f = a * H i 1 f := by
      have he := congrArg (fun z : Plane R => eval (0 : Fin 2 → R) (pderiv i z)) hf
      simpa [D, H, Derivation.leibniz, smul_eq_mul, sub_eq_zero] using he
    have hs : H 1 0 f = H 0 1 f :=
      congrArg (eval (0 : Fin 2 → R)) (pderiv_comm 1 0 f)
    have h1 := h 1
    rw [hs] at h1
    obtain ⟨d, hd⟩ := strip (show a ∣ b * H 0 1 f from ⟨_, h1⟩)
    obtain ⟨e, he⟩ := strip (show a ∣ b * H 0 0 f from ⟨_, h 0⟩)
    have hae : a ∣ b * e := by
      refine ⟨d, mul_left_cancel₀ ha.ne_zero ?_⟩
      calc
        a * (b * e) = b * (a * e) := by ring
        _ = a * (a * d) := by simpa only [hd, he] using h 0
    obtain ⟨v, hv⟩ := strip hae
    exact ⟨v, by rw [he, hv]; ring⟩
  obtain ⟨m, hm⟩ := square_dvd p (constant_factor (mul_ne_zero hb hb) hp)
  obtain ⟨n, hn⟩ := square_dvd q (constant_factor (mul_ne_zero ha.ne_zero hb) hq)
  have hL : H 0 0 (C a * p + C b * q) = a * H 0 0 p + b * H 0 0 q := by
    simp [H, Derivation.leibniz, smul_eq_mul]
  have hR : H 0 0 (lin a b + C r * (lin a b) ^ 2) = 2 * r * a ^ 2 := by
    simp [H, lin, pow_two, Derivation.leibniz, smul_eq_mul, pderiv_X] <;> ring
  refine ⟨m, n, mul_left_cancel₀ (pow_ne_zero 2 ha.ne_zero) ?_⟩
  calc
    a ^ 2 * (2 * r) = H 0 0 (lin a b + C r * (lin a b) ^ 2) := by rw [hR]; ring
    _ = a * H 0 0 p + b * H 0 0 q := by rw [← hF, hL]
    _ = a ^ 2 * (a * m + b * n) := by rw [hm, hn]; ring

private theorem transport_chart_data {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (a b r : R) (p q : Plane R) (G : MvPolynomial (Fin 3) R)
    (hF : C a * p + C b * q = lin a b + C r * (lin a b) ^ 2)
    (hG : aeval ![lin a b, p, q] G = X (0 : Fin 2)) :
    C (φ a) * map φ p + C (φ b) * map φ q =
        lin (φ a) (φ b) + C (φ r) * (lin (φ a) (φ b)) ^ 2 ∧
      aeval ![lin (φ a) (φ b), map φ p, map φ q] (map φ G) = X (0 : Fin 2) := by
  classical
  have hT : map φ (lin a b) = lin (φ a) (φ b) := by simp [lin]
  have hy (i : Fin 3) :
      map φ ((![lin a b, p, q] : Fin 3 → Plane R) i) =
        (![lin (φ a) (φ b), map φ p, map φ q] : Fin 3 → Plane S) i := by
    fin_cases i <;> simp [hT]
  have comp (g : MvPolynomial (Fin 3) R) :
      map φ (aeval ![lin a b, p, q] g) =
        aeval ![lin (φ a) (φ b), map φ p, map φ q] (map φ g) := by
    induction g using MvPolynomial.induction_on with
    | C c =>
      have h₁ : aeval ![lin a b, p, q] (C c) = C c := (aeval _).commutes c
      have h₂ : aeval ![lin (φ a) (φ b), map φ p, map φ q] (C (φ c)) = C (φ c) :=
        (aeval _).commutes _
      simp only [h₁, map_C, h₂]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf => simp only [map_mul, map_X, aeval_X, hf, hy]
  constructor
  · simpa only [map_add, map_mul, map_pow, map_C, hT] using congrArg (map φ) hF
  · calc
      _ = map φ (aeval ![lin a b, p, q] G) := (comp G).symm
      _ = map φ (X (0 : Fin 2)) := congrArg (map φ) hG
      _ = _ := by rw [map_X]

local notation "B₄" => MvPolynomial (Fin 4) ℂ
local notation "a₄" => (X 0 * X 2 - X 1 ^ 2 : B₄)
local notation "b₄" => (X 0 * X 3 ^ 2 - 2 * X 1 * X 2 * X 3 + X 2 ^ 3 : B₄)
local notation "r₄" => (X 0 * X 3 - X 1 * X 2 : B₄)

set_option maxHeartbeats 1500000 in
/-- No chart over the four base variables with `T = a*u+b*v` can recover `u`. -/
theorem sixfold_no_standard_parameter_chart :
    ¬ ∃ (p q : MvPolynomial (Fin 2) B₄) (G : MvPolynomial (Fin 3) B₄),
      C a₄ * p + C b₄ * q = lin a₄ b₄ + C r₄ * (lin a₄ b₄) ^ 2 ∧
      aeval ![lin a₄ b₄, p, q] G = X (0 : Fin 2) := by
  classical
  rintro ⟨p, q, G, hF, hG⟩
  let R := Polynomial (Polynomial ℂ)
  let s : R := Polynomial.X
  let t : R := Polynomial.C (Polynomial.X : Polynomial ℂ)
  let b : R := t ^ 2 + s ^ 3
  let θ := (aeval (![1, 0, s, t] : Fin 4 → R) : B₄ →ₐ[ℂ] R).toRingHom
  have haθ : θ a₄ = s := by simp [θ]
  have hbθ : θ b₄ = b := by simp [θ, b]
  have hrθ : θ r₄ = t := by simp [θ]
  obtain ⟨hF', hG'⟩ := transport_chart_data θ a₄ b₄ r₄ p q G hF hG
  rw [haθ, hbθ, hrθ] at hF'
  rw [haθ, hbθ] at hG'
  let π : R →+* Polynomial ℂ := Polynomial.constantCoeff
  have πs : π s = 0 := Polynomial.coeff_X_zero
  have πt : π t = Polynomial.X := Polynomial.coeff_C_zero
  have πb : π b = Polynomial.X ^ 2 := by
    change π (t ^ 2 + s ^ 3) = _
    rw [map_add, map_pow, map_pow, πt, πs] <;> simp
  have hs : Prime s := by
    change Prime (Polynomial.X : Polynomial (Polynomial ℂ))
    apply Polynomial.prime_X
  have hsb : ¬ s ∣ b := by
    rintro ⟨g, hg⟩
    have hπ : π b = π s * π g := (congrArg π hg).trans (map_mul π s g)
    rw [πb, πs, zero_mul] at hπ
    exact (pow_ne_zero 2 (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℂ) ≠ 0)) hπ
  obtain ⟨m, n, he⟩ := parameter_obstruction (r := t) hs hsb
    (map θ p) (map θ q) (map θ G) hF' hG'
  have h : (2 : Polynomial ℂ) * Polynomial.X = Polynomial.X ^ 2 * π n := by
    calc
      _ = π (2 * t) := by rw [map_mul, map_ofNat, πt]
      _ = π (s * m + b * n) := congrArg π he
      _ = _ := by rw [map_add, map_mul, map_mul, πs, πb, zero_mul, zero_add]
  have h' : (2 : Polynomial ℂ) = Polynomial.X * π n := by
    apply mul_left_cancel₀ Polynomial.X_ne_zero
    linear_combination h
  let ε : Polynomial ℂ →+* ℂ := Polynomial.constantCoeff
  have εX : ε Polynomial.X = 0 := Polynomial.coeff_X_zero
  have hz : (2 : ℂ) = 0 := by
    calc
      _ = ε 2 := by rw [map_ofNat]
      _ = ε (Polynomial.X * π n) := congrArg ε h'
      _ = 0 := by rw [map_mul, εX, zero_mul]
  norm_num at hz

end SixfoldParameter
```
