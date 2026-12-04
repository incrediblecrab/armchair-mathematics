```lean
namespace SixfoldAffine

open MvPolynomial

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
  simp only [dir, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C,
    mul_zero, zero_mul, add_zero, zero_add]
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
  have strip {z : R} (h : a ∣ b * z) : a ∣ z := (ha.dvd_or_dvd h).resolve_left hab
  have square_dvd (z : Plane R)
      (hz : dir m (-l) z = C (eval (0 : Fin 2 → R) (dir m (-l) z))) : a ^ 2 ∣ J z := by
    let H (i j k l : R) := eval (0 : Fin 2 → R) (dir i j (dir k l z))
    have hm := mix z
    rw [hz, ← map_mul] at hm
    have eqn (i j : R) : b * H i j e f = a * H i j g h := by
      have hd := congrArg (fun w : Plane R => eval (0 : Fin 2 → R) (dir i j w)) hm
      simpa only [H, dsub, dscale, dC, map_sub, map_mul, eval_C, map_zero, sub_eq_zero] using hd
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

/-- In an actual relative plane presentation, *any* affine image of `T`,
not just `a*u+b*v`, forces `2*r ∈ (a,b)`. -/
set_option maxHeartbeats 1500000 in
theorem affine_parameter_chart_forces_membership [IsDomain R] {a b r c l m : R}
    (ha : Prime a) (hab : ¬ a ∣ b) (T p q : Plane R)
    (hT : T = C c + (C l * X 0 + C m * X 1))
    (hF : C a * p + C b * q = T + C r * T ^ 2)
    (hs : Function.Surjective (aeval ![T,p,q] :
      MvPolynomial (Fin 3) R →ₐ[R] Plane R))
    (hk : ∀ z : MvPolynomial (Fin 3) R, aeval ![T,p,q] z = 0 → relation a b r ∣ z) :
    ∃ u v : R, 2 * r = a * u + b * v := by
  classical
  let y : Fin 3 → Plane R := ![T,p,q]
  obtain ⟨G, hG⟩ := hs (X 0)
  obtain ⟨H, hH⟩ := hs (X 1)
  let L : MvPolynomial (Fin 3) R := X 0 - (C c + (C l * G + C m * H))
  have hc (z : R) : aeval y (C z) = C z := (aeval y).commutes z
  have hy : aeval y (X 0) = T := aeval_X _ _
  have hG' : aeval y G = X 0 := hG
  have hH' : aeval y H = X 1 := hH
  have hL : aeval y L = 0 := by
    simp only [L, map_sub, map_add, map_mul, hc, hy, hG', hH', hT, sub_self]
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
    simp only [J, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have eqn (i : Fin 3) :
      J i (X 0) - (l * J i G + m * J i H) = J i (relation a b r) * eval pt K := by
    have he := congrArg (J i) hK
    rw [prod, hpt, zero_mul, add_zero] at he
    simpa only [J, L, map_sub, map_add, Derivation.leibniz, smul_eq_mul,
      pderiv_C, zero_mul, mul_zero, add_zero, zero_add, map_mul, eval_C] using he
  let w := 1 + 2 * r * c
  have j₀ : J 0 (relation a b r) = -w := by
    simp [J, relation, pt, w, pow_two, Derivation.leibniz, smul_eq_mul, pderiv_X] <;> ring
  have j₁ : J 1 (relation a b r) = a := by
    simp [J, relation, pt, pow_two, Derivation.leibniz, smul_eq_mul, pderiv_X]
  have j₂ : J 2 (relation a b r) = b := by
    simp [J, relation, pt, pow_two, Derivation.leibniz, smul_eq_mul, pderiv_X]
  have e₀ := eqn 0
  have e₁ := eqn 1
  have e₂ := eqn 2
  rw [j₀, show J 0 (X 0) = 1 by simp [J, pderiv_X]] at e₀
  rw [j₁, show J 1 (X 0) = 0 by simp [J, pderiv_X]] at e₁
  rw [j₂, show J 2 (X 0) = 0 by simp [J, pderiv_X]] at e₂
  apply affine_obstruction ha hab T p q hT hF (fun i => hs (X i))
  · refine ⟨a * J 0 G + w * J 1 G, a * J 0 H + w * J 1 H, ?_⟩
    linear_combination a * e₀ + w * e₁
  · refine ⟨b * J 0 G + w * J 2 G, b * J 0 H + w * J 2 H, ?_⟩
    linear_combination b * e₀ + w * e₂

end
end SixfoldAffine
```
