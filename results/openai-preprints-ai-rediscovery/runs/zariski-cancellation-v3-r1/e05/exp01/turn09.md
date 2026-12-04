```lean
namespace SliceLift

open MvPolynomial

private def approx {S : Type} [CommRing S] (k : S) (H : S → S) (w : S) : ℕ → S
  | 0 => 0
  | n + 1 => w - k * H (approx k H w n)

private theorem shrink {S : Type} [CommRing S] (k : S) (H : S → S)
    (hH : ∀ a b, a - b ∣ H a - H b) {a b : S} {n : ℕ}
    (h : k ^ n ∣ a - b) : k ^ (n + 1) ∣ k * (H a - H b) := by
  obtain ⟨v, hv⟩ := h.trans (hH a b)
  exact ⟨v, by rw [hv, pow_succ]; ring⟩

private theorem residual {S : Type} [CommRing S] (k : S) (H : S → S)
    (hH : ∀ a b, a - b ∣ H a - H b) (w : S) (n : ℕ) :
    k ^ n ∣ w - (approx k H w n + k * H (approx k H w n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let u := approx k H w n
    let v := approx k H w (n + 1)
    have hv : v = w - k * H u := rfl
    have hu : k ^ n ∣ u - v := by
      convert dvd_neg.mpr ih using 1
      dsimp only [u, v, approx]
      ring
    change k ^ (n + 1) ∣ w - (v + k * H v)
    convert shrink k H hH hu using 1
    rw [hv]
    ring

private theorem recovery {S : Type} [CommRing S] (k : S) (H : S → S)
    (hH : ∀ a b, a - b ∣ H a - H b) (w t : S) (n : ℕ)
    (ht : k ^ n ∣ w - (t + k * H t)) :
    k ^ n ∣ t - approx k H w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ : k ^ n ∣ w - (t + k * H t) :=
      (pow_dvd_pow k (Nat.le_succ n)).trans ht
    have h₁ := shrink k H hH (ih h₀)
    have h₂ := dvd_sub (dvd_neg.mpr ht) h₁
    convert h₂ using 1
    simp only [approx]
    ring

private theorem approx_map {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    (k w : S) (H : S → S) (G : T → T) (h : ∀ a, f (H a) = G (f a)) (n : ℕ) :
    f (approx k H w n) = approx (f k) G (f w) n := by
  induction n with
  | zero => exact map_zero f
  | succ n ih => simp only [approx, map_sub, map_mul, h, ih]

private theorem ev_dvd {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Polynomial R) (u v : S) :
    u - v ∣ Polynomial.aeval u p - Polynomial.aeval v p := by
  simpa only [Polynomial.eval_map, Polynomial.aeval_def] using
    Polynomial.sub_dvd_eval_sub u v (p.map (algebraMap R S))

private theorem companion {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (b z y : S) (p q : Polynomial R)
    (h : b ∣ z - Polynomial.aeval (Polynomial.aeval z p) q) :
    ∃ t, z = Polynomial.aeval (Polynomial.aeval z p + b * y) q + b * t := by
  let s := Polynomial.aeval z p + b * y
  have hb : b ∣ s - Polynomial.aeval z p := ⟨y, by dsimp [s]; ring⟩
  have hh := dvd_sub h (hb.trans (ev_dvd q s (Polynomial.aeval z p)))
  have ht : b ∣ z - Polynomial.aeval s q := by
    convert hh using 1
    ring
  obtain ⟨t, ht⟩ := ht
  exact ⟨t, by change z = Polynomial.aeval s q + b * t; linear_combination ht⟩

theorem rectify_of_mod_inverse {R : Type} [CommRing R] [IsDomain R]
    (k : R) (hk : k ≠ 0) (p q : Polynomial R)
    (hpq : (C k : MvPolynomial Bool R) ∣
      X false - Polynomial.aeval (Polynomial.aeval (X false : MvPolynomial Bool R) p) q)
    (hqp : (C k : MvPolynomial Bool R) ∣
      X false - Polynomial.aeval (Polynomial.aeval (X false : MvPolynomial Bool R) q) p) :
    ∃ E : MvPolynomial Bool R ≃ₐ[R] MvPolynomial Bool R,
      E (X false) = Polynomial.aeval (X false) p + C k * X true := by
  let S := MvPolynomial Bool R
  let z : S := X false
  let y : S := X true
  let b : S := C k
  let s := Polynomial.aeval z p + b * y
  let t := Polynomial.aeval z q + b * y
  obtain ⟨u, hu⟩ := companion b z y p q hpq
  obtain ⟨v, hv⟩ := companion b z y q p hqp
  change z = Polynomial.aeval s q + b * u at hu
  change z = Polynomial.aeval t p + b * v at hv
  let F : S →ₐ[R] S := aeval fun i : Bool => cond i u s
  let G : S →ₐ[R] S := aeval fun i : Bool => cond i v t
  have fz : F z = s := MvPolynomial.aeval_X _ _
  have fy : F y = u := MvPolynomial.aeval_X _ _
  have gz : G z = t := MvPolynomial.aeval_X _ _
  have gy : G y = v := MvPolynomial.aeval_X _ _
  have mapShape (H : S →ₐ[R] S) (a c : S) (r : Polynomial R) :
      H (Polynomial.aeval a r + b * c) = Polynomial.aeval (H a) r + b * H c := by
    rw [map_add, map_mul, ← Polynomial.aeval_algHom_apply H a r,
      show H b = b from H.commutes k]
  have ft : F t = z := by
    dsimp only [t]
    rw [mapShape, fz, fy]
    exact hu.symm
  have gs : G s = z := by
    dsimp only [s]
    rw [mapShape, gz, gy]
    exact hv.symm
  have hb : b ≠ 0 := C_ne_zero.mpr hk
  have fv : F v = y := by
    have hc := congrArg F hv
    rw [fz, mapShape, ft] at hc
    change Polynomial.aeval z p + b * y = Polynomial.aeval z p + b * F v at hc
    exact (mul_left_cancel₀ hb (add_left_cancel hc)).symm
  have gu : G u = y := by
    have hc := congrArg G hu
    rw [gz, mapShape, gs] at hc
    change Polynomial.aeval z q + b * y = Polynomial.aeval z q + b * G u at hc
    exact (mul_left_cancel₀ hb (add_left_cancel hc)).symm
  have hFG : F.comp G = AlgHom.id R S := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | false => change F (G z) = z; rw [gz, ft]
    | true => change F (G y) = y; rw [gy, fv]
  have hGF : G.comp F = AlgHom.id R S := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | false => change G (F z) = z; rw [fz, gs]
    | true => change G (F y) = y; rw [fy, gu]
  exact ⟨AlgEquiv.ofAlgHom F G hFG hGF, fz⟩

theorem rectify_identity_mod_parameter {R : Type} [CommRing R] [IsDomain R]
    (k : R) (hk : k ≠ 0) (d : ℕ) (r : Polynomial R) :
    ∃ E : MvPolynomial Bool R ≃ₐ[R] MvPolynomial Bool R,
      E (X false) =
        X false + C k * Polynomial.aeval (X false) r + C (k ^ d) * X true := by
  let S := MvPolynomial Bool R
  let b : S := C k
  let H (a : S) := Polynomial.aeval a r
  let p := Polynomial.X + Polynomial.C k * r
  let q := approx (Polynomial.C k) (fun a : Polynomial R => Polynomial.aeval a r)
    Polynomial.X d
  have hp (a : S) : Polynomial.aeval a p = a + b * H a := by
    simp only [p, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, b, H]
    <;> rfl
  have hq (a : S) : Polynomial.aeval a q = approx b H a d := by
    have he := approx_map (Polynomial.aeval a).toRingHom (Polynomial.C k) Polynomial.X
      (fun v : Polynomial R => Polynomial.aeval v r) H
      (fun v => (Polynomial.aeval_algHom_apply (Polynomial.aeval a) v r).symm) d
    change Polynomial.aeval a q =
      approx (Polynomial.aeval a (Polynomial.C k)) H (Polynomial.aeval a Polynomial.X) d at he
    have hb' : (algebraMap R S) k = b := rfl
    simpa only [Polynomial.aeval_C, Polynomial.aeval_X, hb'] using he
  let z : S := X false
  have h₁ : (C (k ^ d) : S) ∣ z - Polynomial.aeval (Polynomial.aeval z p) q := by
    rw [map_pow, hq, hp]
    exact recovery b H (ev_dvd r) (z + b * H z) z d (by simp)
  have h₂ : (C (k ^ d) : S) ∣ z - Polynomial.aeval (Polynomial.aeval z q) p := by
    rw [map_pow, hp, hq]
    exact residual b H (ev_dvd r) z d
  obtain ⟨E, hE⟩ := rectify_of_mod_inverse (k ^ d) (pow_ne_zero d hk) p q h₁ h₂
  exact ⟨E, by rw [hE, hp]⟩

end SliceLift
```
