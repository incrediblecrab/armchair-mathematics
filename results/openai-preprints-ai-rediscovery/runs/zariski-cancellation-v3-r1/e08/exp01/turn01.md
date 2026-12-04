```lean
namespace ModularSlicePlane

noncomputable section

variable {R B T : Type} [CommRing R] [CommRing B] [Algebra R B]
  [CommRing T] [Algebra R T]

private theorem evalDvd (r : Polynomial R) {a u v : B} (h : a ∣ u - v) :
    a ∣ Polynomial.aeval u r - Polynomial.aeval v r := by
  have step (p : Polynomial R)
      (hp : a ∣ Polynomial.aeval u p - Polynomial.aeval v p) :
      a ∣ Polynomial.aeval u (p * Polynomial.X) -
        Polynomial.aeval v (p * Polynomial.X) := by
    obtain ⟨m, hm⟩ := hp
    obtain ⟨l, hl⟩ := h
    refine ⟨m * v + Polynomial.aeval u p * l, ?_⟩
    simp only [map_mul, Polynomial.aeval_X]
    linear_combination v * hm + (Polynomial.aeval u p) * hl
  induction r using Polynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨l, hl⟩ := hq
    refine ⟨m + l, ?_⟩
    simp only [map_add]
    linear_combination hm + hl
  | monomial n c ih =>
    simpa only [pow_succ, ← mul_assoc] using step _ ih

private def approx (r : Polynomial R) (a s : B) : ℕ → B
  | 0 => 0
  | n + 1 => s - a * Polynomial.aeval (approx r a s n) r

private theorem approxMap (r : Polynomial R) (f : B →ₐ[R] T) (a s : B) (d : ℕ) :
    f (approx r a s d) = approx r (f a) (f s) d := by
  induction d with
  | zero => simp [approx]
  | succ d ih =>
    change f (s - a * Polynomial.aeval (approx r a s d) r) =
      f s - f a * Polynomial.aeval (approx r (f a) (f s) d) r
    rw [map_sub, map_mul, ← Polynomial.aeval_algHom_apply f, ih]

private theorem approxStep (r : Polynomial R) (a s : B) (d : ℕ) :
    a ^ d ∣ approx r a s (d + 1) - approx r a s d := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨m, hm⟩ := evalDvd r ih
    refine ⟨-m, ?_⟩
    change (s - a * Polynomial.aeval (approx r a s (d + 1)) r) -
      (s - a * Polynomial.aeval (approx r a s d) r) = a ^ (d + 1) * (-m)
    rw [pow_succ]
    linear_combination -a * hm

private theorem approxResidual (r : Polynomial R) (a s : B) (d : ℕ) :
    a ^ d ∣ s - (approx r a s d + a * Polynomial.aeval (approx r a s d) r) := by
  obtain ⟨m, hm⟩ := approxStep r a s d
  refine ⟨m, ?_⟩
  change (s - a * Polynomial.aeval (approx r a s d) r) - approx r a s d = _ at hm
  linear_combination hm

private theorem approxLeft (r : Polynomial R) (a s t : B) (d : ℕ)
    (hs : a ^ d ∣ s - (t + a * Polynomial.aeval t r)) :
    a ^ d ∣ t - approx r a s d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : a ^ d ∣ a ^ (d + 1) := ⟨a, pow_succ a d⟩
    obtain ⟨m, hm⟩ := evalDvd r (ih (hpow.trans hs))
    obtain ⟨j, hj⟩ := hs
    refine ⟨-j - m, ?_⟩
    change t - (s - a * Polynomial.aeval (approx r a s d) r) = _
    rw [pow_succ] at hj ⊢
    linear_combination -hj - a * hm

theorem composition_inverse_mod_power (x : R) (d : ℕ) (p : Polynomial R)
    (hp : Polynomial.C x ∣ p - Polynomial.X) :
    ∃ q : Polynomial R,
      (Polynomial.C x ^ d ∣ Polynomial.X - Polynomial.aeval q p) ∧
      (Polynomial.C x ^ d ∣ Polynomial.X - Polynomial.aeval p q) := by
  obtain ⟨r, hr⟩ := hp
  have hp' : p = Polynomial.X + Polynomial.C x * r := by linear_combination hr
  let a := Polynomial.C x
  let q := approx r a Polynomial.X d
  refine ⟨q, ?_, ?_⟩
  · rw [hp', map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    exact approxResidual r a Polynomial.X d
  · change a ^ d ∣ Polynomial.X - Polynomial.aeval p (approx r a Polynomial.X d)
    have ha : Polynomial.aeval p a = a := (Polynomial.aeval p).commutes x
    rw [approxMap, ha, Polynomial.aeval_X]
    apply approxLeft
    have hX : Polynomial.aeval (Polynomial.X : Polynomial R) r = r := by simp
    rw [hX, ← hp', sub_self]
    exact dvd_zero _

theorem modular_slice_plane [IsDomain R] (x : R) (hx : x ≠ 0) (d : ℕ)
    (p : Polynomial R) (hp : Polynomial.C x ∣ p - Polynomial.X) :
    ∃ e : MvPolynomial Bool R ≃ₐ[R] MvPolynomial Bool R,
      e (MvPolynomial.X false) =
        Polynomial.aeval (MvPolynomial.X false : MvPolynomial Bool R) p +
          MvPolynomial.C x ^ d * MvPolynomial.X true := by
  classical
  obtain ⟨r, hr⟩ := hp
  have hp' : p = Polynomial.X + Polynomial.C x * r := by linear_combination hr
  rw [hp', map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  let S := MvPolynomial Bool R
  let a : S := MvPolynomial.C x
  let z : S := MvPolynomial.X false
  let y : S := MvPolynomial.X true
  let Pval : S → S := fun b => b + a * Polynomial.aeval b r
  let s := Pval z + a ^ d * y
  change ∃ e : S ≃ₐ[R] S, e z = s
  have hs : s - Pval z = a ^ d * y := by dsimp only [s]; ring
  obtain ⟨u, hu⟩ := approxLeft r a s z d ⟨y, hs⟩
  let t := approx r a z d + a ^ d * y
  have ht : t - approx r a z d = a ^ d * y := by dsimp only [t]; ring
  obtain ⟨m, hm⟩ := evalDvd r (show a ^ d ∣ t - approx r a z d from ⟨y, ht⟩)
  obtain ⟨k, hk⟩ := approxResidual r a z d
  let v := k - y - a * m
  have hv : z - Pval t = a ^ d * v := by
    dsimp only [Pval, v]
    linear_combination hk - ht - a * hm
  let F : S →ₐ[R] S := MvPolynomial.aeval (fun i : Bool => cond i u s)
  let G : S →ₐ[R] S := MvPolynomial.aeval (fun i : Bool => cond i v t)
  have fz : F z = s := MvPolynomial.aeval_X _ _
  have fy : F y = u := MvPolynomial.aeval_X _ _
  have gz : G z = t := MvPolynomial.aeval_X _ _
  have gy : G y = v := MvPolynomial.aeval_X _ _
  have fa : F a = a := F.commutes x
  have ga : G a = a := G.commutes x
  have pmap (E : S →ₐ[R] S) (b : S) : E (Pval b) = Pval (E b) := by
    have ea : E a = a := E.commutes x
    simp only [Pval, map_add, map_mul, ea, ← Polynomial.aeval_algHom_apply E]
  have ft : F t = z := by
    change F (approx r a z d + a ^ d * y) = z
    rw [map_add, map_mul, map_pow, approxMap, fa, fz, fy]
    linear_combination -hu
  have gs : G s = z := by
    change G (Pval z + a ^ d * y) = z
    rw [map_add, map_mul, map_pow, pmap, ga, gz, gy]
    linear_combination -hv
  have ha0 : a ≠ 0 := by
    intro he
    exact hx (by simpa [a] using congrArg (MvPolynomial.eval (fun _ : Bool => (0 : R))) he)
  have fv : F v = y := by
    have h := congrArg F hv
    rw [map_sub, fz, pmap, ft, map_mul, map_pow, fa] at h
    exact mul_left_cancel₀ (pow_ne_zero d ha0) (h.symm.trans hs)
  have gu : G u = y := by
    have h := congrArg G hu
    rw [map_sub, gz, approxMap, ga, gs, map_mul, map_pow, ga] at h
    exact mul_left_cancel₀ (pow_ne_zero d ha0) (h.symm.trans ht)
  have hFG : F.comp G = AlgHom.id R S := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · change F (G z) = z
      rw [gz, ft]
    · change F (G y) = y
      rw [gy, fv]
  have hGF : G.comp F = AlgHom.id R S := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · change G (F z) = z
      rw [fz, gs]
    · change G (F y) = y
      rw [fy, gu]
  exact ⟨AlgEquiv.ofAlgHom F G hFG hGF, fz⟩

end
end ModularSlicePlane
```
