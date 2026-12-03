```lean
def splitStable {ι : Type} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ v : ι → ℂ, (∀ j, 0 < (v j).im) → MvPolynomial.eval₂Hom Complex.ofRealHom v p ≠ 0

theorem split_line_complex {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e x) =
      MvPolynomial.eval₂Hom Complex.ofRealHom (fun j => (e j : ℂ) * t - (x j : ℂ)) p := by
  induction p using MvPolynomial.induction_on
  · simp [linePolynomial]
  · rename_i p q hp hq
    simpa only [linePolynomial, MvPolynomial.eval₂_add, map_add] using congrArg₂ (· + ·) hp hq
  · rename_i p j hp
    have hX : Polynomial.aeval t (linePolynomial (MvPolynomial.X j) e x) =
        MvPolynomial.eval₂Hom Complex.ofRealHom (fun k => (e k : ℂ) * t - (x k : ℂ))
          (MvPolynomial.X j) := by simp [linePolynomial]
    simpa only [linePolynomial, MvPolynomial.eval₂_mul, map_mul] using congrArg₂ (· * ·) hp hX

theorem split_aeval_star (q : Polynomial ℝ) (t : ℂ) :
    Polynomial.aeval (star t) q = star (Polynomial.aeval t q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, star_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_def]

theorem splitStable_line_real {ι : Type} {p : MvPolynomial ι ℝ}
    (hs : splitStable p) {e : ι → ℝ} (he : ∀ i, 0 < e i)
    (x : ι → ℝ) (t : ℂ) (ht : Polynomial.aeval t (linePolynomial p e x) = 0) : t.im = 0 := by
  have hup (z : ℂ) (hz : 0 < z.im) : Polynomial.aeval z (linePolynomial p e x) ≠ 0 := by
    rw [split_line_complex]
    apply hs
    intro i
    simpa [Complex.mul_im] using mul_pos (he i) hz
  rcases lt_trichotomy t.im 0 with h | h | h
  · exfalso
    apply hup (star t) (by simpa using h)
    rw [split_aeval_star, ht, star_zero]
  · exact h
  · exact False.elim (hup t h ht)

theorem split_line_real_eval {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (t : ℝ) :
    (linePolynomial p e x).eval t = MvPolynomial.eval (fun j => e j * t - x j) p := by
  induction p using MvPolynomial.induction_on
  · simp [linePolynomial]
  · rename_i p q hp hq
    simpa only [linePolynomial, MvPolynomial.eval₂_add, Polynomial.eval_add, map_add] using
      congrArg₂ (· + ·) hp hq
  · rename_i p j hp
    have hX : (linePolynomial (MvPolynomial.X j) e x).eval t =
        MvPolynomial.eval (fun k => e k * t - x k) (MvPolynomial.X j) := by simp [linePolynomial]
    simpa only [linePolynomial, MvPolynomial.eval₂_mul, Polynomial.eval_mul, map_mul] using
      congrArg₂ (· * ·) hp hX

theorem splitStable_isHyperbolic {ι : Type} {p : MvPolynomial ι ℝ} {D : ℕ}
    (hs : splitStable p) (hh : p.IsHomogeneous D) (e : ι → ℝ) (he : ∀ i, 0 < e i) :
    IsHyperbolic p e := by
  refine ⟨⟨D, hh⟩, ?_, splitStable_line_real hs he⟩
  intro h0
  have hz : linePolynomial p e (0 : ι → ℝ) = 0 := by
    apply Polynomial.funext
    intro t
    rw [split_line_real_eval, Polynomial.eval_zero]
    have heq : (fun j => e j * t - (0 : ι → ℝ) j) = t • e := by
      funext j
      simp [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [heq, hh.eval_smul, h0, mul_zero]
  have hi := splitStable_line_real hs he 0 Complex.I (by simp [hz])
  simpa using hi

theorem splitStable_iff_positive_hyperbolic {ι : Type} {p : MvPolynomial ι ℝ} {D : ℕ}
    (hh : p.IsHomogeneous D) :
    splitStable p ↔ ∀ e : ι → ℝ, (∀ i, 0 < e i) → IsHyperbolic p e := by
  refine ⟨fun hs => splitStable_isHyperbolic hs hh, ?_⟩
  intro h v hv hz
  let e := fun i => (v i).im
  let x := fun i => -(v i).re
  have heq : (fun i => (e i : ℂ) * Complex.I - (x i : ℂ)) = v := by
    funext j
    apply Complex.ext <;> simp [e, x, Complex.mul_re, Complex.mul_im]
  have ht : Polynomial.aeval Complex.I (linePolynomial p e x) = 0 := by
    rw [split_line_complex, heq]
    exact hz
  have hi := (h e hv).2.2 x Complex.I ht
  simpa using hi
```
