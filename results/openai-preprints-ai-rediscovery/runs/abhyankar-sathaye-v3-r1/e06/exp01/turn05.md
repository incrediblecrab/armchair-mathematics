```lean
namespace ConeABC

open scoped Polynomial
open UniqueFactorizationMonoid

theorem degree_cap {a b c u v w M : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : b*c + c*a + a*b ≤ a*b*c)
    (hu : a*u ≤ M) (hv : b*v ≤ M) (hw : c*w ≤ M) : u+v+w ≤ M := by
  have H : (u+v+w)*(a*b*c) ≤ M*(a*b*c) := calc
    (u+v+w)*(a*b*c) = (a*u)*(b*c) + (b*v)*(c*a) + (c*w)*(a*b) := by ring
    _ ≤ M*(b*c) + M*(c*a) + M*(a*b) := by gcongr
    _ = M*(b*c + c*a + a*b) := by ring
    _ ≤ M*(a*b*c) := Nat.mul_le_mul_left M hs
  by_contra! h
  exact (not_lt_of_ge H) (Nat.mul_lt_mul_of_pos_right h (by positivity))

theorem radical_power_triple_dvd {k : Type*} [Field k] [DecidableEq k]
    (x y z : k[X]) (a b c : ℕ) :
    radical (x^a * y^b * z^c) ∣ x*y*z := by
  classical
  let N := a+b+c
  have h : x^a * y^b * z^c ∣ (x*y*z)^N := by
    simp only [mul_pow]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow x (by dsimp [N]; omega))
      (pow_dvd_pow y (by dsimp [N]; omega))) (pow_dvd_pow z (by dsimp [N]; omega))
  have hr : radical (x^a * y^b * z^c) ∣ (x*y*z)^N := radical_dvd_self.trans h
  have hsf : Squarefree (radical (x^a * y^b * z^c)) := squarefree_radical
  first
  | exact hsf.isRadical _ _ hr
  | exact hsf.isRadical _ hr
  | exact hsf.dvd_of_dvd_pow hr
  | exact hsf.dvd_pow_iff_dvd.mp hr
  | exact?

theorem no_nonconstant_power_triple {k : Type*} [Field k] [CharZero k]
    (x y z : k[X]) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : b*c + c*a + a*b ≤ a*b*c)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : IsCoprime x y)
    (hzero : x^a + y^b + z^c = 0) :
    x.natDegree = 0 ∧ y.natDegree = 0 ∧ z.natDegree = 0 := by
  classical
  have hcop : IsCoprime (x^a) (y^b) := hxy.pow
  rcases Polynomial.abc (pow_ne_zero _ hx) (pow_ne_zero _ hy) (pow_ne_zero _ hz)
      hcop hzero with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · have hd := Polynomial.natDegree_le_of_dvd (radical_power_triple_dvd x y z a b c)
        (mul_ne_zero (mul_ne_zero hx hy) hz)
    rw [Polynomial.natDegree_mul (mul_ne_zero hx hy) hz, Polynomial.natDegree_mul hx hy] at hd
    simp only [Polynomial.natDegree_pow] at h₁ h₂ h₃
    let M := max (max (a*x.natDegree) (b*y.natDegree)) (c*z.natDegree)
    have hcap := degree_cap ha hb hc hs (M := M)
      (u := x.natDegree) (v := y.natDegree) (w := z.natDegree)
      (by dsimp [M]; omega) (by dsimp [M]; omega) (by dsimp [M]; omega)
    dsimp [M] at hcap
    omega
  · have hzdeg (p : k[X]) (hp : p.derivative = 0) : p.natDegree = 0 := by
      have he : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hp
      conv_lhs => rw [he]
      exact Polynomial.natDegree_C _
    simpa [Polynomial.natDegree_pow, ha.ne', hb.ne', hc.ne'] using
      And.intro (hzdeg _ h₁) (And.intro (hzdeg _ h₂) (hzdeg _ h₃))

theorem coprime_of_unimodular_power_triple {R : Type*} [CommRing R]
    (x y z u v w : R) (a b c : ℕ)
    (hunit : u*x + v*y + w*z = 1)
    (hzero : x^(a+1) + y^(b+1) + z^c = 0) :
    IsCoprime x y := by
  have lift (n : ℕ) : ∃ s t : R, s*x + t*y + (w*z)^n = 1 := by
    induction n with
    | zero => exact ⟨0, 0, by simp⟩
    | succ n ih =>
      obtain ⟨s, t, hst⟩ := ih
      refine ⟨s + (w*z)^n*u, t + (w*z)^n*v, ?_⟩
      rw [pow_succ]
      linear_combination hst + (w*z)^n * hunit
  obtain ⟨s, t, hst⟩ := lift c
  rw [mul_pow] at hst
  rw [pow_succ x a, pow_succ y b] at hzero
  refine ⟨s - w^c*x^a, t - w^c*y^b, ?_⟩
  linear_combination hst - w^c * hzero

theorem cubic_orbit_constant (x y z : ℂ[X]) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hu : ∃ u v w : ℂ[X], u*x + v*y + w*z = 1) (hs : x^3 + y^3 + z^3 = 0) :
    x.natDegree = 0 ∧ y.natDegree = 0 ∧ z.natDegree = 0 := by
  obtain ⟨u, v, w, h⟩ := hu
  exact no_nonconstant_power_triple x y z 3 3 3 (by decide) (by decide) (by decide)
    (by decide) hx hy hz (coprime_of_unimodular_power_triple x y z u v w 2 2 3 h hs) hs

end ConeABC
```
