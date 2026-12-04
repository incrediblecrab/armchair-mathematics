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
  have hr : radical (x^a * y^b * z^c) ∣ (x*y*z)^N :=
    (radical_dvd_self _).trans h
  have hsf : Squarefree (radical (x^a * y^b * z^c)) := by
    first | exact squarefree_radical _ | exact?
  first
  | exact hsf.isRadical _ _ hr
  | exact hsf.isRadical _ hr
  | exact hsf.dvd_of_dvd_pow hr
  | exact (hsf.dvd_pow_iff_dvd.mp hr)
  | exact?

theorem no_nonconstant_power_triple {k : Type*} [Field k] [CharZero k]
    (x y z : k[X]) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : b*c + c*a + a*b ≤ a*b*c)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : IsCoprime x y)
    (hzero : x^a + y^b + z^c = 0) :
    x.natDegree = 0 ∧ y.natDegree = 0 ∧ z.natDegree = 0 := by
  classical
  have hcop : IsCoprime (x^a) (y^b) := by
    first | exact hxy.pow _ _ | exact (hxy.pow_left _).pow_right _ | exact?
  rcases Polynomial.abc (pow_ne_zero _ hx) (pow_ne_zero _ hy) (pow_ne_zero _ hz)
      hcop hzero with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · have hd := Polynomial.natDegree_le_of_dvd (radical_power_triple_dvd x y z a b c)
        (mul_ne_zero (mul_ne_zero hx hy) hz)
    rw [Polynomial.natDegree_mul (mul_ne_zero hx hy) hz, Polynomial.natDegree_mul hx hy] at hd
    simp only [Polynomial.natDegree_pow, Nat.mul_comm x.natDegree a,
      Nat.mul_comm y.natDegree b, Nat.mul_comm z.natDegree c] at h₁ h₂ h₃
    let M := max (max (a*x.natDegree) (b*y.natDegree)) (c*z.natDegree)
    have hcap := degree_cap ha hb hc hs (M := M)
      (u := x.natDegree) (v := y.natDegree) (w := z.natDegree)
      (by dsimp [M]; omega) (by dsimp [M]; omega) (by dsimp [M]; omega)
    dsimp [M] at hcap
    omega
  · have hzdeg (p : k[X]) (hp : p.derivative = 0) : p.natDegree = 0 := by
      have he : p = Polynomial.C (p.coeff 0) := by
        first
        | exact Polynomial.eq_C_of_derivative_eq_zero hp
        | ext i
          cases i with
          | zero => simp
          | succ i =>
            have h := congrArg (fun q : k[X] => q.coeff i) hp
            simpa [Polynomial.coeff_derivative, ← Nat.cast_succ] using h
      conv_lhs => rw [he]
      exact Polynomial.natDegree_C _
    simpa [Polynomial.natDegree_pow, ha.ne', hb.ne', hc.ne'] using
      And.intro (hzdeg _ h₁) (And.intro (hzdeg _ h₂) (hzdeg _ h₃))

example (x y z : ℂ[X]) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hs : x^3 + y^3 + z^3 = 0) :
    x.natDegree = 0 ∧ y.natDegree = 0 ∧ z.natDegree = 0 :=
  no_nonconstant_power_triple x y z 3 3 3 (by decide) (by decide) (by decide)
    (by decide) hx hy hz hxy hs

end ConeABC
```
