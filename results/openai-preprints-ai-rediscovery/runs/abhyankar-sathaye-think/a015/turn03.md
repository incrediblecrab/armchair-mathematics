```lean
open scoped Polynomial

private theorem ven_glue_pair {R : Type*} [CommRing R] {a b s t : R}
    (hab : IsCoprime a b) (hst : b * s = a * t) :
    ∃! u : R, a * u = s ∧ b * u = t := by
  obtain ⟨i, j, hij⟩ := hab
  refine ⟨i*s + j*t, ⟨?_, ?_⟩, ?_⟩
  · linear_combination s * hij - j * hst
  · linear_combination t * hij + i * hst
  · rintro u ⟨ha, hb⟩
    linear_combination i * ha + j * hb - u * hij

private theorem ven_recover_last {R : Type*} [CommRing R]
    (x v w z c ci q : R) (hc : ci*c = 1)
    (h : x^3*z = x^2*v - (c-x*q)*(v^2+(c-x*q)*w)) :
    ∃! u : R,
      let y := c-x*q
      let p := y*u+z^2
      x*z+y*p = v ∧ x^2*u-2*x*z*p-y*p^2 = w := by
  let y := c-x*q
  have hcop : IsCoprime (x^2) y := by
    refine ⟨(ci*q)^2, ci^2*(c+x*q), ?_⟩
    calc
      _ = (ci*c)^2 := by dsimp only [y]; ring
      _ = 1 := by rw [hc]; simp
  change x^3*z = x^2*v-y*(v^2+y*w) at h
  obtain ⟨p, ⟨hxp, hyp⟩, hpuniq⟩ :=
    ven_glue_pair (s := v^2+y*w) (t := v-x*z) hcop (by linear_combination h)
  have he : v-y*p = x*z := by linear_combination -hyp
  have hnext : y*(w+2*v*p-y*p^2) = x^2*(p-z^2) := calc
    _ = (v^2+y*w) - (v-y*p)^2 := by ring
    _ = _ := by rw [← hxp, he]; ring
  obtain ⟨u, ⟨hxu, hyu⟩, huuniq⟩ := ven_glue_pair hcop hnext
  have hpu : y*u+z^2 = p := by linear_combination hyu
  have hv : x*z+y*p = v := by linear_combination hyp
  refine ⟨u, ?_, ?_⟩
  · change x*z+y*(y*u+z^2) = v ∧ x^2*u-2*x*z*(y*u+z^2)-y*(y*u+z^2)^2 = w
    rw [hpu]
    exact ⟨hv, by linear_combination hxu - 2*p*hv⟩
  · intro u' hu'
    let p' := y*u'+z^2
    change x*z+y*p' = v ∧ x^2*u'-2*x*z*p'-y*p'^2 = w at hu'
    obtain ⟨hv', hw'⟩ := hu'
    have hpp : p' = p := by
      apply hpuniq
      constructor
      · rw [← hv', ← hw']
        dsimp only [p']
        ring
      · linear_combination hv'
    apply huuniq
    rw [← hpp]
    exact ⟨by linear_combination hw' + 2*p'*hv', by dsimp only [p']; ring⟩

private theorem ven_lift_linear_center {K : Type*} [CommRing K]
    (x a ai b : K) (ha : a*ai = 1) (P : K[X]) (m : ℕ) :
    ∃ h d : K, ∃ S : K[X],
      Polynomial.C b + Polynomial.C a * Polynomial.X + Polynomial.C x * P =
        Polynomial.C (x^m*d) + (Polynomial.X-Polynomial.C h) *
          (Polynomial.C a+Polynomial.C x*S) := by
  have diff (h : K) :
      Polynomial.X-Polynomial.C h ∣ P-Polynomial.C (P.eval h) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    change (P-Polynomial.C (P.eval h)).eval h = 0
    simp
  have lift (n : ℕ) : ∃ h : K, x^n ∣ b+a*h+x*P.eval h := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨h, j, hj⟩ := ih
      let h' := h-ai*(x^n*j)
      obtain ⟨S, hS⟩ := diff h
      have e := congrArg (Polynomial.eval h') hS
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X] at e
      refine ⟨h', -(ai*j*S.eval h'), ?_⟩
      calc
        b+a*h'+x*P.eval h' =
            (b+a*h+x*P.eval h) - (a*ai)*(x^n*j) + x*(h'-h)*S.eval h' := by
              dsimp only [h'] at e ⊢
              linear_combination x*e
        _ = _ := by rw [hj, ha, pow_succ]; dsimp only [h']; ring
  obtain ⟨h, d, hd⟩ := lift m
  obtain ⟨S, hS⟩ := diff h
  refine ⟨h,d,S,?_⟩
  rw [← hd]
  simp only [map_add, map_mul]
  linear_combination Polynomial.C x * hS

set_option maxHeartbeats 1500000 in
/-- On a unit level of `F = y + x Q(x,v,w)`, fixing `x` and `v` leaves
one free parameter. The same chart works over every test algebra, including
ones in which the image of `x` is a zero divisor. The coefficients of `Q`
here are in the base ring, so they can already depend on `x` and `v`. -/
theorem venereau_unit_level_universal_line
    {K : Type} [CommRing K] (x v : K) (c : Kˣ) (Q : K[X]) :
    ∃ h d : K, ∃ S : K[X], ∀ (R : Type) [CommRing R] (f : K →+* R),
      let a := f (-(c : K)^2)
      let W := fun t : R => f h + (f x)^3*t
      let Z := fun t : R => f d + (a + f x*S.eval₂ f (W t))*t
      let Y := fun t : R => f (c : K) - f x*Q.eval₂ f (W t)
      (∀ t : R, ∃! u : R,
        let p := Y t*u+(Z t)^2
        f x*Z t + Y t*p = f v ∧
          (f x)^2*u-2*f x*Z t*p-Y t*p^2 = W t) ∧
      (∀ y z u : R,
        let p := y*u+z^2
        let w := (f x)^2*u-2*f x*z*p-y*p^2
        y + f x*Q.eval₂ f w = f (c : K) → f x*z+y*p = f v →
          ∃! t : R, W t = w ∧ Z t = z) := by
  let ci : K := ↑c⁻¹
  have hc : ci*(c : K) = 1 := c.inv_mul
  let a : K := -(c : K)^2
  let ai : K := -ci^2
  let b : K := -(c : K)*v^2
  have ha : a*ai = 1 := calc
    _ = (ci*(c : K))^2 := by dsimp only [a,ai]; ring
    _ = 1 := by rw [hc]; simp
  let B : K[X] := Polynomial.C (x*v) + Q*Polynomial.C (v^2) +
    Polynomial.C (2*(c : K))*Q*Polynomial.X - Polynomial.C x*Q^2*Polynomial.X
  let Y₀ : K[X] := Polynomial.C (c : K)-Polynomial.C x*Q
  let G : K[X] := Polynomial.C (x^2*v) - Y₀*(Polynomial.C (v^2)+Y₀*Polynomial.X)
  have hG : G = Polynomial.C b + Polynomial.C a*Polynomial.X + Polynomial.C x*B := by
    dsimp only [G,Y₀,B,b,a]
    simp only [map_neg,map_mul,map_pow,map_ofNat]
    ring
  obtain ⟨h,d,S,hcenter⟩ := ven_lift_linear_center x a ai b ha B 3
  have hpoly := hG.trans hcenter
  refine ⟨h,d,S,?_⟩
  intro R inst f
  let L := fun w : R => f a + f x*S.eval₂ f w
  let W := fun t : R => f h+(f x)^3*t
  let Z := fun t : R => f d+L (W t)*t
  let Y := fun t : R => f (c : K)-f x*Q.eval₂ f (W t)
  have spec (w : R) :
      (f x)^2*f v - (f (c : K)-f x*Q.eval₂ f w)*
        ((f v)^2+(f (c : K)-f x*Q.eval₂ f w)*w) =
      (f x)^3*f d+(w-f h)*L w := by
    have e := congrArg (Polynomial.eval₂ f w) hpoly
    simpa only [G,Y₀,L,Polynomial.eval₂_sub,Polynomial.eval₂_mul,
      Polynomial.eval₂_add,Polynomial.eval₂_C,Polynomial.eval₂_X,map_pow,map_mul] using e
  have hci : f ci*f (c : K) = 1 := by rw [← map_mul,hc,map_one]
  constructor
  · intro t
    apply ven_recover_last (f x) (f v) (W t) (Z t) (f (c : K)) (f ci)
      (Q.eval₂ f (W t)) hci
    rw [spec]
    dsimp only [W,Z]
    ring
  · intro y z u p w hy hv
    have hy' : f (c : K)-f x*Q.eval₂ f w = y := by linear_combination -hy
    have he : (f x)^3*z = (f x)^3*f d+(w-f h)*L w := by
      rw [← spec, hy', ← hv]
      dsimp only [w,p]
      ring
    have hcop₁ : IsCoprime (f x) (L w) := by
      refine ⟨-(f ai*S.eval₂ f w), f ai, ?_⟩
      calc
        _ = f (a*ai) := by dsimp only [L]; rw [map_mul]; ring
        _ = 1 := by rw [ha,map_one]
    have hcop : IsCoprime ((f x)^3) (L w) := by
      first | exact hcop₁.pow_left | exact hcop₁.pow_left 3 | exact?
    obtain ⟨t, ⟨htx,htL⟩, huniq⟩ := ven_glue_pair
      (s := w-f h) (t := z-f d) hcop (by linear_combination -he)
    have hWt : W t = w := by dsimp only [W]; linear_combination htx
    refine ⟨t, ⟨hWt, ?_⟩, ?_⟩
    · change f d + L (W t)*t = z
      rw [hWt]
      linear_combination htL
    · rintro t' ⟨hw',hz'⟩
      change W t' = w at hw'
      change f d+L (W t')*t' = z at hz'
      rw [hw'] at hz'
      dsimp only [W] at hw'
      exact huniq t' ⟨by linear_combination hw', by linear_combination hz'⟩
```
