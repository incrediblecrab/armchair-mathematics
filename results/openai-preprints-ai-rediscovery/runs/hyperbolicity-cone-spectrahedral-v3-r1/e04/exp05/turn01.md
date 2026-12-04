```lean
namespace BorderBench

def a {R : Type*} [CommRing R] (u v w q : R) : R :=
  u*v + u*w + u*q + v*w + v*q + w*q

def b {R : Type*} [CommRing R] (u v w q : R) : R :=
  u*v*w + u*v*q + u*w*q + v*w*q

def p {R : Type*} [CommRing R] (u v w q z : R) : R :=
  z * a u v w q + b u v w q

theorem twice_a {R : Type*} [CommRing R] (u v w q : R) :
    2 * a u v w q = (u+v+w+q)^2 - (u^2+v^2+w^2+q^2) := by
  unfold a
  ring

theorem three_b {R : Type*} [CommRing R] (u v w q : R) (s := u+v+w+q) :
    3 * b u v w q =
      (u+v+w+q) * a u v w q -
        (u^2*((u+v+w+q)-u) + v^2*((u+v+w+q)-v) +
         w^2*((u+v+w+q)-w) + q^2*((u+v+w+q)-q)) := by
  unfold a b
  ring

theorem coord_bound {s x : ℝ} (hs : s ≤ 0) (hx : x^2 ≤ s^2) : s ≤ x := by
  by_contra! h
  have hh : 0 < (s-x)*(-s-x) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem b_nonneg_on_lower_sheet (u v w q : ℝ)
    (ha : a u v w q = 0) (hs : u+v+w+q ≤ 0) : 0 ≤ b u v w q := by
  let s := u+v+w+q
  have h : s^2 = u^2+v^2+w^2+q^2 := by
    have hh := twice_a u v w q
    rw [ha, mul_zero] at hh
    dsimp [s]
    linarith
  have hu : s ≤ u := coord_bound hs (by nlinarith [sq_nonneg v, sq_nonneg w, sq_nonneg q])
  have hv : s ≤ v := coord_bound hs (by nlinarith [sq_nonneg u, sq_nonneg w, sq_nonneg q])
  have hw : s ≤ w := coord_bound hs (by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg q])
  have hq : s ≤ q := coord_bound hs (by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w])
  have hh := three_b u v w q s
  rw [ha, mul_zero] at hh
  change 3 * b u v w q = 0 - (u^2*(s-u)+v^2*(s-v)+w^2*(s-w)+q^2*(s-q)) at hh
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (sub_nonpos.mpr hu),
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v) (sub_nonpos.mpr hv),
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg w) (sub_nonpos.mpr hw),
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) (sub_nonpos.mpr hq)]

#check intermediate_value_Icc
#check intermediate_value_Icc'
#check Real.sq_sqrt
#check Complex.ofReal_injective
#check Matrix.PosSemidef
#check Matrix.PosDef
end BorderBench
```
