```lean
namespace SixfoldTransitivity

@[ext] structure Pt (R : Type*) where
  x : R
  y : R
  z : R
  h : R
  t : R
  u : R
  v : R

variable {R : Type*} [CommRing R]

def a (p : Pt R) := p.x*p.z - p.y^2
def b (p : Pt R) := p.x*p.h^2 - 2*p.y*p.z*p.h + p.z^3
def rho (p : Pt R) := p.x*p.h - p.y*p.z
def equation (p : Pt R) := a p*p.u + b p*p.v - p.t - rho p*p.t^2

private def us (s : R) (p : Pt R) : Pt R :=
  {p with t := p.t + a p*s, u := p.u + s*(1 + rho p*(2*p.t + a p*s))}

private def vs (s : R) (p : Pt R) : Pt R :=
  {p with t := p.t + b p*s, v := p.v + s*(1 + rho p*(2*p.t + b p*s))}

private def cub (s : R) (p : Pt R) : Pt R :=
  {p with
    y := p.y + p.x*s
    z := p.z + 2*p.y*s + p.x*s^2
    h := p.h + 3*p.z*s + 3*p.y*s^2 + p.x*s^3
    u := p.u + s*(2*p.t^2 - (4*p.h + 6*p.z*s + 4*p.y*s^2 + p.x*s^3)*p.v)}

private def hs (s : R) (p : Pt R) : Pt R :=
  {p with h := p.h + a p*s,
          u := p.u + s*(p.x*p.t^2 - (2*rho p + p.x*a p*s)*p.v)}

private def bs (s : R) (p : Pt R) : Pt R :=
  let k := b p*s
  {p with
    x := p.x + 2*p.z*k
    y := p.y + p.h*k
    v := p.v + s*(p.z*p.h*p.t^2 - (2*(p.z^2-p.y*p.h)-p.h^2*k)*p.u)}

private def K (p : Pt R) := p.z*p.u + p.h^2*p.v - p.h*p.t^2
private def B (p : Pt R) :=
  p.v*p.z^3 + p.y*p.z*(p.t^2-2*p.h*p.v) - p.y^2*p.u - p.t

private theorem split_eq (p : Pt R) : equation p = p.x*K p + B p := by
  simp only [equation, a, b, rho, K, B]
  ring

private def diff (h y v z t k i j : R) : R :=
  v*i*((z+k*i)^2 + (z+k*i)*z + z^2) +
  y*(i*((t+k*j)^2-2*h*v) + z*j*(2*t+k*j)) - j

private def shift (k i j : R) (p : Pt R) : Pt R :=
  {p with x := p.x - diff p.h p.y p.v p.z p.t k i j,
          z := p.z + k*i, t := p.t + k*j}

private theorem B_shift (k i j : R) (p : Pt R) :
    B (shift k i j p) = B p + k*diff p.h p.y p.v p.z p.t k i j := by
  simp only [B, shift, diff]
  ring

set_option maxHeartbeats 1500000 in
private theorem shift_add (k i j c d : R) (p : Pt R) :
    shift k c d (shift k i j p) = shift k (i+c) (j+d) p := by
  apply Pt.ext <;> simp only [shift, diff] <;> ring

private def dz (s : R) (p : Pt R) := p.h*s*(2*p.t + K p*(s*p.u))
private def extra (s : R) (p : Pt R) := shift (K p) (dz s p) (s*p.u) p

private theorem K_extra (s : R) (p : Pt R) : K (extra s p) = K p := by
  simp only [K, extra, shift, dz]
  ring

private theorem extra_add (s r : R) (p : Pt R) :
    extra (s+r) p = extra r (extra s p) := by
  have hdz : dz (s+r) p = dz s p + dz r (extra s p) := by
    simp only [dz, K_extra]
    change _ = _ + p.h*r*(2*(p.t + K p*(s*p.u)) + K p*(r*p.u))
    ring
  calc
    _ = shift (K p) (dz s p + dz r (extra s p)) (s*p.u + r*p.u) p := by
      change shift (K p) (dz (s+r) p) ((s+r)*p.u) p = _
      rw [hdz, add_mul]
    _ = shift (K p) (dz r (extra s p)) (r*p.u) (extra s p) :=
      (shift_add _ _ _ _ _ _).symm
    _ = extra r (extra s p) := by
      change _ = shift (K (extra s p)) _ _ _
      rw [K_extra]; rfl

private theorem extra_preserves (s : R) (p : Pt R) : equation (extra s p) = equation p := by
  rw [split_eq (extra s p), split_eq p, K_extra]
  change (p.x - diff p.h p.y p.v p.z p.t (K p) (dz s p) (s*p.u))*K p +
    B (shift (K p) (dz s p) (s*p.u) p) = _
  rw [B_shift]
  ring

inductive Motion | U | V | Cubic | H | Shear | Extra

def move (m : Motion) (s : R) (p : Pt R) : Pt R :=
  match m with
  | .U => us s p
  | .V => vs s p
  | .Cubic => cub s p
  | .H => hs s p
  | .Shear => bs s p
  | .Extra => extra s p

theorem move_zero (m : Motion) (p : Pt R) : move m 0 p = p := by
  cases m <;> apply Pt.ext <;> simp [move, us, vs, cub, hs, bs, extra, shift, dz, diff]

set_option maxHeartbeats 4000000 in
theorem move_add (m : Motion) (s r : R) (p : Pt R) :
    move m (s+r) p = move m r (move m s p) := by
  cases m
  all_goals first
    | exact extra_add s r p
    | apply Pt.ext <;> simp only [move, us, vs, cub, hs, bs, a, b, rho] <;> ring

set_option maxHeartbeats 4000000 in
theorem move_preserves (m : Motion) (s : R) (p : Pt R) :
    equation (move m s p) = equation p := by
  cases m
  all_goals first
    | exact extra_preserves s p
    | simp only [move, equation, us, vs, cub, hs, bs, a, b, rho] <;> ring

inductive Walk : Pt ℂ → Pt ℂ → Prop where
  | nil (p) : Walk p p
  | step (m : Motion) (s : ℂ) {p q} : Walk (move m s p) q → Walk p q

def center : Pt ℂ := ⟨1,0,1,0,0,0,0⟩

private def BaseOK (x y z h : ℂ) : Prop :=
  ∀ t u v : ℂ, equation (Pt.mk x y z h t u v) = 0 →
    Walk (Pt.mk x y z h t u v) center

private theorem atBase (p : Pt ℂ) (H : BaseOK p.x p.y p.z p.h)
    (he : equation p = 0) : Walk p center := H p.t p.u p.v he

private theorem canonical : BaseOK 1 0 1 0 := by
  intro t u v he
  have ht : t = u+v := by
    simp only [equation, a, b, rho] at he
    linear_combination -he
  subst t
  apply Walk.step .U (-u)
  apply Walk.step .V (-v)
  have E : move .V (-v) (move .U (-u) (Pt.mk 1 0 1 0 (u+v) u v)) = center := by
    apply Pt.ext <;> simp only [move, us, vs, center, a, b, rho] <;> ring
  rw [E]
  exact .nil _

private theorem viaC {x y z h : ℂ} (s : ℂ)
    (H : BaseOK x (y+x*s) (z+2*y*s+x*s^2) (h+3*z*s+3*y*s^2+x*s^3)) :
    BaseOK x y z h := by
  intro t u v he
  let p := Pt.mk x y z h t u v
  exact .step .Cubic s (atBase (cub s p) H ((move_preserves .Cubic s p).trans he))

private theorem viaH {x y z h h' : ℂ} (ha : x*z-y^2 ≠ 0) (H : BaseOK x y z h') :
    BaseOK x y z h := by
  intro t u v he
  let p := Pt.mk x y z h t u v
  let s := (h'-h)/(x*z-y^2)
  apply Walk.step .H s
  apply atBase _ ?_ ((move_preserves .H s p).trans he)
  change BaseOK x y z (h+(x*z-y^2)*s)
  have E : h+(x*z-y^2)*s = h' := by dsimp [s]; field_simp [ha] <;> ring
  rwa [E]

private theorem viaX {x x' y z : ℂ} (hz : z ≠ 0) (H : BaseOK x' y z 0) :
    BaseOK x y z 0 := by
  intro t u v he
  let p := Pt.mk x y z 0 t u v
  let s := (x'-x)/(2*z*z^3)
  apply Walk.step .Shear s
  apply atBase _ ?_ ((move_preserves .Shear s p).trans he)
  change BaseOK (x+2*z*(b p*s)) (y+0*(b p*s)) z 0
  have hb : b p = z^3 := by simp [b,p]
  have E : x+2*z*(z^3*s) = x' := by dsimp [s]; field_simp [hz] <;> ring
  rwa [hb, E, zero_mul, add_zero]

private theorem genericBase (x y z : ℂ) (hy : y ≠ 0) (hz : z ≠ 0) : BaseOK x y z 0 := by
  apply viaX (x' := 0) hz
  let s := (2-z)/(2*y)
  apply viaC s
  have E : z+2*y*s+0*s^2 = 2 := by dsimp [s]; field_simp [hy] <;> ring
  rw [E]
  simp only [zero_mul, add_zero]
  apply viaH (h' := 0) (by simpa using pow_ne_zero 2 hy)
  apply viaX (x' := y^2) (by norm_num)
  apply viaC (-1/y)
  have E₁ : y+y^2*(-1/y) = 0 := by field_simp [hy] <;> ring
  have E₂ : (2:ℂ)+2*y*(-1/y)+y^2*(-1/y)^2 = 1 := by field_simp [hy] <;> ring
  rw [E₁,E₂]
  apply viaH (h' := 0) (by simpa using pow_ne_zero 2 hy)
  exact viaX one_ne_zero canonical

private theorem fromA {x y z h : ℂ} (ha : x*z-y^2 ≠ 0) : BaseOK x y z h := by
  obtain ⟨s, hprod⟩ : ∃ s : ℂ, (y+x*s)*(z+2*y*s+x*s^2) ≠ 0 := by
    by_contra! H
    have hx₂ : x^2 = 0 := by
      linear_combination (1/6 : ℂ) * (H 2 - 3 * H 1 + 3 * H 0 - H (-1))
    have hx : x = 0 := by simpa using hx₂
    have E₁ := H 1
    have E₀ := H 0
    rw [hx] at E₁ E₀
    have hy₂ : y^2 = 0 := by linear_combination (1/2 : ℂ) * (E₁ - E₀)
    exact ha (by simp [hx,hy₂])
  apply viaC s
  apply viaH (h' := 0)
  · rwa [show x*(z+2*y*s+x*s^2)-(y+x*s)^2 = x*z-y^2 by ring]
  · exact genericBase _ _ _ (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod)

private theorem fromB (p : Pt ℂ) (hb : b p ≠ 0) (he : equation p = 0) : Walk p center := by
  obtain ⟨k,hk⟩ : ∃ k : ℂ, a p + 2*(p.z^2-p.y*p.h)*k - p.h^2*k^2 ≠ 0 := by
    by_contra! H
    have hh₂ : p.h^2 = 0 := by
      linear_combination (-1/2 : ℂ) * (H 1 + H (-1) - 2 * H 0)
    have hh : p.h = 0 := by simpa using hh₂
    have E₁ := H 1
    have E₀ := H 0
    rw [hh] at E₁ E₀
    have hz₂ : p.z^2 = 0 := by linear_combination (1/2 : ℂ) * (E₁ - E₀)
    have hz : p.z = 0 := by simpa using hz₂
    exact hb (by simp [b,hh,hz])
  let s := k/b p
  have hbs : b p*s = k := by dsimp [s]; field_simp
  apply Walk.step .Shear s
  apply atBase _ (fromA ?_) ((move_preserves .Shear s p).trans he)
  change a (bs s p) ≠ 0
  have E : a (bs s p) = a p + 2*(p.z^2-p.y*p.h)*k - p.h^2*k^2 := by
    simp only [bs, a, hbs]
    ring
  rwa [E]

private theorem fromTwist (x y z h : ℂ) (hz : z ≠ 0)
    (he : equation (Pt.mk x y z h 0 1 0) = 0) : Walk (Pt.mk x y z h 0 1 0) center := by
  let p := Pt.mk x y z h 0 1 0
  obtain ⟨s,hs'⟩ : ∃ s : ℂ, a (extra s p) ≠ 0 := by
    by_contra! H
    have D (s : ℂ) : a (extra s p) - a (extra (-s) p) = 2*s*(z+h*z^2*s^2) := by
      simp only [p,a,extra,shift,K,dz,diff]
      ring
    have E (s : ℂ) : 0 = 2*s*(z+h*z^2*s^2) := by simpa only [H, sub_self] using D s
    apply hz
    linear_combination (1/12 : ℂ) * (E 2 - 8 * E 1)
  exact .step .Extra s (atBase (extra s p) (fromA hs') ((move_preserves .Extra s p).trans he))

private theorem fromZero (p : Pt ℂ) (ha : a p = 0) (hb : b p = 0)
    (ht : p.t = 0) : Walk p center := by
  apply Walk.step .U (1-p.u)
  have E₁ : move .U (1-p.u) p = Pt.mk p.x p.y p.z p.h 0 1 p.v := by
    apply Pt.ext <;> simp [move,us,ha,ht] <;> ring
  rw [E₁]
  let q := Pt.mk p.x p.y p.z p.h 0 1 p.v
  apply Walk.step .V (-p.v)
  have hqb : b q = 0 := hb
  have E₂ : move .V (-p.v) q = Pt.mk p.x p.y p.z p.h 0 1 0 := by
    apply Pt.ext <;> simp only [move, vs, hqb] <;> simp [q]
  change Walk (move .V (-p.v) q) center
  rw [E₂]
  by_cases hz : p.z = 0
  · have hy : p.y = 0 := by simpa [a,hz] using ha
    rw [hz,hy]
    let o := Pt.mk p.x 0 0 p.h 0 1 0
    apply Walk.step .Extra (1-p.x)
    have E₃ : move .Extra (1-p.x) o = Pt.mk 1 0 0 p.h 0 1 0 := by
      apply Pt.ext <;> simp [move,extra,shift,dz,diff,K,o] <;> ring
    change Walk (move .Extra (1-p.x) o) center
    rw [E₃]
    apply Walk.step .Cubic 1
    have E₄ : move .Cubic 1 (Pt.mk 1 0 0 p.h 0 1 0) = Pt.mk 1 1 1 (p.h+1) 0 1 0 := by
      apply Pt.ext <;> simp [move,cub] <;> ring
    rw [E₄]
    exact fromTwist _ _ _ _ one_ne_zero (by simp [equation,a])
  · apply fromTwist _ _ _ _ hz
    simpa [equation,a] using ha

/-- Every complex point of the sixfold reaches the same point by the six
explicit polynomial additive actions. In particular a rank drop for *all*
locally nilpotent derivations cannot distinguish a special orbit here. -/
theorem sixfold_reaches_center (p : Pt ℂ) (he : equation p = 0) : Walk p center := by
  by_cases ha : a p = 0
  · by_cases hb : b p = 0
    · have hrel : (rho p)^2 = p.x*b p - p.z^2*a p := by
        simp only [a,b,rho]
        ring
      have hr : rho p = 0 := by simpa [ha,hb] using hrel
      exact fromZero p ha hb (by simpa [equation,ha,hb,hr] using he)
    · exact fromB p hb he
  · exact atBase p (fromA ha) he

private theorem walk_append {p q r : Pt ℂ} (H : Walk p q) (G : Walk q r) : Walk p r := by
  induction H with
  | nil => exact G
  | step m s _ ih => exact .step m s (ih G)

private theorem walk_reverse {p q : Pt ℂ} (H : Walk p q) : Walk q p := by
  induction H with
  | nil => exact .nil _
  | @step m s p q _ ih =>
    apply walk_append ih
    apply Walk.step m (-s)
    rw [← move_add, add_neg_cancel, move_zero]
    exact .nil _

theorem sixfold_actions_transitive (p q : Pt ℂ) (hp : equation p = 0) (hq : equation q = 0) :
    Walk p q :=
  walk_append (sixfold_reaches_center p hp) (walk_reverse (sixfold_reaches_center q hq))

end SixfoldTransitivity
```
