```lean
namespace SixfoldEscape

open MvPolynomial

@[ext] structure Pt (R : Type*) where
  x : R
  y : R
  z : R
  h : R
  u : R
  v : R
  t : R

variable {R : Type*} [CommRing R]

private def a (p : Pt R) := p.x * p.z - p.y ^ 2
private def r (p : Pt R) := p.x * p.h - p.y * p.z

def equation (p : Pt R) : R :=
  a p * p.u + (p.x * p.h ^ 2 - 2 * p.y * p.z * p.h + p.z ^ 3) * p.v -
    p.t - r p * p.t ^ 2

private def k (p : Pt R) := p.z * p.u + p.h ^ 2 * p.v - p.h * p.t ^ 2

private def g (p : Pt R) :=
  p.y ^ 2 * p.u + 2 * p.y * p.z * p.h * p.v - p.z ^ 3 * p.v +
    p.t - p.y * p.z * p.t ^ 2

private theorem factor (p : Pt R) : equation p = p.x * k p - g p := by
  unfold equation a r k g
  ring

private def inc (y h v z t b d e : R) :=
  d + 2*y*h*v*e - v*e*(3*z^2 + 3*z*b*e + (b*e)^2) -
    y*(e*(t+b*d)^2 + z*d*(2*t+b*d))

private def shift (b d e : R) (p : Pt R) : Pt R :=
  { p with
    x := p.x + inc p.y p.h p.v p.z p.t b d e
    z := p.z + b*e
    t := p.t + b*d }

private theorem g_shift (b d e : R) (p : Pt R) :
    g (shift b d e p) = g p + b * inc p.y p.h p.v p.z p.t b d e := by
  simp only [g, shift, inc]
  ring

private theorem shift_add (b d e d' e' : R) (p : Pt R) :
    shift b d' e' (shift b d e p) = shift b (d+d') (e+e') p := by
  apply Pt.ext <;> simp only [shift, inc] <;> ring

private def dz (s : R) (p : Pt R) :=
  p.h * s * (2*p.t + k p * (p.u*s))

private def hor (s : R) (p : Pt R) := shift (k p) (p.u*s) (dz s p) p

private theorem k_hor (s : R) (p : Pt R) : k (hor s p) = k p := by
  change (p.z + k p * dz s p) * p.u + p.h^2*p.v -
    p.h*(p.t + k p * (p.u*s))^2 = p.z*p.u + p.h^2*p.v - p.h*p.t^2
  unfold dz
  ring

private theorem eq_hor (s : R) (p : Pt R) : equation (hor s p) = equation p := by
  rw [factor (hor s p), factor p, k_hor]
  change (p.x + inc p.y p.h p.v p.z p.t (k p) (p.u*s) (dz s p)) * k p -
    g (shift (k p) (p.u*s) (dz s p) p) = _
  rw [g_shift]
  ring

private theorem dz_add (s t : R) (p : Pt R) :
    dz (s+t) p = dz s p + dz t (hor s p) := by
  simp only [dz, k_hor]
  change p.h*(s+t)*(2*p.t+k p*(p.u*(s+t))) =
    p.h*s*(2*p.t+k p*(p.u*s)) +
    p.h*t*(2*(p.t+k p*(p.u*s))+k p*(p.u*t))
  ring

private theorem hor_add (s t : R) (p : Pt R) :
    hor t (hor s p) = hor (s+t) p := by
  change shift (k (hor s p)) (p.u*t) (dz t (hor s p))
    (shift (k p) (p.u*s) (dz s p) p) =
    shift (k p) (p.u*(s+t)) (dz (s+t) p) p
  rw [k_hor, shift_add, mul_add p.u s t, dz_add s t p]

private theorem hor_zero (p : Pt R) : hor 0 p = p := by
  cases p
  simp [hor, shift, inc, dz]

private def vert (s : R) (p : Pt R) : Pt R :=
  { p with
    u := p.u + s*(1 + 2*r p*p.t) + r p*a p*s^2
    t := p.t + a p*s }

private theorem eq_vert (s : R) (p : Pt R) : equation (vert s p) = equation p := by
  simp only [equation, vert, a, r]
  ring

private theorem vert_add (s t : R) (p : Pt R) :
    vert t (vert s p) = vert (s+t) p := by
  apply Pt.ext <;> simp only [vert, a, r] <;> ring

private theorem vert_zero (p : Pt R) : vert 0 p = p := by
  cases p
  simp [vert]

private def escape (s : R) (p : Pt R) := vert (-1) (hor s (vert 1 (hor (-s) p)))
private def back (s : R) (p : Pt R) := hor s (vert (-1) (hor (-s) (vert 1 p)))

private theorem escape_back (s : R) (p : Pt R) : escape s (back s p) = p := by
  simp [escape, back, hor_add, vert_add, hor_zero, vert_zero]

private theorem back_escape (s : R) (p : Pt R) : back s (escape s p) = p := by
  simp [escape, back, hor_add, vert_add, hor_zero, vert_zero]

private def axis (x u v : R) : Pt R := ⟨x, 0, 0, 0, u, v, 0⟩

private theorem hor_axis (s x u v : R) :
    hor s (axis x u v) = axis (x+u*s) u v := by
  simp [hor, axis, shift, dz, inc, k]

private theorem vert_axis (s x u v : R) :
    vert s (axis x u v) = axis x (u+s) v := by
  simp [vert, axis, a, r]

private theorem escape_axis (s x u v : R) :
    escape s (axis x u v) = axis (x+s) u v := by
  simp only [escape, hor_axis, vert_axis]
  congr 1 <;> ring

private def mp {B : Type*} [CommRing B] (f : R →+* B) (p : Pt R) : Pt B :=
  ⟨f p.x, f p.y, f p.z, f p.h, f p.u, f p.v, f p.t⟩

private theorem mp_two {B : Type*} [CommRing B] (f : R →+* B) : f (2 : R) = 2 := by
  calc
    f (2 : R) = f (1 + 1) := congrArg f (by ring)
    _ = (1 : B) + 1 := by simp only [map_add, map_one]
    _ = 2 := by ring

private theorem mp_three {B : Type*} [CommRing B] (f : R →+* B) : f (3 : R) = 3 := by
  calc
    f (3 : R) = f (2 + 1) := congrArg f (by ring)
    _ = (2 : B) + 1 := by simp only [map_add, mp_two f, map_one]
    _ = 3 := by ring

private theorem mp_hor {B : Type*} [CommRing B] (f : R →+* B) (s : R) (p : Pt R) :
    mp f (hor s p) = hor (f s) (mp f p) := by
  apply Pt.ext <;> simp [mp, hor, shift, dz, inc, k, mp_two f, mp_three f]

private theorem mp_vert {B : Type*} [CommRing B] (f : R →+* B) (s : R) (p : Pt R) :
    mp f (vert s p) = vert (f s) (mp f p) := by
  apply Pt.ext <;> simp [mp, vert, a, r, mp_two f]

private theorem mp_escape {B : Type*} [CommRing B] (f : R →+* B) (s : R) (p : Pt R) :
    mp f (escape s p) = escape (f s) (mp f p) := by
  simp only [escape, mp_vert, mp_hor, map_one, map_neg]

private theorem mp_back {B : Type*} [CommRing B] (f : R →+* B) (s : R) (p : Pt R) :
    mp f (back s p) = back (f s) (mp f p) := by
  simp only [back, mp_vert, mp_hor, map_one, map_neg]

private theorem mp_eqn {B : Type*} [CommRing B] (f : R →+* B) (p : Pt R) :
    f (equation p) = equation (mp f p) := by
  simp [mp, equation, a, r, mp_two f]

private abbrev S (R : Type*) [CommRing R] := MvPolynomial (Fin 7) R

private noncomputable def vars (R : Type*) [CommRing R] : Pt (S R) :=
  ⟨X 0, X 1, X 2, X 3, X 4, X 5, X 6⟩

noncomputable def sixfoldPolynomial (R : Type*) [CommRing R] : MvPolynomial (Fin 7) R :=
  equation (vars R)

private def vec {B : Type*} (p : Pt B) : Fin 7 → B :=
  ![p.x, p.y, p.z, p.h, p.u, p.v, p.t]

private noncomputable def pull (p : Pt (S R)) : S R →ₐ[R] S R := aeval (vec p)

private theorem pull_vars (p : Pt (S R)) : mp (pull p).toRingHom (vars R) = p := by
  apply Pt.ext <;> simp [mp, pull, vars, vec]

private theorem ext_vars (f g : S R →ₐ[R] S R)
    (h : mp f.toRingHom (vars R) = mp g.toRingHom (vars R)) : f = g := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact congrArg Pt.x h
  · exact congrArg Pt.y h
  · exact congrArg Pt.z h
  · exact congrArg Pt.h h
  · exact congrArg Pt.u h
  · exact congrArg Pt.v h
  · exact congrArg Pt.t h

theorem sixfold_ambient_axis_translation (s : R) :
    ∃ E : MvPolynomial (Fin 7) R ≃ₐ[R] MvPolynomial (Fin 7) R,
      E (sixfoldPolynomial R) = sixfoldPolynomial R ∧
      ∀ (x u v : R) (i : Fin 7),
        eval ![x,0,0,0,u,v,0] (E (X i)) = ![x+s,0,0,0,u,v,0] i := by
  let F := pull (escape (C s) (vars R))
  let G := pull (back (C s) (vars R))
  have hF : mp F.toRingHom (vars R) = escape (C s) (vars R) := pull_vars _
  have hG : mp G.toRingHom (vars R) = back (C s) (vars R) := pull_vars _
  have fc : F.toRingHom (C s) = C s := F.commutes s
  have gc : G.toRingHom (C s) = C s := G.commutes s
  have hFG : F.comp G = AlgHom.id R _ := by
    apply ext_vars
    change mp F.toRingHom (mp G.toRingHom (vars R)) = vars R
    rw [hG, mp_back, fc, hF, back_escape]
  have hGF : G.comp F = AlgHom.id R _ := by
    apply ext_vars
    change mp G.toRingHom (mp F.toRingHom (vars R)) = vars R
    rw [hF, mp_escape, gc, hG, escape_back]
  refine ⟨AlgEquiv.ofAlgHom F G hFG hGF, ?_, ?_⟩
  · change F.toRingHom (equation (vars R)) = equation (vars R)
    rw [mp_eqn, hF]
    simp only [escape, eq_vert, eq_hor]
  · intro x u v i
    let ev := MvPolynomial.eval (vec (axis x u v))
    have hv : mp ev (vars R) = axis x u v := by
      apply Pt.ext <;> simp [ev, mp, vars, vec, axis]
    have hc : ev (C s) = s := by simp [ev]
    have h : mp ev (mp F.toRingHom (vars R)) = axis (x+s) u v := by
      rw [hF, mp_escape, hc, hv, escape_axis]
    fin_cases i
    · exact congrArg Pt.x h
    · exact congrArg Pt.y h
    · exact congrArg Pt.z h
    · exact congrArg Pt.h h
    · exact congrArg Pt.u h
    · exact congrArg Pt.v h
    · exact congrArg Pt.t h

-- A single translate of the x-unit chart covers every point missed by the four base charts.
theorem sixfold_chart_cover (K : Type*) [Field K] :
    ∃ E : MvPolynomial (Fin 7) K ≃ₐ[K] MvPolynomial (Fin 7) K,
      E (sixfoldPolynomial K) = sixfoldPolynomial K ∧
      ∀ x y z h u v t : K,
        (x*z-y^2)*u + (x*h^2-2*y*z*h+z^3)*v - t - (x*h-y*z)*t^2 = 0 →
        x ≠ 0 ∨ h ≠ 0 ∨ x*z-y^2 ≠ 0 ∨ x*h^2-2*y*z*h+z^3 ≠ 0 ∨
          eval ![x,y,z,h,u,v,t] (E (X 0)) ≠ 0 := by
  obtain ⟨E, hE, haxis⟩ := sixfold_ambient_axis_translation (1 : K)
  refine ⟨E, hE, ?_⟩
  intro x y z h u v t hp
  by_contra! hbad
  obtain ⟨hx, hh, ha, hb, he⟩ := hbad
  subst x
  subst h
  have hy : y = 0 := by simpa using ha
  subst y
  have hz : z = 0 := by simpa using hb
  subst z
  have ht : t = 0 := by simpa using hp
  subst t
  have h1 : eval ![(0 : K),0,0,0,u,v,0] (E (X 0)) = 1 := by
    simpa using haxis 0 u v 0
  exact one_ne_zero (h1.symm.trans he)

end SixfoldEscape
```
