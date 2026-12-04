```lean
namespace SixfoldChart
open MvPolynomial
noncomputable section

abbrev S := MvPolynomial (Fin 7) ℂ

section Points
variable {K : Type} [CommRing K]

def aa (s : Fin 7 → K) := s 0 * s 2 - s 1 ^ 2
def bb (s : Fin 7 → K) := s 0 * s 3 ^ 2 - 2 * s 1 * s 2 * s 3 + s 2 ^ 3
def rr (s : Fin 7 → K) := s 0 * s 3 - s 1 * s 2
def cc (s : Fin 7 → K) (t : K) := 1 + rr s * t
def dd (s : Fin 7 → K) (t : K) := 1 - rr s * t
def pp (s : Fin 7 → K) (t : K) := s 2 ^ 2 * t ^ 2
def qq (s : Fin 7 → K) (t : K) := -s 0 * t ^ 2

theorem certificate (s : Fin 7 → K) (t : K) :
    cc s t * dd s t = 1 + aa s * pp s t + bb s * qq s t := by
  unfold cc dd rr aa bb pp qq
  ring

def rel (s : Fin 7 → K) := aa s * s 5 + bb s * s 6 - cc s (s 4) * s 4
def tau (s : Fin 7 → K) := aa s * s 4 + bb s * s 5
def fwAt (s : Fin 7 → K) (t : K) : Fin 7 → K :=
  ![s 0, s 1, s 2, s 3, t, cc s t * s 4 + bb s * s 6, cc s t * s 5 - aa s * s 6]
def extraAt (s : Fin 7 → K) (t : K) := pp s t * s 5 - qq s t * s 4 - dd s t * s 6
def fw (s : Fin 7 → K) := fwAt s (tau s)
def extra (s : Fin 7 → K) := extraAt s (tau s)
def bw (s : Fin 7 → K) (k : K) : Fin 7 → K :=
  ![s 0, s 1, s 2, s 3,
    dd s (s 4) * s 5 - pp s (s 4) * s 4 + bb s * k,
    dd s (s 4) * s 6 - qq s (s 4) * s 4 - aa s * k,
    pp s (s 4) * s 6 - qq s (s 4) * s 5 - cc s (s 4) * k]

theorem fw_valid (s : Fin 7 → K) : rel (fw s) = 0 := by
  change aa s * (cc s (tau s) * s 4 + bb s * s 6) +
    bb s * (cc s (tau s) * s 5 - aa s * s 6) -
    cc s (tau s) * (aa s * s 4 + bb s * s 5) = 0
  ring

private theorem left_calc (a b c d p q u v w : K)
    (h : c*d = 1 + a*p + b*q) :
    let t := a*u+b*v
    let U := c*u+b*w
    let V := c*v-a*w
    let W := p*v-q*u-d*w
    d*U-p*t+b*W = u ∧ d*V-q*t-a*W = v ∧ p*V-q*U-c*W = w := by
  dsimp only
  exact ⟨by linear_combination u*h, by linear_combination v*h, by linear_combination w*h⟩

private theorem right_calc (a b c d p q t U V W : K)
    (h : c*d = 1 + a*p + b*q) (hF : a*U+b*V = c*t) :
    let u := d*U-p*t+b*W
    let v := d*V-q*t-a*W
    let w := p*V-q*U-c*W
    a*u+b*v = t ∧ c*u+b*w = U ∧ c*v-a*w = V ∧ p*v-q*u-d*w = W := by
  dsimp only
  exact ⟨by linear_combination d*hF+t*h, by linear_combination U*h+p*hF,
    by linear_combination V*h+q*hF, by linear_combination W*h⟩

theorem bw_fw (s : Fin 7 → K) : bw (fw s) (extra s) = s := by
  obtain ⟨hu, hv, hw⟩ := left_calc _ _ _ _ _ _ (s 4) (s 5) (s 6) (certificate s (tau s))
  funext i
  fin_cases i <;> first | rfl | exact hu | exact hv | exact hw

theorem fw_bw (s : Fin 7 → K) (k : K) (h : rel s = 0) :
    fw (bw s k) = s ∧ extra (bw s k) = k := by
  have hF : aa s * s 5 + bb s * s 6 = cc s (s 4) * s 4 := sub_eq_zero.mp h
  obtain ⟨ht, hU, hV, hW⟩ := right_calc _ _ _ _ _ _ _ _ _ k (certificate s (s 4)) hF
  change tau (bw s k) = s 4 at ht
  change fwAt (bw s k) (tau (bw s k)) = s ∧ extraAt (bw s k) (tau (bw s k)) = k
  rw [ht]
  refine ⟨?_, hW⟩
  funext i
  fin_cases i <;> first | rfl | exact hU | exact hV

variable {L : Type} [CommRing L]

private theorem map_vec (f : K →+* L) (x y z h u v w : K) :
    (fun i : Fin 7 => f (![x,y,z,h,u,v,w] i)) =
      ![f x,f y,f z,f h,f u,f v,f w] := by
  funext i
  fin_cases i <;> rfl

private theorem map_two' (f : K →+* L) : f 2 = 2 := by
  simpa only [Nat.cast_ofNat] using (map_natCast f 2)

theorem map_rel (f : K →+* L) (s : Fin 7 → K) :
    f (rel s) = rel (fun i => f (s i)) := by
  simp [rel, aa, bb, cc, rr, map_two']

theorem map_fw (f : K →+* L) (s : Fin 7 → K) :
    (fun i => f (fw s i)) = fw (fun i => f (s i)) := by
  simp [fw, fwAt, map_vec, tau, aa, bb, cc, rr, map_two']

theorem map_extra (f : K →+* L) (s : Fin 7 → K) :
    f (extra s) = extra (fun i => f (s i)) := by
  simp [extra, extraAt, pp, qq, dd, rr, tau, aa, bb, map_two']

theorem map_bw (f : K →+* L) (s : Fin 7 → K) (k : K) :
    (fun i => f (bw s k i)) = bw (fun i => f (s i)) (f k) := by
  simp [bw, map_vec, dd, cc, rr, pp, qq, aa, bb, map_two']

end Points

def I : Ideal S := Ideal.span {rel (X : Fin 7 → S)}
abbrev A := S ⧸ I
def piA : S →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I
def ptA (i : Fin 7) : A := piA (X i)

theorem ptA_valid : rel ptA = 0 := by
  rw [show rel ptA = piA (rel X) from (map_rel piA.toRingHom X).symm]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

def liftPt {K : Type} [CommRing K] [Algebra ℂ K] (s : Fin 7 → K) (h : rel s = 0) :
    A →ₐ[ℂ] K :=
  Ideal.Quotient.liftₐ I (aeval s) (by
    have hk : I ≤ RingHom.ker (aeval s : S →ₐ[ℂ] K).toRingHom := by
      apply Ideal.span_le.mpr
      intro p hp
      obtain rfl : p = rel X := Set.mem_singleton_iff.mp hp
      change aeval s (rel X) = 0
      calc
        _ = rel (fun i => (aeval s) (X i)) := map_rel (aeval s : S →ₐ[ℂ] K).toRingHom X
        _ = 0 := by simpa only [aeval_X] using h
    exact fun p hp => hk hp)

theorem liftPt_gen {K : Type} [CommRing K] [Algebra ℂ K]
    (s : Fin 7 → K) (h : rel s = 0) (i : Fin 7) :
    liftPt s h (ptA i) = s i := aeval_X s i

theorem hom_ext_pt {K : Type} [CommRing K] [Algebra ℂ K] {f g : A →ₐ[ℂ] K}
    (h : ∀ i, f (ptA i) = g (ptA i)) : f = g := by
  apply Ideal.Quotient.algHom_ext ℂ
  exact MvPolynomial.algHom_ext h

section Substitution
variable {K : Type} [CommRing K] [Algebra ℂ K]

private theorem subst_X (s : Fin 7 → K) :
    (fun j : Fin 7 => (aeval s : S →ₐ[ℂ] K).toRingHom (X j : S)) = s :=
  funext (fun j => aeval_X s j)

theorem subst_fw (s : Fin 7 → K) (i : Fin 7) :
    (aeval s : S →ₐ[ℂ] K) (fw (X : Fin 7 → S) i) = fw s i := by
  have hm := map_fw (K := S) (L := K) (aeval s : S →ₐ[ℂ] K).toRingHom (X : Fin 7 → S)
  rw [subst_X s] at hm
  exact congrFun hm i

theorem subst_extra (s : Fin 7 → K) :
    (aeval s : S →ₐ[ℂ] K) (extra (X : Fin 7 → S)) = extra s := by
  have hm := map_extra (K := S) (L := K) (aeval s : S →ₐ[ℂ] K).toRingHom (X : Fin 7 → S)
  rw [subst_X s] at hm
  exact hm

end Substitution

def ptB (i : Fin 7) : Polynomial A := Polynomial.C (ptA i)

theorem ptB_valid : rel ptB = 0 := by
  calc
    _ = Polynomial.C (rel ptA) := (map_rel Polynomial.C ptA).symm
    _ = 0 := by rw [ptA_valid, map_zero]

def F₀ : A →ₐ[ℂ] S := liftPt (fw X) (fw_valid X)
def F : Polynomial A →ₐ[ℂ] S :=
  Polynomial.eval₂AlgHom F₀ (extra X) (fun _ => Commute.all _ _)
def G : S →ₐ[ℂ] Polynomial A := aeval (bw ptB Polynomial.X)

theorem Fpt (i : Fin 7) : F (ptB i) = fw X i := by
  calc
    _ = F₀ (ptA i) := by simp [ptB, F, Polynomial.eval₂AlgHom_apply]
    _ = _ := liftPt_gen _ _ i

theorem FX : F Polynomial.X = extra X := by simp [F, Polynomial.eval₂AlgHom_apply]

theorem Gpt (i : Fin 7) : G (X i) = bw ptB Polynomial.X i := aeval_X _ _

theorem FG : F.comp G = AlgHom.id ℂ S := by
  apply MvPolynomial.algHom_ext
  intro i
  change F (G (X i)) = X i
  rw [Gpt]
  calc
    _ = bw (fun j => F (ptB j)) (F Polynomial.X) i :=
      congrFun (map_bw F.toRingHom ptB Polynomial.X) i
    _ = X i := by simp only [Fpt, FX, bw_fw]

set_option maxHeartbeats 2000000 in
theorem GFpt (i : Fin 7) : G (F (ptB i)) = ptB i := by
  have he := subst_fw (K := Polynomial A) (bw ptB Polynomial.X) i
  have hb := congrFun (fw_bw ptB Polynomial.X ptB_valid).1 i
  exact (congrArg (fun z : S => G z) (Fpt i)).trans (he.trans hb)

set_option maxHeartbeats 2000000 in
theorem GFX : G (F Polynomial.X) = Polynomial.X := by
  have he := subst_extra (K := Polynomial A) (bw ptB Polynomial.X)
  have hb := (fw_bw ptB Polynomial.X ptB_valid).2
  exact (congrArg (fun z : S => G z) FX).trans (he.trans hb)

set_option maxHeartbeats 2000000 in
theorem GF : G.comp F = AlgHom.id ℂ (Polynomial A) := by
  let c : A →ₐ[ℂ] Polynomial A := Polynomial.CAlgHom
  have hc : (G.comp F).comp c = (AlgHom.id ℂ (Polynomial A)).comp c :=
    hom_ext_pt (K := Polynomial A) (f := (G.comp F).comp c)
      (g := (AlgHom.id ℂ (Polynomial A)).comp c) GFpt
  exact Polynomial.algHom_ext' (R := ℂ) (A := A) hc GFX

def cylinder : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 7) ℂ :=
  AlgEquiv.ofAlgHom F G FG GF

theorem finite_type : Algebra.FiniteType ℂ A := by infer_instance

theorem notP_of_nonpolynomial
    (h : ¬ Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 6) ℂ)) : ¬ P :=
  fun hp => h (hp 6 A finite_type ⟨cylinder⟩)

theorem diagonal_weight_equations (x y z h t u v : ℤ) :
    (x+z+u=t ∧ 2*y+u=t ∧ x+2*h+v=t ∧ y+z+h+v=t ∧
      3*z+v=t ∧ x+h+2*t=t ∧ y+z+2*t=t) ↔
    (z=2*y-x ∧ h=3*y-2*x ∧ t=x-3*y ∧ u=x-5*y ∧ v=4*x-9*y) := by
  constructor
  · rintro ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    repeat' constructor <;> ring

end
end SixfoldChart
```
