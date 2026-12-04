```lean
namespace PlaneAxisDescent

noncomputable section

abbrev Tower (R : Type) [CommRing R] := Polynomial (Polynomial R)
abbrev Plane := MvPolynomial (Fin 2) ℂ

private def subst₂ {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (z y : B) : Tower R →ₐ[R] B :=
  Polynomial.eval₂AlgHom (Polynomial.aeval z) y (fun _ => Commute.all _ _)

private theorem subst_z {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (z y : B) : subst₂ (R := R) z y (Polynomial.C Polynomial.X) = z := by
  simp [subst₂, Polynomial.eval₂AlgHom_apply]

private theorem subst_y {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (z y : B) : subst₂ (R := R) z y Polynomial.X = y := by
  simp [subst₂, Polynomial.eval₂AlgHom_apply]

private theorem tower_id {R : Type} [CommRing R] (f : Tower R →ₐ[R] Tower R)
    (hz : f (Polynomial.C Polynomial.X) = Polynomial.C Polynomial.X)
    (hy : f Polynomial.X = Polynomial.X) : f = AlgHom.id R _ := by
  apply Polynomial.algHom_ext'
  · apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro c
      exact f.commutes c
    · exact hz
  · exact hy

private theorem swap_exists (R : Type) [CommRing R] :
    ∃ σ : Tower R ≃ₐ[R] Tower R,
      σ Polynomial.X = Polynomial.C Polynomial.X ∧
      σ (Polynomial.C Polynomial.X) = Polynomial.X := by
  let f : Tower R →ₐ[R] Tower R := subst₂ Polynomial.X (Polynomial.C Polynomial.X)
  have hz : f (Polynomial.C Polynomial.X) = Polynomial.X := subst_z _ _
  have hy : f Polynomial.X = Polynomial.C Polynomial.X := subst_y _ _
  have h : f.comp f = AlgHom.id R _ :=
    tower_id _ ((congrArg f hz).trans hy) ((congrArg f hy).trans hz)
  exact ⟨AlgEquiv.ofAlgHom f f h h, hy, hz⟩

private theorem eval_CX (R : Type) [CommRing R] (p : Polynomial R) :
    Polynomial.aeval (Polynomial.C Polynomial.X : Tower R) p = Polynomial.C p := by
  let f : Polynomial R →ₐ[R] Tower R := Polynomial.CAlgHom
  have h : Polynomial.aeval (Polynomial.C Polynomial.X : Tower R) = f := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro c
      exact ((Polynomial.aeval (Polynomial.C Polynomial.X : Tower R)).commutes c).trans
        (f.commutes c).symm
    · exact Polynomial.aeval_X _
  exact DFunLike.congr_fun h p

section Approximation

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

end Approximation

theorem outer_axis_lift {R : Type} [CommRing R] [IsDomain R]
    (x : R) (hx : x ≠ 0) (d : ℕ) (p : Polynomial R)
    (hp : Polynomial.C x ∣ p - Polynomial.X) :
    ∃ J : Tower R ≃ₐ[R] Tower R, J Polynomial.X =
      Polynomial.C p + Polynomial.C (Polynomial.C x) ^ d * Polynomial.X := by
  obtain ⟨r, hr⟩ := hp
  have hp' : p = Polynomial.X + Polynomial.C x * r := by linear_combination hr
  let S := Tower R
  let a : S := Polynomial.C (Polynomial.C x)
  let z : S := Polynomial.C Polynomial.X
  let y : S := Polynomial.X
  let Pval : S → S := fun b => b + a * Polynomial.aeval b r
  let s := Pval z + a ^ d * y
  have hs : s - Pval z = a ^ d * y := by dsimp only [s]; ring
  obtain ⟨u, hu⟩ := approxLeft r a s z d ⟨y, hs⟩
  let t := approx r a y d + a ^ d * z
  have ht : t - approx r a y d = a ^ d * z := by dsimp only [t]; ring
  obtain ⟨m, hm⟩ := evalDvd r (show a ^ d ∣ t - approx r a y d from ⟨z, ht⟩)
  obtain ⟨k, hk⟩ := approxResidual r a y d
  let v := k - z - a * m
  have hv : y - Pval t = a ^ d * v := by
    dsimp only [Pval, v]
    linear_combination hk - ht - a * hm
  let F : S →ₐ[R] S := subst₂ u s
  let G : S →ₐ[R] S := subst₂ t v
  have fz : F z = u := subst_z _ _
  have fy : F y = s := subst_y _ _
  have gz : G z = t := subst_z _ _
  have gy : G y = v := subst_y _ _
  have fa : F a = a := F.commutes x
  have ga : G a = a := G.commutes x
  have pmap (E : S →ₐ[R] S) (b : S) : E (Pval b) = Pval (E b) := by
    have ea : E a = a := E.commutes x
    simp only [Pval, map_add, map_mul, ea, ← Polynomial.aeval_algHom_apply E]
  have ft : F t = z := by
    change F (approx r a y d + a ^ d * z) = z
    rw [map_add, map_mul, map_pow, approxMap, fa, fy, fz]
    linear_combination -hu
  have gs : G s = y := by
    change G (Pval z + a ^ d * y) = y
    rw [map_add, map_mul, map_pow, pmap, ga, gz, gy]
    linear_combination -hv
  have ha0 : a ≠ 0 := Polynomial.C_ne_zero.mpr (Polynomial.C_ne_zero.mpr hx)
  have fv : F v = y := by
    have h := congrArg F hv
    rw [map_sub, fy, pmap, ft, map_mul, map_pow, fa] at h
    exact mul_left_cancel₀ (pow_ne_zero d ha0) (h.symm.trans hs)
  have gu : G u = z := by
    have h := congrArg G hu
    rw [map_sub, gz, approxMap, ga, gs, map_mul, map_pow, ga] at h
    exact mul_left_cancel₀ (pow_ne_zero d ha0) (h.symm.trans ht)
  have hFG : F.comp G = AlgHom.id R S :=
    tower_id _ ((congrArg F gz).trans ft) ((congrArg F gy).trans fv)
  have hGF : G.comp F = AlgHom.id R S :=
    tower_id _ ((congrArg G fz).trans gu) ((congrArg G fy).trans gs)
  have he : Polynomial.aeval z p = Pval z := by
    change Polynomial.aeval z p = z + (algebraMap R S) x * Polynomial.aeval z r
    rw [hp', map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  exact ⟨AlgEquiv.ofAlgHom F G hFG hGF,
    fy.trans (congrArg (· + a ^ d * y) (he.symm.trans (eval_CX R p)))⟩

private theorem mapC {B D : Type} [CommRing B] [CommRing D]
    [Algebra ℂ B] [Algebra ℂ D] (L : B ≃ₐ[ℂ] D) (b : B) :
    Polynomial.mapAlgEquiv L (Polynomial.C b) = Polynomial.C (L b) :=
  Polynomial.map_C _

private theorem mapX {B D : Type} [CommRing B] [CommRing D]
    [Algebra ℂ B] [Algebra ℂ D] (L : B ≃ₐ[ℂ] D) :
    Polynomial.mapAlgEquiv L Polynomial.X = Polynomial.X :=
  Polynomial.map_X _

private theorem mapShape {B D : Type} [CommRing B] [CommRing D]
    [Algebra ℂ B] [Algebra ℂ D] (L : B ≃ₐ[ℂ] D) (f x : B) (d : ℕ) :
    Polynomial.mapAlgEquiv L (Polynomial.C f + Polynomial.C x ^ d * Polynomial.X) =
      Polynomial.C (L f) + Polynomial.C (L x) ^ d * Polynomial.X := by
  rw [map_add, map_mul, map_pow, mapC L f, mapC L x, mapX L]

private theorem descendTransport {A B D : Type}
    [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing D] [Algebra ℂ D]
    (e : Polynomial A ≃ₐ[ℂ] Polynomial B) (L : B ≃ₐ[ℂ] D) (f x : B) (d : ℕ)
    (hs : e Polynomial.X = Polynomial.C f + Polynomial.C x ^ d * Polynomial.X)
    (J : Polynomial D ≃ₐ[ℂ] Polynomial D)
    (hJ : J Polynomial.X = Polynomial.C (L f) + Polynomial.C (L x) ^ d * Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] D) := by
  let M := Polynomial.mapAlgEquiv L
  have h : M (e Polynomial.X) = J Polynomial.X :=
    (congrArg M hs).trans ((mapShape L f x d).trans hJ.symm)
  exact qc_descend ((e.trans M).trans J.symm)
    ((congrArg J.symm h).trans (J.symm_apply_apply Polynomial.X))

private theorem descendAxis {A B R : Type}
    [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing R] [Algebra ℂ R] [IsDomain R]
    (e : Polynomial A ≃ₐ[ℂ] Tower B) (d : ℕ) (F : Polynomial B)
    (hs : e Polynomial.X = Polynomial.C F + Polynomial.C Polynomial.X ^ d * Polynomial.X)
    (x : R) (hx : x ≠ 0) (L : Polynomial B ≃ₐ[ℂ] Polynomial R)
    (hLx : L Polynomial.X = Polynomial.C x)
    (hLg : L (Polynomial.C (F.coeff 0)) = Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] Polynomial R) := by
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := F)
  have hmod : Polynomial.C x ∣ L F - Polynomial.X := by
    refine ⟨L r, ?_⟩
    simpa only [map_sub, map_mul, hLx, hLg] using congrArg L hr
  obtain ⟨J, hJ⟩ := outer_axis_lift x hx d (L F) hmod
  apply descendTransport e L F Polynomial.X d hs (J.restrictScalars ℂ)
  change J Polynomial.X = _
  rw [hLx]
  exact hJ

private theorem moveAxis {B V : Type} [CommRing B] [Algebra ℂ B]
    [CommRing V] [Algebra ℂ V] (E : B ≃ₐ[ℂ] Polynomial V) (g : B)
    (hg : E g = Polynomial.X) :
    ∃ L : Polynomial B ≃ₐ[ℂ] Tower V,
      L Polynomial.X = Polynomial.C Polynomial.X ∧ L (Polynomial.C g) = Polynomial.X := by
  obtain ⟨σ, hy, hz⟩ := swap_exists V
  have h : Polynomial.mapAlgEquiv E (Polynomial.C g) = Polynomial.C Polynomial.X :=
    (mapC E g).trans (congrArg Polynomial.C hg)
  exact ⟨(Polynomial.mapAlgEquiv E).trans (σ.restrictScalars ℂ),
    (congrArg σ (mapX E)).trans hy, (congrArg σ h).trans hz⟩

theorem cancellation_of_residual_axis {A B V : Type}
    [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing V] [Algebra ℂ V] [IsDomain V]
    (e : Polynomial A ≃ₐ[ℂ] Tower B) (d : ℕ) (F : Polynomial B)
    (hs : e Polynomial.X = Polynomial.C F + Polynomial.C Polynomial.X ^ d * Polynomial.X)
    (E : B ≃ₐ[ℂ] Polynomial V) (hg : E (F.coeff 0) = Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] Tower V) := by
  obtain ⟨L, hx, hz⟩ := moveAxis E (F.coeff 0) hg
  exact descendAxis e d F hs (Polynomial.X : Polynomial V) Polynomial.X_ne_zero L hx hz

private def standard3 : MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] Tower (Polynomial ℂ) :=
  (MvPolynomial.finSuccEquiv ℂ 2).trans (Polynomial.mapAlgEquiv
    ((MvPolynomial.finSuccEquiv ℂ 1).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)))))

theorem cancellation_of_plane_coordinate
    {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] Tower Plane) (d : ℕ) (F : Polynomial Plane)
    (hs : e Polynomial.X = Polynomial.C F + Polynomial.C Polynomial.X ^ d * Polynomial.X)
    (E : Plane ≃ₐ[ℂ] Tower ℂ) (hg : E (F.coeff 0) = Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) := by
  obtain ⟨b⟩ := cancellation_of_residual_axis e d F hs E hg
  exact ⟨b.trans standard3.symm⟩

def HasLineFiber (g : Plane) : Prop :=
  ∃ (c : ℂ) (φ : Plane →ₐ[ℂ] Polynomial ℂ), Function.Surjective φ ∧
    ∀ f, φ f = 0 ↔ g - MvPolynomial.C c ∣ f

def RegularFiberInput : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] Tower Plane) (d : ℕ) (F : Polynomial Plane),
    d ≠ 0 →
    e Polynomial.X = Polynomial.C F + Polynomial.C Polynomial.X ^ d * Polynomial.X →
    HasLineFiber (F.coeff 0)

def EmbeddedLineStraightening : Prop :=
  ∀ (φ : Plane →ₐ[ℂ] Polynomial ℂ), Function.Surjective φ →
    ∃ E : Plane ≃ₐ[ℂ] Tower ℂ, ∀ f, φ f = 0 ↔ Polynomial.X ∣ E f

private theorem affineCoordinate {R : Type} [CommRing R] [IsDomain R]
    (p : Polynomial R) (c : R)
    (h₁ : Polynomial.X ∣ p - Polynomial.C c)
    (h₂ : p - Polynomial.C c ∣ Polynomial.X) :
    ∃ D : Polynomial R ≃ₐ[R] Polynomial R, D Polynomial.X = p := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  have huv : u * v = 1 := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial R) ≠ 0)
    rw [← mul_assoc, ← hu, ← hv, mul_one]
  have hu0 : u ≠ 0 := by rintro rfl; simp at huv
  have hv0 : v ≠ 0 := by rintro rfl; simp at huv
  have hd := congrArg Polynomial.natDegree huv
  rw [Polynomial.natDegree_mul hu0 hv0, Polynomial.natDegree_one] at hd
  have hconst (w : Polynomial R) (hw : w.natDegree = 0) :
      Polynomial.C (w.coeff 0) = w := by
    ext j
    cases j with
    | zero => simp
    | succ j =>
      have hz : w.coeff (j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hz]
  let a := u.coeff 0
  let b := v.coeff 0
  have hua : Polynomial.C a = u := hconst u (by omega)
  have hvb : Polynomial.C b = v := hconst v (by omega)
  have hab : Polynomial.C a * Polynomial.C b = (1 : Polynomial R) := by
    rw [hua, hvb, huv]
  have hp : p = Polynomial.C c + Polynomial.X * Polynomial.C a := by
    rw [hua]
    linear_combination hu
  let t : Polynomial R := (Polynomial.X - Polynomial.C c) * Polynomial.C b
  let F : Polynomial R →ₐ[R] Polynomial R := Polynomial.aeval p
  let G : Polynomial R →ₐ[R] Polynomial R := Polynomial.aeval t
  have fx : F Polynomial.X = p := Polynomial.aeval_X _
  have gx : G Polynomial.X = t := Polynomial.aeval_X _
  have fc (r : R) : F (Polynomial.C r) = Polynomial.C r := F.commutes r
  have gc (r : R) : G (Polynomial.C r) = Polynomial.C r := G.commutes r
  have ft : F t = Polynomial.X := by
    simp only [t, map_mul, map_sub, fx, fc]
    rw [hp]
    linear_combination Polynomial.X * hab
  have gp : G p = Polynomial.X := by
    rw [hp]
    simp only [map_add, map_mul, gx, gc, t]
    linear_combination (Polynomial.X - Polynomial.C c) * hab
  have onX (J K : Polynomial R →ₐ[R] Polynomial R)
      (h : J (K Polynomial.X) = Polynomial.X) :
      J.comp K = AlgHom.id R (Polynomial R) := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro r
      change J (K (Polynomial.C r)) = Polynomial.C r
      exact (congrArg J (K.commutes r)).trans (J.commutes r)
    · exact h
  exact ⟨AlgEquiv.ofAlgHom F G (onX F G (by rw [gx, ft]))
    (onX G F (by rw [fx, gp])), fx⟩

theorem coordinate_of_line_fiber (g : Plane) (hf : HasLineFiber g)
    (hAMS : EmbeddedLineStraightening) :
    ∃ E : Plane ≃ₐ[ℂ] Tower ℂ, E g = Polynomial.X := by
  obtain ⟨c, φ, hs, hker⟩ := hf
  obtain ⟨E, hE⟩ := hAMS φ hs
  let b : Polynomial ℂ := Polynomial.C c
  have hc : E (MvPolynomial.C c) = Polynomial.C b := E.commutes c
  have he : E (g - MvPolynomial.C c) = E g - Polynomial.C b := by rw [map_sub, hc]
  have h₁ : Polynomial.X ∣ E g - Polynomial.C b := by
    rw [← he]
    exact (hE _).mp ((hker _).mpr (dvd_refl _))
  have h₂ : E g - Polynomial.C b ∣ Polynomial.X := by
    have hz : φ (E.symm Polynomial.X) = 0 := (hE _).mpr (by simp)
    obtain ⟨u, hu⟩ := (hker _).mp hz
    refine ⟨E u, ?_⟩
    simpa only [E.apply_symm_apply, map_mul, he] using congrArg E hu
  obtain ⟨D, hD⟩ := affineCoordinate (E g) b h₁ h₂
  refine ⟨E.trans (D.symm.restrictScalars ℂ), ?_⟩
  change D.symm (E g) = Polynomial.X
  rw [← hD, D.symm_apply_apply]

theorem cancellation_of_geometric_inputs
    (hreg : RegularFiberInput) (hAMS : EmbeddedLineStraightening)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] Tower Plane) (d : ℕ) (hd : d ≠ 0) (F : Polynomial Plane)
    (hs : e Polynomial.X = Polynomial.C F + Polynomial.C Polynomial.X ^ d * Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) := by
  obtain ⟨E, hg⟩ := coordinate_of_line_fiber _ (hreg e d F hd hs) hAMS
  exact cancellation_of_plane_coordinate e d F hs E hg

end
end PlaneAxisDescent
```
