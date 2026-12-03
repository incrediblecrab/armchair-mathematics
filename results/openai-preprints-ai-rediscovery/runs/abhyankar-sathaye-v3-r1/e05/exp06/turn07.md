```lean
open MvPolynomial
open scoped BigOperators

noncomputable section

abbrev PencilRing (A : Type*) [CommRing A] := MvPolynomial (Fin 3) A

def pencilF {A : Type*} [CommRing A] : PencilRing A := X 0 + X 1 ^ 2

def pencilY {A : Type*} [CommRing A] (u : PencilRing A) : PencilRing A :=
  X 1 + pencilF ^ 2 - (pencilF - u) ^ 2

def repairedHom {A : Type*} [CommRing A] (u : PencilRing A) :
    PencilRing A →ₐ[A] PencilRing A :=
  aeval ![pencilF - u - pencilY u ^ 2, pencilY u, X 2]

theorem repair_x {A : Type*} [CommRing A] (u : PencilRing A) :
    repairedHom u (X 0) = pencilF - u - pencilY u ^ 2 := by
  rw [repairedHom, aeval_X] <;> rfl

theorem repair_y {A : Type*} [CommRing A] (u : PencilRing A) :
    repairedHom u (X 1) = pencilY u := by
  rw [repairedHom, aeval_X] <;> rfl

theorem repair_z {A : Type*} [CommRing A] (u : PencilRing A) :
    repairedHom u (X 2) = X 2 := by
  rw [repairedHom, aeval_X] <;> rfl

theorem repair_c {A : Type*} [CommRing A] (u : PencilRing A) (v : A) :
    repairedHom u (C v) = C v := (repairedHom u).commutes v

theorem repaired_translates {A : Type*} [CommRing A] (u : PencilRing A) :
    repairedHom u pencilF = pencilF - u := by
  change repairedHom u (X 0 + X 1 ^ 2) = _
  rw [map_add, map_pow, repair_x, repair_y, sub_add_cancel]

theorem repaired_fixes_lift {A : Type*} [CommRing A] (u : PencilRing A) :
    repairedHom u (X 1 + pencilF ^ 2) = X 1 + pencilF ^ 2 := by
  rw [map_add, map_pow, repair_y, repaired_translates, pencilY, sub_add_cancel]

theorem repaired_at_graph {A : Type*} [CommRing A] :
    repairedHom (pencilF : PencilRing A) =
      aeval ![-(X 1 + pencilF ^ 2) ^ 2, X 1 + pencilF ^ 2, X 2] := by
  simp [repairedHom, pencilY]

theorem repaired_at_zero {A : Type*} [CommRing A] :
    repairedHom (0 : PencilRing A) = AlgHom.id A _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [repair_x, repair_y, repair_z, pencilY, pencilF]

theorem repaired_sum_y {A : Type*} [CommRing A] (u v : A) :
    repairedHom (C u) (pencilY (C v)) = pencilY (C (u + v)) := by
  simp only [pencilY, map_sub, map_pow, map_add, repair_y, repair_c, repaired_translates]
  ring

theorem repaired_composition {A : Type*} [CommRing A] (u v : A) :
    (repairedHom (C u)).comp (repairedHom (C v)) = repairedHom (C (u + v)) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change repairedHom (C u) (repairedHom (C v) (X 0)) = repairedHom (C (u+v)) (X 0)
    simp only [repair_x, map_sub, map_pow, repaired_translates, repair_c, repaired_sum_y, map_add]
    ring
  · change repairedHom (C u) (repairedHom (C v) (X 1)) = repairedHom (C (u+v)) (X 1)
    rw [repair_y, repair_y, repaired_sum_y]
  · change repairedHom (C u) (repairedHom (C v) (X 2)) = repairedHom (C (u+v)) (X 2)
    simp only [repair_z]

def repairedEquiv {A : Type*} [CommRing A] (u : A) : PencilRing A ≃ₐ[A] PencilRing A :=
  AlgEquiv.ofAlgHom (repairedHom (C u)) (repairedHom (C (-u)))
    (by rw [repaired_composition, add_neg_cancel, map_zero, repaired_at_zero])
    (by rw [repaired_composition, neg_add_cancel, map_zero, repaired_at_zero])

theorem straight_and_repair_delta {A : Type*} [CommRing A] (x y u : A) :
    let f := x + y ^ 2
    let xs := x - u * (1 + 2*y*f + f^3)
    let ys := y + u*f
    let yr := y + 2*u*f - u^2
    xs + ys^2 = (f-u)*(1-u*f^2) ∧
      (f-u-yr^2) - xs = u*(u-f)*(yr+ys-f^2) ∧ yr - ys = -(u*(u-f)) := by
  dsimp
  constructor
  · ring
  · constructor <;> ring

def graphCompletion {A E S : Type*} [AddGroup A]
    (F : E → A) (a : S → E) (b : E → S) (T : A → E ≃ E)
    (ha : Function.Injective a) (hf : ∀ s, F (a s) = 0)
    (htr : ∀ t x, F (T t x) = F x - t)
    (hend : ∀ x, T (F x) x = a (b x)) : E ≃ A × S where
  toFun x := (F x, b x)
  invFun p := (T p.1).symm (a p.2)
  left_inv x := by
    change (T (F x)).symm (a (b x)) = x
    rw [← hend x, Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨t, s⟩
    let x := (T t).symm (a s)
    have hTx : T t x = a s := (T t).apply_symm_apply _
    have hFt : F x = t := sub_eq_zero.mp (by rw [← htr t x, hTx, hf s])
    have hb : a (b x) = a s := calc
      a (b x) = T (F x) x := (hend x).symm
      _ = T t x := by rw [hFt]
      _ = a s := hTx
    change (F x, b x) = (t, s)
    rw [hFt, ha hb]

theorem prescribed_endpoint_no_injective_pencil :
    ¬ ∃ T : ℂ → (ℂ × ℂ × ℂ) → (ℂ × ℂ × ℂ),
      (∀ u, Function.Injective (T u)) ∧
      ∀ x y z, T x (x, y, z) = (0, (1+x)*y, z) := by
  rintro ⟨T, hi, he⟩
  have h : ((-1 : ℂ), (0 : ℂ), (0 : ℂ)) = (-1, 1, 0) := by
    apply hi (-1)
    simp [he]
  exact zero_ne_one (congrArg (fun p : ℂ × ℂ × ℂ => p.2.1) h)

section Quadratic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def quadValue (c : ι → ℂ) (L : Matrix ι ι ℂ) (Q : ι → Matrix ι ι ℂ)
    (x : ι → ℂ) (i : ι) : ℂ :=
  c i + (∑ j, L i j * x j) + ∑ j, ∑ k, Q i j k * (x j * x k)

def quadJac (L : Matrix ι ι ℂ) (Q : ι → Matrix ι ι ℂ)
    (m : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => L i j + ∑ k, (Q i j k + Q i k j) * m k

def quadMid (x y : ι → ℂ) (j : ι) : ℂ := (x j + y j) / 2

theorem quadJac_action (L : Matrix ι ι ℂ) (Q : ι → Matrix ι ι ℂ)
    (m d : ι → ℂ) (i : ι) :
    (quadJac L Q m).mulVec d i =
      (∑ j, L i j * d j) + ∑ j, ∑ k, Q i j k * (d j * m k + m j * d k) := by
  change (∑ j, (L i j + ∑ k, (Q i j k + Q i k j) * m k) * d j) = _
  have hs : (∑ j, ∑ k, Q i k j * m k * d j) =
      ∑ k, ∑ j, Q i k j * m k * d j := Finset.sum_comm
  simp only [add_mul, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  rw [hs]
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem quad_midpoint_difference (c : ι → ℂ) (L : Matrix ι ι ℂ)
    (Q : ι → Matrix ι ι ℂ) (x y : ι → ℂ) :
    (quadJac L Q (quadMid x y)).mulVec (x - y) =
      quadValue c L Q x - quadValue c L Q y := by
  funext i
  rw [quadJac_action]
  simp only [Pi.sub_apply, quadMid, quadValue]
  have h (j k : ι) :
      (x j - y j) * ((x k + y k) / 2) + (x j + y j) / 2 * (x k - y k) =
        x j * x k - y j * y k := by ring
  simp only [h]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring_nf <;> simp only [Finset.sum_sub_distrib] <;> ring

theorem quad_injective_of_det (c : ι → ℂ) (L : Matrix ι ι ℂ)
    (Q : ι → Matrix ι ι ℂ) (hdet : ∀ m, IsUnit (quadJac L Q m).det) :
    Function.Injective (quadValue c L Q) := by
  intro x y hxy
  let J := quadJac L Q (quadMid x y)
  have he : J.mulVec (x - y) = 0 := by
    change (quadJac L Q (quadMid x y)).mulVec (x - y) = 0
    rw [quad_midpoint_difference, hxy, sub_self]
  have h := congrArg (fun v => (J⁻¹).mulVec v) he
  change (J⁻¹).mulVec (J.mulVec (x - y)) = (J⁻¹).mulVec 0 at h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdet _),
    Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact sub_eq_zero.mp h

theorem quad_total_injective (c : ℂ → ι → ℂ) (L : ℂ → Matrix ι ι ℂ)
    (Q : ℂ → ι → Matrix ι ι ℂ)
    (hdet : ∀ u m, IsUnit (quadJac (L u) (Q u) m).det) :
    Function.Injective (fun p : ℂ × (ι → ℂ) =>
      (p.1, quadValue (c p.1) (L p.1) (Q p.1) p.2)) := by
  rintro ⟨u, x⟩ ⟨v, y⟩ hp
  obtain ⟨rfl, hxy⟩ := Prod.mk.inj hp
  exact congrArg (Prod.mk u) (quad_injective_of_det _ _ _ (hdet u) hxy)

end Quadratic
end
```
