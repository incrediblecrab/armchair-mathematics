```lean
open scoped Polynomial
open MvPolynomial

noncomputable def deckEval {A : Type*} [CommRing A] [Algebra ℂ A]
    (H : (ℂ[X])[X]) (x y : A) : A :=
  H.eval₂ (Polynomial.aeval x : ℂ[X] →ₐ[ℂ] A).toRingHom y

theorem deckEval_map {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (H : (ℂ[X])[X]) (x y : A) :
    f (deckEval H x y) = deckEval H (f x) (f y) := by
  have he : f.comp (Polynomial.aeval x) = Polynomial.aeval (f x) := by
    apply Polynomial.algHom_ext
    change f (Polynomial.aeval x Polynomial.X) = Polynomial.aeval (f x) Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.aeval_X]
  change f.toRingHom (H.eval₂ _ y) = _
  rw [Polynomial.hom_eval₂]
  exact congrArg (fun u : ℂ[X] →ₐ[ℂ] B => H.eval₂ u.toRingHom (f y)) he

theorem deckEval_power_chart (H : (ℂ[X])[X]) (t : (ℂ[X])[X]) :
    deckEval H (Polynomial.C (Polynomial.X : ℂ[X])) t = Polynomial.aeval t H := by
  have he : (Polynomial.aeval (Polynomial.C (Polynomial.X : ℂ[X]) : (ℂ[X])[X]) :
      ℂ[X] →ₐ[ℂ] (ℂ[X])[X]) = Polynomial.CAlgHom := by
    apply Polynomial.algHom_ext
    exact Polynomial.aeval_X _
  unfold deckEval
  rw [he]
  rfl

theorem deck_coordinate_divisor {n : ℕ} {F G : MvPolynomial (Fin n) ℂ}
    (hG : IsCoordinate n G) (hn : ¬ IsUnit F) (hdvd : F ∣ G) : IsCoordinate n F := by
  obtain ⟨φ, i, hφ⟩ := hG
  have hir : Irreducible G := hφ ▸ (MulEquiv.irreducible_iff φ).mpr
    (prime_X (R := ℂ) (i := i)).irreducible
  obtain ⟨b, hb⟩ := hdvd
  have hu := (hir.isUnit_or_isUnit hb).resolve_left hn
  obtain ⟨ha, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp hu
  let a : ℂ := b.coeff 0
  have he : b = C a := totalDegree_eq_zero_iff_eq_C.mp hd
  have ha' : a ≠ 0 := isUnit_iff_ne_zero.mp ha
  obtain ⟨ψ, j, hψ⟩ := Problem.scaled_X_coordinate i (inv_ne_zero ha')
  refine ⟨ψ.trans φ, j, ?_⟩
  rw [AlgEquiv.trans_apply, hψ, map_mul, show φ (C a⁻¹) = C a⁻¹ from φ.commutes _,
    hφ, hb, he]
  calc
    C a⁻¹ * (F * C a) = (C a⁻¹ * C a) * F := by ring
    _ = F := by rw [← map_mul, inv_mul_cancel₀ ha', map_one, one_mul]

theorem deck_power_chart_coordinate {A : Type*} [CommRing A] [Nontrivial A] [Algebra ℂ A]
    (q : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A) (F : MvPolynomial (Fin 3) ℂ)
    (hker : RingHom.ker q = Ideal.span {F})
    (m : ℕ) (t : A) (c : ℂ) (hc : c ≠ 0) (H : (ℂ[X])[X])
    (h1 : q (X 1) = t ^ m)
    (h2 : q (X 2) = algebraMap ℂ A c * t + deckEval H (q (X 0)) (q (X 1))) :
    IsCoordinate 3 F := by
  let R := MvPolynomial (Fin 3) ℂ
  let x : R := X 0
  let y : R := X 1
  let z : R := X 2
  let k := C c⁻¹ * (z - deckEval H x y)
  let w := y + z ^ m
  let l := C c * z + deckEval H x w
  let f : R →ₐ[ℂ] R := aeval ![x, y - k ^ m, k]
  let g : R →ₐ[ℂ] R := aeval ![x, w, l]
  have fx : f x = x := aeval_X _ _
  have fy : f y = y - k ^ m := aeval_X _ _
  have fz : f z = k := aeval_X _ _
  have gx : g x = x := aeval_X _ _
  have gy : g y = w := aeval_X _ _
  have gz : g z = l := aeval_X _ _
  have fC (a : ℂ) : f (C a) = C a := f.commutes a
  have gC (a : ℂ) : g (C a) = C a := g.commutes a
  have fw : f w = y := by
    change f (y + z ^ m) = y
    rw [map_add, map_pow, fy, fz, sub_add_cancel]
  have gk : g k = z := by
    change g (C c⁻¹ * (z - deckEval H x y)) = z
    rw [map_mul, gC, map_sub, deckEval_map, gx, gy, gz,
      show l - deckEval H x w = C c * z from add_sub_cancel_right _ _,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  have fl : f l = z := by
    change f (C c * z + deckEval H x w) = z
    rw [map_add, map_mul, fC, fz, deckEval_map, fx, fw]
    dsimp only [k]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul, sub_add_cancel]
  have fg : f.comp g = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg f gx).trans fx
    · exact (congrArg f gy).trans fw
    · exact (congrArg f gz).trans fl
  have gf : g.comp f = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg g fx).trans gx
    · change g (f y) = y
      rw [fy, map_sub, map_pow, gk, gy]
      exact add_sub_cancel_right _ _
    · exact (congrArg g fz).trans gk
  have hcoord : IsCoordinate 3 (y - k ^ m) := ⟨AlgEquiv.ofAlgHom f g fg gf, 1, fy⟩
  have hF0 : F ∈ RingHom.ker q := hker ▸ Ideal.subset_span (Set.mem_singleton F)
  change q F = 0 at hF0
  have hn : ¬ IsUnit F := by
    intro hu
    have H' := hu.map q
    rw [hF0] at H'
    exact not_isUnit_zero H'
  apply deck_coordinate_divisor hcoord hn
  apply Ideal.mem_span_singleton.mp
  rw [← hker]
  change q (y - k ^ m) = 0
  have qC (a : ℂ) : q (C a) = algebraMap ℂ A a := q.commutes a
  have qk : q k = t := by
    change q (C c⁻¹ * (z - deckEval H x y)) = t
    change q z = algebraMap ℂ A c * t + deckEval H (q x) (q y) at h2
    rw [map_mul, qC, map_sub, deckEval_map, h2, add_sub_cancel_right,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [map_sub, map_pow, qk, show q y = t ^ m from h1, sub_self]

theorem deck_power_chart_generates (q : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] (ℂ[X])[X])
    (hq : Function.Surjective q) (m : ℕ)
    (hs : q (X 0) = Polynomial.C (Polynomial.X : ℂ[X]))
    (ht : q (X 1) = Polynomial.X ^ m) :
    Algebra.adjoin ℂ[X] ({q (X 2), Polynomial.X ^ m} : Set ((ℂ[X])[X])) = ⊤ := by
  let S := Algebra.adjoin ℂ[X] ({q (X 2), Polynomial.X ^ m} : Set ((ℂ[X])[X]))
  have hX (i : Fin 3) : q (X i) ∈ S := by
    fin_cases i
    · rw [hs]
      exact S.algebraMap_mem _
    · rw [ht]
      exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)
  apply top_unique
  intro v _
  obtain ⟨p, rfl⟩ := hq v
  change q p ∈ S
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show q (C a) = Polynomial.C (Polynomial.C a) from q.commutes a]
    exact S.algebraMap_mem _
  | add p r hp hr => rw [map_add]; exact S.add_mem hp hr
  | mul_X p i hp => rw [map_mul]; exact S.mul_mem hp (hX i)
```
