```lean
open scoped Polynomial
open MvPolynomial

private theorem completion_dvd {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (k : R) (p d : R[X])
    (h : Polynomial.C k ∣ d.comp p - Polynomial.X) (s t : S) :
    f k ∣ t - d.eval₂ f (f k * s + p.eval₂ f t) := by
  let I : Ideal S := Ideal.span {f k}
  let q := Ideal.Quotient.mk I
  have hk : q (f k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  obtain ⟨l, hl⟩ := h
  have he := congrArg (Polynomial.eval₂ (q.comp f) (q t)) hl
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_comp, Polynomial.eval₂_X,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, RingHom.comp_apply, hk, zero_mul,
    sub_eq_zero] at he
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change q (t - _) = 0
  rw [map_sub, sub_eq_zero, Polynomial.hom_eval₂, map_add, map_mul, hk, zero_mul,
    zero_add, Polynomial.hom_eval₂]
  exact he.symm

private abbrev Tri := MvPolynomial (Fin 3) ℂ

noncomputable abbrev planeCoeffHom : ℂ[X] →+* MvPolynomial (Fin 3) ℂ :=
  (Polynomial.aeval (X 0 : Tri)).toRingHom

private theorem tri_fix (φ : Tri →ₐ[ℂ] Tri) (hx : φ (X 0) = X 0) :
    φ.toRingHom.comp planeCoeffHom = planeCoeffHom := by
  have h : φ.comp (Polynomial.aeval (X 0 : Tri)) = Polynomial.aeval (X 0) :=
    Polynomial.algHom_ext (by simpa using hx)
  exact congrArg AlgHom.toRingHom h

private theorem tri_eval (φ : Tri →ₐ[ℂ] Tri) (hx : φ (X 0) = X 0)
    (p : (ℂ[X])[X]) (s : Tri) :
    φ (p.eval₂ planeCoeffHom s) = p.eval₂ planeCoeffHom (φ s) := by
  change φ.toRingHom (p.eval₂ planeCoeffHom s) = _
  rw [Polynomial.hom_eval₂, tri_fix φ hx]
  rfl

theorem coordinate_of_inverse_mod (k : ℂ[X]) (hk : k ≠ 0)
    (p d : (ℂ[X])[X])
    (hdp : Polynomial.C k ∣ d.comp p - Polynomial.X)
    (hpd : Polynomial.C k ∣ p.comp d - Polynomial.X) :
    IsCoordinate 3 (planeCoeffHom k * X 2 + p.eval₂ planeCoeffHom (X 1)) := by
  let x : Tri := X 0
  let w : Tri := X 1
  let y : Tri := X 2
  let K := planeCoeffHom k
  let F := K * y + p.eval₂ planeCoeffHom w
  have hK : K ≠ 0 := by
    let r : Tri →ₐ[ℂ] ℂ[X] := aeval (fun _ => Polynomial.X)
    have h : r.comp (Polynomial.aeval x) = AlgHom.id ℂ ℂ[X] :=
      Polynomial.algHom_ext (by simp [r, x])
    have hh := DFunLike.congr_fun h k
    change r K = k at hh
    intro hz
    exact hk (by rw [← hh, hz, map_zero])
  obtain ⟨G, hG⟩ := completion_dvd planeCoeffHom k p d hdp y w
  change w - d.eval₂ planeCoeffHom F = K * G at hG
  let W := K * w + d.eval₂ planeCoeffHom y
  obtain ⟨Y, hY⟩ := completion_dvd planeCoeffHom k d p hpd w y
  change y - p.eval₂ planeCoeffHom W = K * Y at hY
  let φ : Tri →ₐ[ℂ] Tri := aeval ![x, G, F]
  let ψ : Tri →ₐ[ℂ] Tri := aeval ![x, W, Y]
  have fx : φ x = x := aeval_X _ _
  have fw : φ w = G := aeval_X _ _
  have fy : φ y = F := aeval_X _ _
  have gx : ψ x = x := aeval_X _ _
  have gw : ψ w = W := aeval_X _ _
  have gy : ψ y = Y := aeval_X _ _
  have fK : φ K = K := DFunLike.congr_fun (tri_fix φ fx) k
  have gK : ψ K = K := DFunLike.congr_fun (tri_fix ψ gx) k
  have fW : φ W = w := by
    change φ (K * w + d.eval₂ planeCoeffHom y) = w
    rw [map_add, map_mul, fK, fw, tri_eval φ fx, fy, ← hG, sub_add_cancel]
  have gF : ψ F = y := by
    change ψ (K * y + p.eval₂ planeCoeffHom w) = y
    rw [map_add, map_mul, gK, gy, tri_eval ψ gx, gw, ← hY, sub_add_cancel]
  have fY : φ Y = y := by
    have e := congrArg φ hY
    rw [map_sub, tri_eval φ fx, fW, fy, map_mul, fK] at e
    apply mul_left_cancel₀ hK
    rw [← e]
    simp [F]
  have gG : ψ G = w := by
    have e := congrArg ψ hG
    rw [map_sub, tri_eval ψ gx, gF, gw, map_mul, gK] at e
    apply mul_left_cancel₀ hK
    rw [← e]
    simp [W]
  have fg : φ.comp ψ = AlgHom.id ℂ Tri := by
    apply algHom_ext
    intro i
    fin_cases i
    · exact (congrArg φ gx).trans fx
    · exact (congrArg φ gw).trans fW
    · exact (congrArg φ gy).trans fY
  have gf : ψ.comp φ = AlgHom.id ℂ Tri := by
    apply algHom_ext
    intro i
    fin_cases i
    · exact (congrArg ψ fx).trans gx
    · exact (congrArg ψ fw).trans gG
    · exact (congrArg ψ fy).trans gF
  exact ⟨AlgEquiv.ofAlgHom φ ψ fg gf, 2, fy⟩
```
