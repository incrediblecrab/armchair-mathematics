```lean
open Polynomial in
theorem cancellation_of_affine_modification_graph
    {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [IsDomain B] [Algebra ℂ B]
    (e : Polynomial A ≃ₐ[ℂ] Polynomial (Polynomial B))
    (a u : B) (ha : a ≠ 0) (f : Polynomial B)
    (hs : e X = C (C a) * X + C f)
    (hcenter : Ideal.span ({C a, f} : Set (Polynomial B)) =
      Ideal.span ({C a, X - C u} : Set (Polynomial B))) :
    Nonempty (A ≃ₐ[ℂ] Polynomial B) := by
  have repr₂ (t p : Polynomial B) (hp : p ∈ Ideal.span ({C a, t} : Set (Polynomial B))) :
      ∃ k l : Polynomial B, p = C a * k + t * l := by
    have hset : ({C a, t} : Set (Polynomial B)) = {C a} ∪ {t} := by
      ext r
      simp
    rw [hset, Ideal.span_union] at hp
    obtain ⟨r, hr, s, hs', hrs⟩ := Submodule.mem_sup.mp hp
    obtain ⟨k, hk⟩ : C a ∣ r := Ideal.mem_span_singleton.mp hr
    obtain ⟨l, hl⟩ : t ∣ s := Ideal.mem_span_singleton.mp hs'
    exact ⟨k, l, by rw [← hk, ← hl]; exact hrs.symm⟩
  obtain ⟨g, h, hf⟩ := repr₂ (X - C u) f (by
    rw [← hcenter]
    exact Ideal.subset_span (by simp))
  obtain ⟨k, l, hu⟩ := repr₂ f (X - C u) (by
    rw [hcenter]
    exact Ideal.subset_span (by simp))

  -- Parametrize the zero fiber by Z = u + aV.
  let z : Polynomial B := C u + C a * X
  let J : Polynomial B →ₐ[ℂ] Polynomial B :=
    eval₂AlgHom (CAlgHom : B →ₐ[ℂ] Polynomial B) z (fun _ => Commute.all _ _)
  have JC (b : B) : J (C b) = C b := by simp [J, eval₂AlgHom_apply]
  have JX : J X = z := by simp [J, eval₂AlgHom_apply]
  let y : Polynomial B := -(J g + X * J h)
  have hy : C a * y + J f = 0 := by
    rw [hf]
    simp only [map_add, map_mul, map_sub, JC, JX, z, y]
    ring
  let L : Polynomial (Polynomial B) →ₐ[ℂ] Polynomial B :=
    eval₂AlgHom J y (fun _ => Commute.all _ _)
  have LC (p : Polynomial B) : L (C p) = J p := by simp [L, eval₂AlgHom_apply]
  have LX : L X = y := by simp [L, eval₂AlgHom_apply]
  let H := L.comp e.toAlgHom
  have hH : H X = 0 := by
    change L (e X) = 0
    simpa only [hs, map_add, map_mul, LC, LX, JC] using hy
  let F : A →ₐ[ℂ] Polynomial B := H.comp CAlgHom
  let π : Polynomial (Polynomial B) →ₐ[ℂ] A := (qc_cc A).comp e.symm.toAlgHom
  have Fπ (p : Polynomial (Polynomial B)) : F (π p) = L p := by
    change H (C (qc_cc A (e.symm p))) = L p
    rw [qc_drop H hH]
    change L (e (e.symm p)) = L p
    rw [e.apply_symm_apply]
  let U : Polynomial B →ₐ[ℂ] A := π.comp CAlgHom
  let b : B →ₐ[ℂ] A := U.comp CAlgHom
  let j : A := π X
  have FU (p : Polynomial B) : F (U p) = J p := (Fπ (C p)).trans (LC p)
  have Fb (t : B) : F (b t) = C t := (FU (C t)).trans (JC t)
  have rel : b a * j + U f = 0 := by
    have he : π (e X) = 0 := by
      change qc_cc A (e.symm (e X)) = 0
      rw [e.symm_apply_apply]
      exact Polynomial.coeff_X_zero
    rw [hs, map_add, map_mul] at he
    exact he

  -- The reverse ideal containment makes (Z-u)/a regular on the fiber.
  let v : A := U k - j * U l
  have coord : U X - b u = b a * v := by
    have he := congrArg U hu
    simp only [map_sub, map_add, map_mul] at he
    change U X - b u = b a * U k + U f * U l at he
    dsimp only [v]
    linear_combination he + U l * rel
  have ca : (C a : Polynomial B) ≠ 0 := by simpa using ha
  have Fv : F v = X := by
    have he := congrArg F coord
    simp only [map_sub, map_mul, FU, Fb, JC, JX, z] at he
    apply mul_left_cancel₀ ca
    linear_combination -he
  let G : Polynomial B →ₐ[ℂ] A := eval₂AlgHom b v (fun _ => Commute.all _ _)
  have GC (t : B) : G (C t) = b t := by simp [G, eval₂AlgHom_apply]
  have GX : G X = v := by simp [G, eval₂AlgHom_apply]
  have hGJ : G.comp J = U := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro t
      change G (J (C t)) = U (C t)
      rw [JC, GC]
    · change G (J X) = U X
      simp only [JX, z, map_add, map_mul, GC, GX]
      linear_combination -coord
  have GJ (p : Polynomial B) : G (J p) = U p :=
    congrArg (fun K : Polynomial B →ₐ[ℂ] A => K p) hGJ
  let i : A →ₐ[ℂ] Polynomial (Polynomial B) := e.toAlgHom.comp CAlgHom
  have hi : Function.Injective i := e.injective.comp Polynomial.C_injective
  have hba : i (b a) ≠ 0 := by
    intro hz
    have hb : b a = 0 := hi (hz.trans (map_zero i).symm)
    exact ca (by rw [← Fb a, hb, map_zero])
  have Gy : G y = j := by
    have he := congrArg G hy
    simp only [map_add, map_mul, map_zero, GC, GJ] at he
    have hm : b a * G y = b a * j := by linear_combination he - rel
    apply hi
    apply mul_left_cancel₀ hba
    simpa only [map_mul] using congrArg i hm
  have hGL : G.comp L = π := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro p
      change G (L (C p)) = U p
      rw [LC, GJ]
    · change G (L X) = j
      rw [LX, Gy]
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_⟩
  · apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro t
      change F (G (C t)) = C t
      rw [GC, Fb]
    · change F (G X) = X
      rw [GX, Fv]
  · apply AlgHom.ext
    intro t
    change G (L (e (C t))) = t
    have he := congrArg
      (fun K : Polynomial (Polynomial B) →ₐ[ℂ] A => K (e (C t))) hGL
    change G (L (e (C t))) = qc_cc A (e.symm (e (C t))) at he
    rw [e.symm_apply_apply] at he
    exact he.trans Polynomial.coeff_C_zero
```
