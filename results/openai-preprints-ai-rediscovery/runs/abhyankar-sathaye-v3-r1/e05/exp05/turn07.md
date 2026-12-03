```lean
open MvPolynomial

theorem axis_affine_equiv {n : ℕ} (a : ℂ) (ha : a ≠ 0)
    (v : MvPolynomial (Fin n) ℂ) :
    ∃ φ : MvPolynomial (Fin (n+1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ,
      φ (X 0) = C a * (X 0 - rename Fin.succ v) := by
  let R := MvPolynomial (Fin (n+1)) ℂ
  let V : R := rename Fin.succ v
  let sub (z : R) : R →ₐ[ℂ] R := aeval (Fin.cases z (fun j => X j.succ))
  have sX (z : R) (i : Fin (n+1)) :
      sub z (X i) = (Fin.cases z (fun j => X j.succ) : Fin (n+1) → R) i := by
    dsimp only [sub, R]
    first | apply MvPolynomial.aeval_X | simp [MvPolynomial.aeval_def]
  have s0 (z : R) : sub z (X 0) = z := by simpa using sX z 0
  have ss (z : R) (j : Fin n) : sub z (X j.succ) = X j.succ := by
    simpa using sX z j.succ
  have sc (z : R) (b : ℂ) : sub z (C b) = C b := (sub z).commutes b
  have fixed (z : R) : sub z V = V := by
    have he : (sub z).comp (rename (R := ℂ) (Fin.succ : Fin n → Fin (n+1))) =
        rename Fin.succ := by
      ext1 i
      change sub z (rename Fin.succ (X i)) = rename Fin.succ (X i)
      simpa only [rename_X] using ss z i
    exact DFunLike.congr_fun he v
  let f := sub (C a * (X 0 - V))
  let g := sub (C a⁻¹ * X 0 + V)
  have hl : (C a⁻¹ : R) * C a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have hr : (C a : R) * C a⁻¹ = 1 := by rw [mul_comm, hl]
  have fg : f.comp g = AlgHom.id ℂ R := by
    ext1 i
    refine Fin.cases ?_ (fun j => ?_) i
    · change f (g (X 0)) = X 0
      simp only [f, g, s0, map_add, map_mul, sc, fixed, ← mul_assoc, hl, one_mul,
        sub_add_cancel]
    · change f (g (X j.succ)) = X j.succ
      simp only [f, g, ss]
  have gf : g.comp f = AlgHom.id ℂ R := by
    ext1 i
    refine Fin.cases ?_ (fun j => ?_) i
    · change g (f (X 0)) = X 0
      simp only [f, g, s0, map_sub, map_mul, sc, fixed, add_sub_cancel_right,
        ← mul_assoc, hr, one_mul]
    · change g (f (X j.succ)) = X j.succ
      simp only [f, g, ss]
  exact ⟨AlgEquiv.ofAlgHom f g fg gf, s0 _⟩

theorem axis_coordinate_of_dvd_graph {n : ℕ} (F : MvPolynomial (Fin (n+1)) ℂ)
    (v : MvPolynomial (Fin n) ℂ) (hnon : ¬ IsUnit F)
    (hdvd : F ∣ X 0 - rename Fin.succ v) :
    IsCoordinate (n+1) F := by
  obtain ⟨e, he⟩ := axis_affine_equiv (1 : ℂ) one_ne_zero v
  have hX : Irreducible (X (0 : Fin (n+1)) : MvPolynomial (Fin (n+1)) ℂ) :=
    prime_X.irreducible
  have hirr : Irreducible ((X 0 : MvPolynomial (Fin (n+1)) ℂ) - rename Fin.succ v) := by
    simpa only [he, map_one, one_mul] using (MulEquiv.irreducible_iff e).mpr hX
  obtain ⟨b, hb⟩ := hdvd
  have hub := (hirr.isUnit_or_isUnit hb).resolve_left hnon
  obtain ⟨hu, hdeg⟩ := isUnit_iff_totalDegree_of_isReduced.mp hub
  let d : ℂ := b.coeff 0
  have hb' : b = C d := totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hd : d ≠ 0 := isUnit_iff_ne_zero.mp hu
  obtain ⟨φ, hφ⟩ := axis_affine_equiv d⁻¹ (inv_ne_zero hd) v
  refine ⟨φ, 0, ?_⟩
  rw [hφ, hb, hb']
  calc
    C d⁻¹ * (F * C d) = (C d⁻¹ * C d) * F := by ring
    _ = F := by rw [← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]

theorem axis_coordinate_of_graph_relation {n : ℕ} (F : MvPolynomial (Fin (n+1)) ℂ)
    (w : MvPolynomial (Fin n) ℂ)
    (hpoint : ∃ z : Fin (n+1) → ℂ, eval z F = 0)
    (hp : ∃ p : Polynomial ℂ, F ∣ X 0 - Polynomial.aeval (rename Fin.succ w) p) :
    IsCoordinate (n+1) F := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨z, hz⟩ := hpoint
  have hn : ¬ IsUnit F := by
    intro hu
    have h := hu.map (eval z)
    rw [hz] at h
    exact not_isUnit_zero h
  apply axis_coordinate_of_dvd_graph F (Polynomial.aeval w p) hn
  rwa [← Polynomial.aeval_algHom_apply (rename (R := ℂ) (Fin.succ : Fin n → Fin (n+1))) w p]
```
