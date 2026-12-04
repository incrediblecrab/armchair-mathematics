```lean
private noncomputable def amcMap {U V : Type}
    [CommRing U] [Algebra ℂ U] [CommRing V] [Algebra ℂ V]
    (g : U →ₐ[ℂ] Polynomial V) (v : Polynomial V) :
    Polynomial U →ₐ[ℂ] Polynomial V :=
  Polynomial.eval₂AlgHom g v (fun u => by
    change g u * v = v * g u
    exact mul_comm (g u) v)

private theorem amcMap_C {U V : Type}
    [CommRing U] [Algebra ℂ U] [CommRing V] [Algebra ℂ V]
    (g : U →ₐ[ℂ] Polynomial V) (v : Polynomial V) (u : U) :
    amcMap g v (Polynomial.C u) = g u := by
  simp [amcMap, Polynomial.eval₂AlgHom_apply]

private theorem amcMap_X {U V : Type}
    [CommRing U] [Algebra ℂ U] [CommRing V] [Algebra ℂ V]
    (g : U →ₐ[ℂ] Polynomial V) (v : Polynomial V) :
    amcMap g v Polynomial.X = v := by
  simp [amcMap, Polynomial.eval₂AlgHom_apply]

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
theorem affine_modification_counterexample_criterion
    (n : ℕ) (a f : MvPolynomial (Fin n) ℂ)
    (T : Polynomial (MvPolynomial (Fin n) ℂ) ≃ₐ[ℂ]
      Polynomial (MvPolynomial (Fin n) ℂ))
    (h : Polynomial (MvPolynomial (Fin n) ℂ))
    (ht : T Polynomial.X = Polynomial.X)
    (ha : T (Polynomial.C a) = Polynomial.C a)
    (hf : T (Polynomial.C f) = Polynomial.C f + Polynomial.X + Polynomial.C a * h) :
    let R := MvPolynomial (Fin n) ℂ
    let B := Polynomial R ⧸ Ideal.span
      ({Polynomial.C f - Polynomial.C a * Polynomial.X} : Set (Polynomial R))
    Nonempty (Polynomial B ≃ₐ[ℂ] Polynomial R) ∧
      (¬ Nonempty (B ≃ₐ[ℂ] R) → ¬ P) := by
  classical
  let R := MvPolynomial (Fin n) ℂ
  let s : Polynomial R := Polynomial.C f - Polynomial.C a * Polynomial.X
  let I : Ideal (Polynomial R) := Ideal.span {s}
  let B := Polynomial R ⧸ I
  change Nonempty (Polynomial B ≃ₐ[ℂ] Polynomial R) ∧
    (¬ Nonempty (B ≃ₐ[ℂ] R) → ¬ P)
  let pr : Polynomial R →ₐ[ℂ] B := Ideal.Quotient.mkₐ ℂ I
  have hpr : Function.Surjective pr := by
    first | exact Ideal.Quotient.mk_surjective | exact Ideal.Quotient.mk_surjective I
  have prs : pr s = 0 := by
    change Ideal.Quotient.mk I s = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton s))
  have prf : pr (Polynomial.C f) = pr (Polynomial.C a) * pr Polynomial.X := by
    apply sub_eq_zero.mp
    simpa only [s, map_sub, map_mul] using prs
  have extP {U V : Type} [CommRing U] [Algebra ℂ U] [CommRing V] [Algebra ℂ V]
      (u v : Polynomial U →ₐ[ℂ] Polynomial V)
      (hc : ∀ r : U, u (Polynomial.C r) = v (Polynomial.C r))
      (hx : u Polynomial.X = v Polynomial.X) : u = v := by
    apply Polynomial.algHom_ext'
    · exact AlgHom.ext hc
    · exact hx

  let cR : R →ₐ[ℂ] Polynomial R := Polynomial.CAlgHom
  let cB : B →ₐ[ℂ] Polynomial B := Polynomial.CAlgHom
  let i : R →ₐ[ℂ] B := pr.comp cR
  let J : Polynomial R →ₐ[ℂ] Polynomial B :=
    amcMap (U := R) (V := B) (cB.comp i) Polynomial.X
  have JC (r : R) : J (Polynomial.C r) = Polynomial.C (pr (Polynomial.C r)) :=
    amcMap_C (U := R) (V := B) (cB.comp i) Polynomial.X r
  have JX : J Polynomial.X = Polynomial.X :=
    amcMap_X (U := R) (V := B) (cB.comp i) Polynomial.X
  let M : Polynomial R →ₐ[ℂ] Polynomial B := J.comp T.toAlgHom
  let G : Polynomial R →ₐ[ℂ] Polynomial B :=
    amcMap (U := R) (V := B) (M.comp cR) (Polynomial.C (pr Polynomial.X) + J h)
  have GC (r : R) : G (Polynomial.C r) = J (T (Polynomial.C r)) :=
    amcMap_C (U := R) (V := B) (M.comp cR) (Polynomial.C (pr Polynomial.X) + J h) r
  have GX : G Polynomial.X = Polynomial.C (pr Polynomial.X) + J h :=
    amcMap_X (U := R) (V := B) (M.comp cR) (Polynomial.C (pr Polynomial.X) + J h)
  have Gs : G s = Polynomial.X := by
    simp only [s, map_sub, map_mul, GC, GX, hf, ha, map_add, JC, JX, prf] <;> ring

  have tx : T.symm Polynomial.X = Polynomial.X :=
    T.injective (by rw [T.apply_symm_apply, ht])
  have ta : T.symm (Polynomial.C a) = Polynomial.C a :=
    T.injective (by rw [T.apply_symm_apply, ha])
  have tf : T.symm (Polynomial.C f) =
      Polynomial.C f - Polynomial.X - Polynomial.C a * T.symm h := by
    apply T.injective
    simp only [T.apply_symm_apply, map_sub, map_mul, hf, ht, ha] <;> ring
  let V : Polynomial R →ₐ[ℂ] Polynomial R := amcMap (U := R) (V := R) cR s
  have VC (r : R) : V (Polynomial.C r) = Polynomial.C r :=
    amcMap_C (U := R) (V := R) cR s r
  have VX : V Polynomial.X = s := amcMap_X (U := R) (V := R) cR s
  let N : Polynomial R →ₐ[ℂ] Polynomial R := V.comp T.symm.toAlgHom
  let L : Polynomial R →ₐ[ℂ] Polynomial R :=
    amcMap (U := R) (V := R) (N.comp cR) (Polynomial.X - N h)
  have LC (r : R) : L (Polynomial.C r) = V (T.symm (Polynomial.C r)) :=
    amcMap_C (U := R) (V := R) (N.comp cR) (Polynomial.X - N h) r
  have LX : L Polynomial.X = Polynomial.X - V (T.symm h) :=
    amcMap_X (U := R) (V := R) (N.comp cR) (Polynomial.X - N h)
  have Ls : L s = 0 := by
    simp only [s, map_sub, map_mul, LC, LX, tf, ta, VC, VX] <;> ring
  have hI : I ≤ RingHom.ker L.toRingHom := by
    apply Ideal.span_le.mpr
    intro z hz
    have hz' : z = s := hz
    rw [hz']
    exact Ls
  let k : B →+* Polynomial R :=
    Ideal.Quotient.lift I L.toRingHom (fun z hz => hI hz)
  have kpr (p : Polynomial R) : k (pr p) = L p := rfl
  let K : B →ₐ[ℂ] Polynomial R :=
    { k with commutes' := fun c =>
        (congrArg k (pr.commutes c).symm).trans ((kpr _).trans (L.commutes c)) }
  have Kpr (p : Polynomial R) : K (pr p) = L p := kpr p
  let F : Polynomial B →ₐ[ℂ] Polynomial R := amcMap (U := B) (V := R) K s
  have FC (b : B) : F (Polynomial.C b) = K b :=
    amcMap_C (U := B) (V := R) K s b
  have FX : F Polynomial.X = s := amcMap_X (U := B) (V := R) K s

  have hFJ : F.comp J = N := by
    apply extP (U := R) (V := R)
    · intro r
      change F (J (Polynomial.C r)) = V (T.symm (Polynomial.C r))
      rw [JC, FC, Kpr, LC]
    · change F (J Polynomial.X) = V (T.symm Polynomial.X)
      rw [JX, FX, tx, VX]
  have FJ (p : Polynomial R) : F (J p) = V (T.symm p) :=
    DFunLike.congr_fun hFJ p
  have hGV : G.comp V = M := by
    apply extP (U := R) (V := B)
    · intro r
      change G (V (Polynomial.C r)) = J (T (Polynomial.C r))
      rw [VC, GC]
    · change G (V Polynomial.X) = J (T Polynomial.X)
      rw [VX, Gs, ht, JX]
  have GV (p : Polynomial R) : G (V p) = J (T p) :=
    DFunLike.congr_fun hGV p
  have hGL : G.comp L = cB.comp pr := by
    apply extP (U := R) (V := B)
    · intro r
      change G (L (Polynomial.C r)) = Polynomial.C (pr (Polynomial.C r))
      rw [LC, GV, T.apply_symm_apply, JC]
    · change G (L Polynomial.X) = Polynomial.C (pr Polynomial.X)
      rw [LX, map_sub, GX, GV, T.apply_symm_apply, add_sub_cancel_right]
  have hFG : F.comp G = AlgHom.id ℂ (Polynomial R) := by
    apply extP (U := R) (V := R)
    · intro r
      change F (G (Polynomial.C r)) = Polynomial.C r
      rw [GC, FJ, T.symm_apply_apply, VC]
    · change F (G Polynomial.X) = Polynomial.X
      rw [GX, map_add, FC, Kpr, LX, FJ, sub_add_cancel]
  have hGF : G.comp F = AlgHom.id ℂ (Polynomial B) := by
    apply extP (U := B) (V := B)
    · intro b
      obtain ⟨p, rfl⟩ := hpr b
      change G (F (Polynomial.C (pr p))) = Polynomial.C (pr p)
      rw [FC, Kpr]
      exact DFunLike.congr_fun hGL p
    · change G (F Polynomial.X) = Polynomial.X
      rw [FX, Gs]
  let e : Polynomial B ≃ₐ[ℂ] Polynomial R := AlgEquiv.ofAlgHom F G hFG hGF
  refine ⟨⟨e⟩, ?_⟩
  intro hbad hP
  let E : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] Polynomial R :=
    MvPolynomial.finSuccEquiv ℂ n
  have ft : Algebra.FiniteType ℂ B := by
    first
    | infer_instance
    | exact Algebra.FiniteType.of_surjective (pr.comp E.toAlgHom) (hpr.comp E.surjective)
  exact hbad (hP n B ft ⟨e.trans E.symm⟩)
```
