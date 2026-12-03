```lean
open MvPolynomial

noncomputable def cyclicSpecialize {ι K : Type*} [CommRing K] [Algebra ℂ K] (c : K) :
    MvPolynomial (Option ι) ℂ →ₐ[ℂ] MvPolynomial ι K :=
  aeval (fun | none => C c | some i => X i)

theorem cyclicSpecialize_none {ι K : Type*} [CommRing K] [Algebra ℂ K] (c : K) :
    cyclicSpecialize (ι := ι) c (X none) = C c := aeval_X _ _

theorem cyclicSpecialize_some {ι K : Type*} [CommRing K] [Algebra ℂ K] (c : K) (i : ι) :
    cyclicSpecialize c (X (some i)) = X i := aeval_X _ _

noncomputable def cyclicFiberMap {ι κ K : Type*} [CommRing K] [Algebra ℂ K] (c : K)
    (q : MvPolynomial (Option ι) ℂ →ₐ[ℂ] MvPolynomial (Option κ) ℂ) :
    MvPolynomial ι K →ₐ[K] MvPolynomial κ K :=
  aeval (fun i => cyclicSpecialize c (q (X (some i))))

theorem cyclicFiberMap_X {ι κ K : Type*} [CommRing K] [Algebra ℂ K] (c : K)
    (q : MvPolynomial (Option ι) ℂ →ₐ[ℂ] MvPolynomial (Option κ) ℂ) (i : ι) :
    cyclicFiberMap c q (X i) = cyclicSpecialize c (q (X (some i))) := aeval_X _ _

theorem cyclicFiberMap_natural {ι κ K : Type*} [CommRing K] [Algebra ℂ K] (c : K)
    (q : MvPolynomial (Option ι) ℂ →ₐ[ℂ] MvPolynomial (Option κ) ℂ)
    (hz : q (X none) = X none) (f : MvPolynomial (Option ι) ℂ) :
    cyclicFiberMap c q (cyclicSpecialize c f) = cyclicSpecialize c (q f) := by
  have h : ((cyclicFiberMap c q).restrictScalars ℂ).comp (cyclicSpecialize c) =
      (cyclicSpecialize c).comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    change cyclicFiberMap c q (cyclicSpecialize c (X i)) = cyclicSpecialize c (q (X i))
    cases i with
    | none =>
      rw [hz, cyclicSpecialize_none, cyclicSpecialize_none]
      exact (cyclicFiberMap c q).commutes c
    | some i => rw [cyclicSpecialize_some, cyclicFiberMap_X]
  exact DFunLike.congr_fun h f

theorem cyclic_all_base_fibers {ι κ K : Type*} [CommRing K] [Algebra ℂ K] (c : K)
    (F : MvPolynomial (Option ι) ℂ)
    (q : MvPolynomial (Option ι) ℂ →ₐ[ℂ] MvPolynomial (Option κ) ℂ)
    (hq : Function.Surjective q) (hker : RingHom.ker q = Ideal.span {F})
    (hz : q (X none) = X none) :
    Nonempty ((MvPolynomial ι K ⧸ Ideal.span {cyclicSpecialize c F}) ≃ₐ[K]
      MvPolynomial κ K) := by
  classical
  choose g hg using fun j : κ => hq (X (some j))
  let b : MvPolynomial (Option κ) ℂ →ₐ[ℂ] MvPolynomial (Option ι) ℂ :=
    aeval (fun | none => X none | some j => g j)
  have hb0 : b (X none) = X none := aeval_X _ _
  have hb1 (j : κ) : b (X (some j)) = g j := aeval_X _ _
  have hsect : q.comp b = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    change q (b (X j)) = X j
    cases j with
    | none => rw [hb0, hz]
    | some j => rw [hb1, hg]
  have hqb (f) : q (b f) = f := DFunLike.congr_fun hsect f
  let I := Ideal.span {cyclicSpecialize c F}
  let p := Ideal.Quotient.mkₐ K I
  let Q := cyclicFiberMap c q
  let B := cyclicFiberMap c b
  have hQ (f) : Q (cyclicSpecialize c f) = cyclicSpecialize c (q f) :=
    cyclicFiberMap_natural c q hz f
  have hB (f) : B (cyclicSpecialize c f) = cyclicSpecialize c (b f) :=
    cyclicFiberMap_natural c b hb0 f
  have hQX (i) : Q (X i) = cyclicSpecialize c (q (X (some i))) := cyclicFiberMap_X c q i
  have hBX (j) : B (X j) = cyclicSpecialize c (b (X (some j))) := cyclicFiberMap_X c b j
  have hf : F ∈ RingHom.ker q := hker ▸ Ideal.subset_span (Set.mem_singleton F)
  change q F = 0 at hf
  have h0 : Q (cyclicSpecialize c F) = 0 := by rw [hQ, hf, map_zero]
  have hI (a) (ha : a ∈ I) : Q a = 0 := by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp ha
    rw [hd, map_mul, h0, zero_mul]
  let l := Ideal.Quotient.liftₐ I Q hI
  have hl (a) : l (p a) = Q a :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I Q hI) a
  have hbq (a) : p (cyclicSpecialize c (b (q a))) = p (cyclicSpecialize c a) := by
    have hm : b (q a) - a ∈ RingHom.ker q := by
      change q (b (q a) - a) = 0
      rw [map_sub, hqb, sub_self]
    rw [hker] at hm
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hm
    have hd' := congrArg (cyclicSpecialize c) hd
    rw [map_sub, map_mul] at hd'
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨_, hd'⟩)
  refine ⟨AlgEquiv.ofAlgHom l (p.comp B) ?_ ?_⟩
  · apply MvPolynomial.algHom_ext
    intro j
    change l (p (B (X j))) = X j
    rw [hl, hBX, hQ, hqb, cyclicSpecialize_some]
  · have hinv : (p.comp B).comp Q = p := by
      apply MvPolynomial.algHom_ext
      intro i
      change p (B (Q (X i))) = p (X i)
      rw [hQX, hB, hbq, cyclicSpecialize_some]
    apply AlgHom.ext
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
    change p (B (l (p f))) = p f
    rw [hl]
    exact DFunLike.congr_fun hinv f
```
