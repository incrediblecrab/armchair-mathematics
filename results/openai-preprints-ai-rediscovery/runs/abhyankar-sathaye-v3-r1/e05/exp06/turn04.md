```lean
open MvPolynomial

section PencilDescent

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

abbrev pencilIdeal (F : R) : Ideal R := Ideal.span {F}

noncomputable abbrev pencilReduce (F : R) :
    Polynomial R →ₐ[k] Polynomial (R ⧸ pencilIdeal F) :=
  Polynomial.mapAlgHom (Ideal.Quotient.mkₐ k (pencilIdeal F))

theorem pencil_reduce_zero (F : R) (p : Polynomial R) :
    pencilReduce (k := k) F p = 0 ↔ Polynomial.C F ∣ p := by
  change Polynomial.map (Ideal.Quotient.mk (pencilIdeal F)) p = 0 ↔ _
  rw [Polynomial.ext_iff, Polynomial.C_dvd_iff_dvd_coeff]
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem,
    pencilIdeal, Ideal.mem_span_singleton]

theorem pencil_reduce_eval {F : R} (σ : Polynomial R ≃ₐ[k] Polynomial R)
    (ht : σ (Polynomial.C F) = Polynomial.C F - Polynomial.X) (p : Polynomial R) :
    pencilReduce (k := k) F p = 0 ↔ Polynomial.eval F (σ p) = 0 := by
  rw [pencil_reduce_zero]
  change _ ↔ (σ p).IsRoot F
  rw [← Polynomial.dvd_iff_isRoot]
  have hs : Polynomial.X - Polynomial.C F = -(σ (Polynomial.C F)) := by rw [ht]; abel
  rw [hs, neg_dvd]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨σ a, map_mul σ _ _⟩
  · rintro ⟨a, ha⟩
    refine ⟨σ.symm a, σ.injective ?_⟩
    rwa [map_mul, AlgEquiv.apply_symm_apply]

theorem pencil_reduce_eq_eval {F : R} (σ : Polynomial R ≃ₐ[k] Polynomial R)
    (ht : σ (Polynomial.C F) = Polynomial.C F - Polynomial.X) (p q : Polynomial R) :
    pencilReduce (k := k) F p = pencilReduce (k := k) F q ↔
      Polynomial.eval F (σ p) = Polynomial.eval F (σ q) := by
  simpa only [map_sub, Polynomial.eval_sub, sub_eq_zero] using pencil_reduce_eval σ ht (p - q)

noncomputable def pencilForward (F : R) (σ : Polynomial R ≃ₐ[k] Polynomial R) :
    R →ₐ[k] Polynomial (R ⧸ pencilIdeal F) :=
  ((pencilReduce (k := k) F).comp σ.symm.toAlgHom).comp Polynomial.CAlgHom

theorem pencilForward_bijective {F : R} (σ : Polynomial R ≃ₐ[k] Polynomial R)
    (ht : σ (Polynomial.C F) = Polynomial.C F - Polynomial.X) :
    Function.Bijective (pencilForward F σ) := by
  constructor
  · intro x y h
    change pencilReduce (k := k) F (σ.symm (Polynomial.C x)) =
      pencilReduce (k := k) F (σ.symm (Polynomial.C y)) at h
    simpa only [AlgEquiv.apply_symm_apply, Polynomial.eval_C] using
      (pencil_reduce_eq_eval σ ht _ _).mp h
  · intro y
    obtain ⟨p, hp⟩ := Polynomial.map_surjective (Ideal.Quotient.mk (pencilIdeal F))
      Ideal.Quotient.mk_surjective y
    refine ⟨Polynomial.eval F (σ p), ?_⟩
    rw [← hp]
    change pencilReduce (k := k) F (σ.symm (Polynomial.C _)) = pencilReduce (k := k) F p
    apply (pencil_reduce_eq_eval σ ht _ _).mpr
    rw [AlgEquiv.apply_symm_apply, Polynomial.eval_C]

theorem pencilForward_F {F : R} (σ : Polynomial R ≃ₐ[k] Polynomial R)
    (ht : σ (Polynomial.C F) = Polynomial.C F - Polynomial.X)
    (hx : σ Polynomial.X = Polynomial.X) :
    pencilForward F σ F = Polynomial.X := by
  have h : pencilReduce (k := k) F Polynomial.X = Polynomial.X := Polynomial.map_X _
  rw [← h]
  change pencilReduce (k := k) F (σ.symm (Polynomial.C F)) = pencilReduce (k := k) F Polynomial.X
  apply (pencil_reduce_eq_eval σ ht _ _).mpr
  rw [AlgEquiv.apply_symm_apply, hx, Polynomial.eval_C, Polynomial.eval_X]

theorem pencilForward_endpoint {F : R} (σ : Polynomial R ≃ₐ[k] Polynomial R)
    (ht : σ (Polynomial.C F) = Polynomial.C F - Polynomial.X) (b : R) :
    pencilForward F σ (Polynomial.eval F (σ (Polynomial.C b))) =
      Polynomial.C (Ideal.Quotient.mk (pencilIdeal F) b) := by
  have h : pencilReduce (k := k) F (Polynomial.C b) =
      Polynomial.C (Ideal.Quotient.mk (pencilIdeal F) b) := Polynomial.map_C _ _
  rw [← h]
  apply (pencil_reduce_eq_eval σ ht (σ.symm (Polynomial.C _)) _).mpr
  rw [AlgEquiv.apply_symm_apply, Polynomial.eval_C]

end PencilDescent

#check Polynomial.mapAlgEquiv
#check Polynomial.mapEquiv_apply
#check Polynomial.mapEquiv_X
#check Polynomial.map_X
#check Polynomial.map_C
#check Polynomial.mapAlgHom_apply
#check AlgEquiv.ofBijective_apply
#check AlgEquiv.symm_apply_eq
#check AlgEquiv.trans_apply
#check Polynomial.algebraMap_apply
```

