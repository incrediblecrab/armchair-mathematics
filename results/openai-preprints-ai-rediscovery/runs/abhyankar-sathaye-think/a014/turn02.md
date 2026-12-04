```lean
open MvPolynomial

noncomputable def axisSlice {m : ℕ} (c : ℂ) :
    MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  aeval (Fin.cases (C c) X)

theorem axisSlice_X {m : ℕ} (c : ℂ) (i : Fin (m + 1)) :
    axisSlice c (X i) = (Fin.cases (C c) X : Fin (m + 1) → MvPolynomial (Fin m) ℂ) i :=
  MvPolynomial.aeval_X _ _

theorem axisSlice_quotient_equiv {m : ℕ} (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (c : ℂ) :
    Nonempty ((MvPolynomial (Fin m) ℂ ⧸ Ideal.span {axisSlice c F}) ≃ₐ[ℂ]
      (MvPolynomial (Fin m) ℂ ⧸ Ideal.span {e (Ideal.Quotient.mk _ (X 0)) - C c})) := by
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let B := MvPolynomial (Fin m) ℂ
  let r : R →ₐ[ℂ] B := axisSlice c
  let b : B →ₐ[ℂ] R := rename Fin.succ
  let q := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have h0 : r (X 0) = C c := by simpa using axisSlice_X (m := m) c 0
  have hs (j : Fin m) : r (X j.succ) = X j := by simpa using axisSlice_X c j.succ
  have hbX (j : Fin m) : b (X j) = X j.succ := by simp only [b, rename_X]
  have hb : ∀ f, r (b f) = f := by
    have h : r.comp b = AlgHom.id ℂ B := by
      apply MvPolynomial.algHom_ext
      intro j
      change r (b (X j)) = X j
      rw [hbX, hs]
    exact fun f => DFunLike.congr_fun h f
  let I : Ideal R := Ideal.span {X 0 - C c}
  let π := Ideal.Quotient.mkₐ ℂ I
  have hπ : (π.comp b).comp r = π := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change π (b (r (X 0))) = π (X 0)
      rw [h0, show b (C c) = C c from b.commutes c]
      exact (Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))).symm
    · change π (b (r (X j.succ))) = π (X j.succ)
      rw [hs, hbX]
  have hr : RingHom.ker r = I := by
    apply le_antisymm
    · intro f hf
      change r f = 0 at hf
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change π f = 0
      have hh : π (b (r f)) = π f := DFunLike.congr_fun hπ f
      rw [← hh, hf, map_zero, map_zero]
    · apply Ideal.span_le.mpr
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      change r (X 0 - C c) = 0
      rw [map_sub, h0, show r (C c) = C c from r.commutes c, sub_self]
  let K : Ideal B := Ideal.span {q (X 0) - C c}
  let t := Ideal.Quotient.mkₐ ℂ K
  have ht : RingHom.ker t = K := by
    ext z
    exact Ideal.Quotient.eq_zero_iff_mem
  have hmap : Ideal.map q (RingHom.ker r) = RingHom.ker t := by
    rw [hr, ht]
    change Ideal.map q (Ideal.span {X 0 - C c}) = Ideal.span {q (X 0) - C c}
    rw [Ideal.map_span, Set.image_singleton, map_sub, show q (C c) = C c from q.commutes c]
  have hk : RingHom.ker q = Ideal.span {F} := by
    ext z
    change e (Ideal.Quotient.mk _ z) = 0 ↔ _
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  exact Problem.fixedSquare_quotient F q r b t
    (e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ _))
    (Ideal.Quotient.mkₐ_surjective ℂ _) hb hk hmap

theorem irreducible_axisSlices_of_polynomial_slice {m : ℕ} (hm : 1 ≤ m)
    {F : MvPolynomial (Fin (m + 1)) ℂ} (hF : QuotientIsPolynomialRing (m + 1) F)
    {a : ℂ} (ha : QuotientIsPolynomialRing m (axisSlice a F)) (c : ℂ) :
    Irreducible (axisSlice c F) := by
  obtain ⟨e⟩ := hF
  let B := MvPolynomial (Fin m) ℂ
  let u : B := e (Ideal.Quotient.mk _ (X 0))
  obtain ⟨ea⟩ := axisSlice_quotient_equiv F e a
  obtain ⟨η⟩ := ha
  have hu : QuotientIsPolynomialRing m (u - C a) := ⟨ea.symm.trans η⟩
  have hi : Irreducible (u - C c) := by
    have h := Problem.allFibers_irreducible hm hu (c - a)
    have he : u - C a - C (c - a) = u - C c := by rw [map_sub]; abel
    rwa [he] at h
  let J : Ideal B := Ideal.span {u - C c}
  letI : J.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  let L : Ideal B := Ideal.span {axisSlice c F}
  obtain ⟨ec⟩ : Nonempty ((B ⧸ L) ≃ₐ[ℂ] (B ⧸ J)) := axisSlice_quotient_equiv F e c
  have hp : L.IsPrime := (Ideal.Quotient.isDomain_iff_prime L).mp
    (Function.Injective.isDomain ec ec.injective)
  have hn : axisSlice c F ≠ 0 := by
    intro hz
    let s := Ideal.Quotient.mkₐ ℂ L
    have hinj : Function.Injective s := by
      intro x y h
      have hxy : x - y ∈ Ideal.span {axisSlice c F} := Ideal.Quotient.eq.mp h
      rw [hz, Ideal.span_singleton_zero, Ideal.mem_bot] at hxy
      exact sub_eq_zero.mp hxy
    let d := ec.symm.trans (AlgEquiv.ofBijective s
      ⟨hinj, Ideal.Quotient.mkₐ_surjective ℂ L⟩).symm
    let π := Ideal.Quotient.mkₐ ℂ J
    let v := d.toAlgHom.comp π
    have hv : Function.Surjective v := d.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ J)
    apply hi.ne_zero
    apply Problem.pencil_hopfian v.toRingHom hv
    have hk : π (u - C c) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    change d (π (u - C c)) = d (π 0)
    rw [hk, map_zero]
  exact ((Ideal.span_singleton_prime hn).mp hp).irreducible
```
