```lean
open MvPolynomial in
set_option maxHeartbeats 800000 in
theorem irreducible_parallel_slices_of_polynomial_slice {m : ℕ}
    (F : MvPolynomial (Fin (m + 2)) ℂ)
    (hF : QuotientIsPolynomialRing (m + 2) F) (c₀ : ℂ)
    (h₀ : QuotientIsPolynomialRing (m + 1)
      (aeval (Fin.cases (C c₀) (fun j : Fin (m + 1) => X j)) F))
    (c : ℂ) :
    Irreducible (aeval (Fin.cases (C c) (fun j : Fin (m + 1) => X j)) F :
      MvPolynomial (Fin (m + 1)) ℂ) := by
  let A := MvPolynomial (Fin (m + 2)) ℂ
  let B := MvPolynomial (Fin (m + 1)) ℂ
  let r (a : ℂ) : A →ₐ[ℂ] B := aeval (Fin.cases (C a) (fun j => X j))
  let b : B →ₐ[ℂ] A := rename Fin.succ
  change Irreducible (r c F)
  have hrX (a : ℂ) (i : Fin (m + 2)) :
      r a (X i) = (Fin.cases (C a) (fun j => X j) : Fin (m + 2) → B) i :=
    MvPolynomial.aeval_X _ _
  have hr0 (a : ℂ) : r a (X 0) = C a := by simpa using hrX a 0
  have hrs (a : ℂ) (i : Fin (m + 1)) : r a (X i.succ) = X i := by
    simpa using hrX a i.succ
  have hb (i : Fin (m + 1)) : b (X i) = X i.succ := by simp [b]
  have hsec (a : ℂ) (s : B) : r a (b s) = s := by
    have H : (r a).comp b = AlgHom.id ℂ B := by
      apply MvPolynomial.algHom_ext
      intro i
      change r a (b (X i)) = X i
      rw [hb, hrs]
    exact DFunLike.congr_fun H s
  let I (a : ℂ) : Ideal A := Ideal.span {X 0 - C a}
  have hker (a : ℂ) : RingHom.ker (r a) = I a := by
    let π := Ideal.Quotient.mkₐ ℂ (I a)
    have hπ : π (X 0) = π (C a) :=
      Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
    have H : (π.comp b).comp (r a) = π := by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change π (b (r a (X 0))) = π (X 0)
        rw [hr0, (show b (C a) = C a from b.commutes a)]
        exact hπ.symm
      · change π (b (r a (X j.succ))) = π (X j.succ)
        rw [hrs, hb]
    apply le_antisymm
    · intro s hs
      change r a s = 0 at hs
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change π s = 0
      have he : π (b (r a s)) = π s := DFunLike.congr_fun H s
      rw [← he, hs, map_zero, map_zero]
    · apply Ideal.span_le.mpr
      intro s hs
      obtain rfl := Set.mem_singleton_iff.mp hs
      change r a (X 0 - C a) = 0
      rw [map_sub, hr0, (show r a (C a) = C a from (r a).commutes a), sub_self]
  obtain ⟨e⟩ := hF
  let q : A →ₐ[ℂ] B := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have hq : Function.Surjective q :=
    e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ _)
  have hkq : RingHom.ker q = Ideal.span {F} := by
    ext s
    change e (Ideal.Quotient.mk (Ideal.span {F}) s) = 0 ↔ s ∈ Ideal.span {F}
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  let u : B := q (X 0)
  let J (a : ℂ) : Ideal B := Ideal.span {u - C a}
  have square (a : ℂ) :
      Nonempty ((B ⧸ Ideal.span {r a F}) ≃ₐ[ℂ] (B ⧸ J a)) := by
    let t := Ideal.Quotient.mkₐ ℂ (J a)
    apply fixedSquare_quotient F q (r a) b t hq
      (Ideal.Quotient.mkₐ_surjective ℂ _) (hsec a) hkq
    have ht : RingHom.ker t = J a := by
      ext s
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [ht, hker]
    change Ideal.map q (Ideal.span {X 0 - C a}) = Ideal.span {u - C a}
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {q (X 0 - C a)} = Ideal.span {u - C a}
    rw [map_sub, (show q (C a) = C a from q.commutes a)]
  obtain ⟨s₀⟩ := square c₀
  obtain ⟨v₀⟩ := h₀
  have hu₀ : QuotientIsPolynomialRing (m + 1) (u - C c₀) :=
    ⟨s₀.symm.trans v₀⟩
  have hir : Irreducible (u - C c) := by
    have H := allFibers_irreducible (by omega : 1 ≤ m + 1) hu₀ (c - c₀)
    have he : u - C c₀ - C (c - c₀) = u - C c := by rw [map_sub]; abel
    rwa [he] at H
  have hJ : (J c).IsPrime := (Ideal.span_singleton_prime hir.ne_zero).mpr hir.prime
  letI : IsDomain (B ⧸ J c) := (Ideal.Quotient.isDomain_iff_prime _).mpr hJ
  obtain ⟨sc⟩ := square c
  have hp : (Ideal.span {r c F}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp (Function.Injective.isDomain sc sc.injective)
  suffices hn : r c F ≠ 0 from ((Ideal.span_singleton_prime hn).mp hp).irreducible
  intro hz
  have hvan (s : A) (hs : s ∈ Ideal.span {F}) : r c s = 0 := by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hs
    rw [hw, map_mul, hz, zero_mul]
  let l := Ideal.Quotient.liftₐ (Ideal.span {F}) (r c) hvan
  let f : B →ₐ[ℂ] B := l.comp e.symm.toAlgHom
  have hf (s : A) : f (q s) = r c s := by
    change l (e.symm (e ((Ideal.Quotient.mkₐ ℂ (Ideal.span {F})) s))) = r c s
    exact (congrArg l (e.symm_apply_apply _)).trans
      (DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp _ (r c) hvan) s)
  have hsur : Function.Surjective f :=
    fun s => ⟨q (b s), (hf _).trans (hsec c s)⟩
  apply hir.ne_zero
  apply sub_eq_zero.mpr
  apply pencil_hopfian f.toRingHom hsur
  exact (hf (X 0)).trans ((hr0 c).trans (f.commutes c).symm)
```
