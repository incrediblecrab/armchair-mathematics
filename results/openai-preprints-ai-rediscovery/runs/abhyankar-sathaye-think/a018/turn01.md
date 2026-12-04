```lean
open scoped Polynomial

/-- A denominator in a rational section chart can be replaced by one that
restricts to `1` on the entire special fiber. -/
theorem chart_dvd_after_unit_constant_multiplier
    {k A R : Type*} [CommRing k] [CommRing A] [IsNoetherianRing A]
    [CommRing R] [IsDomain R] [Algebra k A] [Algebra k R]
    (π : R →ₐ[k] A) (b : A →ₐ[k] R) (F : R) (hF : F ≠ 0)
    (hsec : ∀ a, π (b a) = a) (hker : RingHom.ker π = Ideal.span {F})
    (p q : A[X])
    (h : Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) q ∣
      Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) p) :
    ∃ v : A[X], q ∣ (1 - Polynomial.X * v) * p := by
  classical
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  let ev := Polynomial.evalRingHom (0 : A)
  change E q ∣ E p at h
  have hπF : π F = 0 := by
    change F ∈ RingHom.ker π
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton F)
  have eC (a : A) : E (Polynomial.C a) = b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have eX : E Polynomial.X = F := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have evC (a : A) : ev (Polynomial.C a) = a := Polynomial.eval_C
  have evX : ev Polynomial.X = 0 := Polynomial.eval_X
  have red (f : A[X]) : π (E f) = ev f := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, hf, hg]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, eC, eX, hsec, hπF, evC, evX]
  let I : Ideal A[X] := Ideal.span {q}
  let S := A[X] ⧸ I
  let Q : A[X] →+* S := Ideal.Quotient.mk I
  have hq : Q q = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton q))
  let L : Set (Ideal S) := {J | ∃ f : A[X],
    E q ∣ E f ∧ Q f ∣ Q p ∧ J = Ideal.span {Q f}}
  obtain ⟨J, hJ, hmax⟩ :=
    (wellFounded_gt : WellFounded ((· > ·) : Ideal S → Ideal S → Prop)).has_min L
      ⟨Ideal.span {Q p}, p, h, dvd_rfl, rfl⟩
  obtain ⟨f, ⟨r, hr⟩, hfp, rfl⟩ := hJ
  obtain ⟨s, hs⟩ : F ∣ r - b (π r) := by
    apply Ideal.mem_span_singleton.mp
    rw [← hker]
    change π (r - b (π r)) = 0
    rw [map_sub, hsec, sub_self]
  have hred : ev f = ev q * π r := by
    simpa only [map_mul, red] using congrArg π hr
  have hxdiv : Polynomial.X - Polynomial.C (0 : A) ∣
      f - q * Polynomial.C (π r) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    change ev (f - q * Polynomial.C (π r)) = 0
    rw [map_sub, map_mul, evC, hred, sub_self]
  obtain ⟨g, hg⟩ : Polynomial.X ∣ f - q * Polynomial.C (π r) := by
    simpa only [map_zero, sub_zero] using hxdiv
  have hfg : Q f = Q Polynomial.X * Q g := by
    simpa only [map_sub, map_mul, hq, zero_mul, sub_zero] using congrArg Q hg
  have hgdiv : E q ∣ E g := by
    refine ⟨s, mul_left_cancel₀ hF ?_⟩
    calc
      F * E g = E f - E q * b (π r) := by
        simpa only [map_sub, map_mul, eC, eX] using (congrArg E hg).symm
      _ = E q * (r - b (π r)) := by rw [hr, mul_sub]
      _ = F * (E q * s) := by rw [hs]; ring
  have hgf : Q g ∣ Q f := ⟨Q Polynomial.X, hfg.trans (mul_comm _ _)⟩
  have hle : (Ideal.span {Q f} : Ideal S) ≤ Ideal.span {Q g} := by
    apply Ideal.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact Ideal.mem_span_singleton.mpr hgf
  have hback : (Ideal.span {Q g} : Ideal S) ≤ Ideal.span {Q f} := by
    by_contra hn
    exact hmax (Ideal.span {Q g}) ⟨g, hgdiv, hgf.trans hfp, rfl⟩
      (lt_of_le_not_ge hle hn)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp
    (hback (Ideal.subset_span (Set.mem_singleton (Q g))))
  obtain ⟨v, hv⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective Q) d
  have hzero : (1 - Q Polynomial.X * Q v) * Q f = 0 := calc
    _ = Q f - Q Polynomial.X * (Q f * d) := by rw [hv]; ring
    _ = 0 := by rw [← hd, ← hfg, sub_self]
  obtain ⟨t, ht⟩ := hfp
  refine ⟨v, Ideal.mem_span_singleton.mp ?_⟩
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change Q ((1 - Polynomial.X * v) * p) = 0
  rw [map_mul, map_sub, map_one, map_mul, ht, ← mul_assoc, hzero, zero_mul]
```
