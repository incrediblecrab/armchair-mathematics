```lean
open scoped Polynomial

private theorem chart_aeval_mem {R : Type*} [CommRing R] [Algebra ℂ R]
    (S : Subalgebra ℂ R) {x : R} (hx : x ∈ S) (p : ℂ[X]) :
    Polynomial.aeval x p ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact S.add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X]
    exact S.mul_mem (S.algebraMap_mem a) (S.pow_mem hx n)

theorem pair_chart_cancel_denominator {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (w v : R) (hn : ∀ a : ℂ, w - algebraMap ℂ R a ≠ 0)
    (hind : ∀ a : ℂ, Function.Injective
      (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {w - algebraMap ℂ R a}) v) :
        ℂ[X] →ₐ[ℂ] (R ⧸ Ideal.span {w - algebraMap ℂ R a})))
    (k : ℂ[X]) (hk : k ≠ 0) (r : R)
    (hr : Polynomial.aeval w k * r ∈ Algebra.adjoin ℂ ({w, v} : Set R)) :
    r ∈ Algebra.adjoin ℂ ({w, v} : Set R) := by
  classical
  let S := Algebra.adjoin ℂ ({w, v} : Set R)
  let b := Polynomial.aeval v
  let E := Polynomial.eval₂AlgHom b w (fun _ => Commute.all _ _)
  have hwS : w ∈ S := Algebra.subset_adjoin (by simp)
  have hvS : v ∈ S := Algebra.subset_adjoin (by simp)
  have hbC (a : ℂ) : b (Polynomial.C a) = algebraMap ℂ R a := Polynomial.aeval_C _ _
  have hEX : E Polynomial.X = w := by simp [E, Polynomial.eval₂AlgHom_apply]
  have hEC (p : ℂ[X]) : E (Polynomial.C p) = b p := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hSE : S ≤ E.range := by
    apply Algebra.adjoin_le
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · subst x
      exact ⟨_, hEX⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨Polynomial.C Polynomial.X, (hEC _).trans (Polynomial.aeval_X v)⟩
  have hES (p : (ℂ[X])[X]) : E p ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hEC, hEX]
      exact S.mul_mem (chart_aeval_mem S hvS a) (S.pow_mem hwS n)
  have peel (a : ℂ) (t : R) (ht : (w - algebraMap ℂ R a) * t ∈ S) : t ∈ S := by
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {w - algebraMap ℂ R a})
    have he : q.comp b = Polynomial.aeval (q v) := by
      apply Polynomial.algHom_ext
      change q (Polynomial.aeval v Polynomial.X) = Polynomial.aeval (q v) Polynomial.X
      rw [Polynomial.aeval_X, Polynomial.aeval_X]
    have hi : Function.Injective ((Ideal.Quotient.mkₐ ℂ (Ideal.span {w - b (Polynomial.C a)})).comp b) := by
      rw [hbC]
      change Function.Injective (q.comp b)
      rw [he]
      exact hind a
    obtain ⟨p, hp⟩ := hSE ht
    obtain ⟨u, _, hu⟩ := Problem.chart_cancel_linear_power b w (Polynomial.C a)
      (by simpa only [hbC] using hn a) hi 1 t p (by simpa only [pow_one, hbC] using hp.symm)
    rw [hu]
    exact hES u
  have strip (s : Multiset ℂ) : ∀ t : R,
      Polynomial.aeval w ((s.map (fun a => Polynomial.X - Polynomial.C a)).prod) * t ∈ S →
      t ∈ S := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro t ht
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, mul_assoc] at ht
      exact ih t (peel a _ ht)
  let roots := (k.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod
  have he : Polynomial.aeval w k =
      algebraMap ℂ R k.leadingCoeff * Polynomial.aeval w roots := by
    calc
      _ = Polynomial.aeval w (Polynomial.C k.leadingCoeff * roots) :=
        congrArg (Polynomial.aeval w) (IsAlgClosed.splits k).eq_prod_roots
      _ = _ := by rw [map_mul, Polynomial.aeval_C]
  change Polynomial.aeval w k * r ∈ S at hr
  rw [he] at hr
  have hr' : Polynomial.aeval w roots * (algebraMap ℂ R k.leadingCoeff * r) ∈ S := by
    convert hr using 1 <;> ring
  have H := S.mul_mem (S.algebraMap_mem k.leadingCoeff⁻¹) (strip k.roots _ hr')
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hk),
    map_one, one_mul] at H

theorem affine_lift_generates_of_fiberwise_independent
    {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (ι : R →ₐ[ℂ] (ℂ[X])[X]) (hinj : Function.Injective ι) (w v : R)
    (hw : ι w = Polynomial.C (Polynomial.X : ℂ[X])) (hv : (ι v).natDegree = 1)
    (hind : ∀ a : ℂ, Function.Injective
      (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {w - algebraMap ℂ R a}) v) :
        ℂ[X] →ₐ[ℂ] (R ⧸ Ideal.span {w - algebraMap ℂ R a}))) :
    Algebra.adjoin ℂ ({w, v} : Set R) = ⊤ := by
  classical
  let S := Algebra.adjoin ℂ ({w, v} : Set R)
  let T := S.map ι
  have hwS : w ∈ S := Algebra.subset_adjoin (by simp)
  have hvS : v ∈ S := Algebra.subset_adjoin (by simp)
  have hiW (p : ℂ[X]) : ι (Polynomial.aeval w p) = Polynomial.C p := by
    have he : ι.comp (Polynomial.aeval w) =
        (Polynomial.CAlgHom : ℂ[X] →ₐ[ℂ] (ℂ[X])[X]) := by
      apply Polynomial.algHom_ext
      change ι (Polynomial.aeval w Polynomial.X) = Polynomial.C Polynomial.X
      rw [Polynomial.aeval_X, hw]
    exact DFunLike.congr_fun he p
  have hC (p : ℂ[X]) : Polynomial.C p ∈ T :=
    ⟨_, chart_aeval_mem S hwS p, hiW p⟩
  let k := (ι v).coeff 1
  let d := (ι v).coeff 0
  have hk : k ≠ 0 := by
    change (ι v).coeff 1 ≠ 0
    rw [← hv]
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro hz
    simp [hz] at hv
  have hlin : ι v = Polynomial.C k * Polynomial.X + Polynomial.C d := by
    apply Polynomial.ext
    intro n
    cases n with
    | zero => simp [d, Polynomial.coeff_C_mul]
    | succ n =>
      cases n with
      | zero => simp [k, Polynomial.coeff_C_mul]
      | succ n =>
        have hz : (ι v).coeff (n + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] using hz
  have hZ : Polynomial.C k * Polynomial.X ∈ T := by
    have H := T.sub_mem (show ι v ∈ T from ⟨v, hvS, rfl⟩) (hC d)
    rwa [hlin, add_sub_cancel_right] at H
  have clear (p : (ℂ[X])[X]) : ∃ j : ℕ, (Polynomial.C k)^j * p ∈ T := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨i, hi⟩ := hp
      obtain ⟨j, hj⟩ := hq
      refine ⟨i + j, ?_⟩
      rw [pow_add]
      convert T.add_mem (T.mul_mem (T.pow_mem (hC k) j) hi)
        (T.mul_mem (T.pow_mem (hC k) i) hj) using 1 <;> ring
    | monomial n a =>
      refine ⟨n, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have H := T.mul_mem (hC a) (T.pow_mem hZ n)
      rw [mul_pow] at H
      convert H using 1 <;> ring
  have hn (a : ℂ) : w - algebraMap ℂ R a ≠ 0 := by
    intro hz
    have he := congrArg ι (sub_eq_zero.mp hz)
    have hc : ι (algebraMap ℂ R a) = Polynomial.C (Polynomial.C a) := ι.commutes a
    rw [hw, hc] at he
    exact Polynomial.X_sub_C_ne_zero a (sub_eq_zero.mpr (Polynomial.C_injective he))
  apply top_unique
  intro r _
  obtain ⟨j, hj⟩ := clear (ι r)
  obtain ⟨s, hs, he⟩ := hj
  apply pair_chart_cancel_denominator w v hn hind (k^j) (pow_ne_zero _ hk) r
  have h : s = Polynomial.aeval w (k^j) * r := by
    apply hinj
    rw [map_mul, hiW, map_pow]
    exact he
  exact h ▸ hs
```
