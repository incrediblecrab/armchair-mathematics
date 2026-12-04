```lean
open scoped Polynomial

private theorem descent_minimal_slope
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (ι : R →ₐ[ℂ] (ℂ[X])[X]) (w : R)
    (hw : ι w = Polynomial.C (Polynomial.X : ℂ[X]))
    (hprime : ∀ a : ℂ, (Ideal.span {w - algebraMap ℂ R a}).IsPrime)
    (hlift : ∃ v : R, (ι v).natDegree = 1) :
    ∃ v : R, (ι v).natDegree = 1 ∧ ∀ a : ℂ,
      Function.Injective
        (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {w - algebraMap ℂ R a}) v) :
          ℂ[X] →ₐ[ℂ] (R ⧸ Ideal.span {w - algebraMap ℂ R a})) := by
  classical
  let L (j : ℕ) : Prop :=
    ∃ v : R, (ι v).natDegree = 1 ∧ ((ι v).coeff 1).natDegree = j
  have hex : ∃ j, L j := by
    obtain ⟨v, hv⟩ := hlift
    exact ⟨_, v, hv, rfl⟩
  obtain ⟨v, hv, hminv⟩ := Nat.find_spec hex
  refine ⟨v, hv, ?_⟩
  intro a
  let I : Ideal R := Ideal.span {w - algebraMap ℂ R a}
  let q := Ideal.Quotient.mkₐ ℂ I
  letI : IsDomain (R ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr (hprime a)
  have hC (d : ℂ) : ι (algebraMap ℂ R d) = Polynomial.C (Polynomial.C d) :=
    ι.commutes d
  have hsep (d : ℂ) : q v ≠ algebraMap ℂ (R ⧸ I) d := by
    intro he
    have heq : Ideal.Quotient.mk I v = Ideal.Quotient.mk I (algebraMap ℂ R d) :=
      he.trans (q.commutes d).symm
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq)
    have hpol : ι v - Polynomial.C (Polynomial.C d) =
        Polynomial.C (Polynomial.X - Polynomial.C a) * ι t := by
      simpa only [map_sub, map_mul, hw, hC] using congrArg ι ht
    have hcoeff : (ι v).coeff 1 = (Polynomial.X - Polynomial.C a) * (ι t).coeff 1 := by
      have h := congrArg (fun p : (ℂ[X])[X] => p.coeff 1) hpol
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul] at h
      simpa using h
    have hv0 : ι v ≠ 0 := by
      intro hz
      simp [hz] at hv
    have hv1 : (ι v).coeff 1 ≠ 0 := by
      rw [← hv]
      exact Polynomial.leadingCoeff_ne_zero.mpr hv0
    have ht1 : (ι t).coeff 1 ≠ 0 := fun hz => hv1 (by rw [hcoeff, hz, mul_zero])
    have ht0 : ι t ≠ 0 := fun hz => ht1 (by simp [hz])
    have hca : (Polynomial.C (Polynomial.X - Polynomial.C a) : (ℂ[X])[X]) ≠ 0 :=
      fun hz => Polynomial.X_sub_C_ne_zero a
        (Polynomial.C_injective (hz.trans (map_zero Polynomial.C).symm))
    have hle := Polynomial.natDegree_sub_le (ι v) (Polynomial.C (Polynomial.C d))
    rw [hpol, Polynomial.natDegree_mul hca ht0] at hle
    simp only [Polynomial.natDegree_C, zero_add, hv, Nat.max_zero] at hle
    have htdeg : (ι t).natDegree = 1 :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero ht1)
    have hmin := Nat.find_min' hex
      (show L ((ι t).coeff 1).natDegree from ⟨t, htdeg, rfl⟩)
    have hs := congrArg Polynomial.natDegree hcoeff
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) ht1,
      Polynomial.natDegree_X_sub_C] at hs
    omega
  change Function.Injective (Polynomial.aeval (q v) : ℂ[X] →ₐ[ℂ] (R ⧸ I))
  apply (injective_iff_map_eq_zero _).2
  intro p hp
  by_contra hp0
  have hlc : algebraMap ℂ (R ⧸ I) p.leadingCoeff ≠ 0 :=
    ((isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)).map
      (algebraMap ℂ (R ⧸ I))).ne_zero
  have hprod (s : Multiset ℂ) :
      Polynomial.aeval (q v) ((s.map (fun d => Polynomial.X - Polynomial.C d)).prod) ≠ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons d s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C]
      exact mul_ne_zero (sub_ne_zero.mpr (hsep d)) ih
  rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, Polynomial.aeval_C] at hp
  exact (mul_ne_zero hlc (hprod p.roots)) hp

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
  let b : ℂ[X] →ₐ[ℂ] R := Polynomial.aeval v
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
    · exact ⟨_, hEX.trans h.symm⟩
    · have he : x = v := Set.mem_singleton_iff.mp h
      exact ⟨Polynomial.C Polynomial.X,
        ((hEC Polynomial.X).trans (Polynomial.aeval_X v)).trans he.symm⟩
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
      change q (b Polynomial.X) = Polynomial.aeval (q v) Polynomial.X
      simp [b]
    have hi : Function.Injective
        ((Ideal.Quotient.mkₐ ℂ (Ideal.span {w - b (Polynomial.C a)})).comp b) := by
      rw [hbC]
      change Function.Injective (q.comp b)
      rw [he]
      exact hind a
    obtain ⟨p, hp⟩ := hSE ht
    change E p = (w - algebraMap ℂ R a) * t at hp
    have hp' : (w - b (Polynomial.C a)) ^ 1 * t = E p := by
      rw [pow_one, hbC]
      exact hp.symm
    obtain ⟨u, _, hu⟩ := Problem.chart_cancel_linear_power b w (Polynomial.C a)
      (by simpa only [hbC] using hn a) hi 1 t p hp'
    change t = E u at hu
    exact hu.symm ▸ hES u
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
    rw [show Polynomial.aeval w roots * (algebraMap ℂ R k.leadingCoeff * r) =
      (algebraMap ℂ R k.leadingCoeff * Polynomial.aeval w roots) * r by ring]
    exact hr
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
  have hC (p : ℂ[X]) : Polynomial.C p ∈ T := ⟨_, chart_aeval_mem S hwS p, hiW p⟩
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
    | zero => simp [d]
    | succ n =>
      cases n with
      | zero => simp [k]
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

private abbrev DescentPlane := MvPolynomial (Fin 2) ℂ

private theorem plane_coordinate_of_affine_lift
    (ι : DescentPlane →ₐ[ℂ] (ℂ[X])[X]) (hinj : Function.Injective ι)
    (w : DescentPlane) (hw : ι w = Polynomial.C (Polynomial.X : ℂ[X]))
    (hlift : ∃ v : DescentPlane, (ι v).natDegree = 1) : IsCoordinate 2 w := by
  have hc (a : ℂ) : ι (algebraMap ℂ DescentPlane a) = Polynomial.C (Polynomial.C a) :=
    ι.commutes a
  have reflectUnit (r : DescentPlane) (hr : IsUnit (ι r)) : IsUnit r := by
    obtain ⟨b, hb, he⟩ := Polynomial.isUnit_iff.mp hr
    obtain ⟨a, ha, he'⟩ := Polynomial.isUnit_iff.mp hb
    have hh : algebraMap ℂ DescentPlane a = r :=
      hinj ((hc a).trans ((congrArg (fun p : ℂ[X] => (Polynomial.C p : (ℂ[X])[X])) he').trans he))
    exact hh ▸ ha.map (algebraMap ℂ DescentPlane)
  have hprime (a : ℂ) : (Ideal.span {w - algebraMap ℂ DescentPlane a}).IsPrime := by
    have he : ι (w - algebraMap ℂ DescentPlane a) = Polynomial.C (Polynomial.X - Polynomial.C a) := by
      rw [map_sub, hw, hc, map_sub]
    have hi : Irreducible (ι (w - algebraMap ℂ DescentPlane a)) := by
      rw [he]
      exact Problem.pencil_irred_const (Polynomial.irreducible_X_sub_C a)
    have hir : Irreducible (w - algebraMap ℂ DescentPlane a) := by
      refine irreducible_iff.mpr ⟨fun hu => hi.not_isUnit (hu.map ι), ?_⟩
      intro p q hpq
      exact (hi.isUnit_or_isUnit ((congrArg ι hpq).trans (map_mul ι p q))).imp
        (reflectUnit p) (reflectUnit q)
    exact (Ideal.span_singleton_prime hir.ne_zero).mpr hir.prime
  obtain ⟨v, hv, hres⟩ := descent_minimal_slope ι w hw hprime hlift
  have hgen := affine_lift_generates_of_fiberwise_independent ι hinj w v hw hv hres
  let f : DescentPlane →ₐ[ℂ] DescentPlane := MvPolynomial.aeval ![w, v]
  have fw : f (MvPolynomial.X 0) = w := MvPolynomial.aeval_X _ _
  have fv : f (MvPolynomial.X 1) = v := MvPolynomial.aeval_X _ _
  have hsur : Function.Surjective f := by
    apply (AlgHom.range_eq_top f).mp
    apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_le
    intro x hx
    rcases Set.mem_insert_iff.mp hx with he | he
    · exact ⟨_, fw.trans he.symm⟩
    · exact ⟨_, fv.trans (Set.mem_singleton_iff.mp he).symm⟩
  exact ⟨AlgEquiv.ofBijective f ⟨Problem.pencil_hopfian f.toRingHom hsur, hsur⟩, 0, fw⟩

private theorem descent_lift_parameter
    (ι : DescentPlane →ₐ[ℂ] (ℂ[X])[X]) (hinj : Function.Injective ι)
    (A : DescentPlane) (k : ℂ[X]) (hk : 0 < k.natDegree) (hA : ι A = Polynomial.C k)
    (d u : DescentPlane) (hd : d ≠ 0)
    (hu : ι u = ι d * Polynomial.C (Polynomial.X : ℂ[X])) :
    ∃ w, ι w = Polynomial.C (Polynomial.X : ℂ[X]) := by
  classical
  let t : (ℂ[X])[X] := Polynomial.C Polynomial.X
  let c := algebraMap ℂ DescentPlane
  have hc (a : ℂ) : ι (c a) = Polynomial.C (Polynomial.C a) := ι.commutes a
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk
  have hcard : k.roots.card ≠ 0 := by
    intro hz
    have hs : k.roots = 0 := Multiset.card_eq_zero.mp hz
    have hh : k = Polynomial.C k.leadingCoeff := by
      simpa [hs] using (IsAlgClosed.splits k).eq_prod_roots
    have h := congrArg Polynomial.natDegree hh
    rw [Polynomial.natDegree_C] at h
    omega
  have liftprod (l : Multiset ℂ) :
      (Polynomial.C (l.map (fun a => Polynomial.X - Polynomial.C a)).prod : (ℂ[X])[X]) =
        (l.map (fun a => t - ι (c a))).prod := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a l ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, ih, hc, t]
  have hA' : ι A = ι (c k.leadingCoeff) * (k.roots.map (fun a => t - ι (c a))).prod := by
    calc
      _ = Polynomial.C k := hA
      _ = Polynomial.C (Polynomial.C k.leadingCoeff *
          (k.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod) :=
        congrArg (fun p : ℂ[X] => (Polynomial.C p : (ℂ[X])[X])) (IsAlgClosed.splits k).eq_prod_roots
      _ = _ := by rw [map_mul, liftprod, hc]
  suffices H : ∀ e : DescentPlane, e ≠ 0 → ∀ b : DescentPlane,
      ι b = ι e * t → ∃ w, ι w = t from H d hd u hu
  intro e
  induction e using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit e he =>
    intro _ b hb
    obtain ⟨g, rfl⟩ := he
    refine ⟨(↑g⁻¹ : DescentPlane) * b, ?_⟩
    rw [map_mul, hb, ← mul_assoc, ← map_mul]
    simp
  | mul s i hs hi ih =>
    intro hne b hb
    have prodEq (l : Multiset ℂ) :
        ι (l.map (fun a => b - (i*s) * c a)).prod =
          ι (i*s)^l.card * (l.map (fun a => t - ι (c a))).prod := by
      induction l using Multiset.induction_on with
      | empty => simp
      | cons a l il =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, map_mul,
          map_sub, hb, il, pow_succ]
        ring
    have hEq : (i*s)^k.roots.card * A =
        c k.leadingCoeff * (k.roots.map (fun a => b - (i*s) * c a)).prod := by
      apply hinj
      simp only [map_mul, map_pow, hA', prodEq]
      ring
    have hfac : i ∣ (i*s)^k.roots.card * A := by
      cases he : k.roots.card with
      | zero => exact (hcard he).elim
      | succ j =>
        exact ⟨(i*s)^j * s * A, by rw [pow_succ]; ring⟩
    rw [hEq] at hfac
    have hnot : ¬ i ∣ c k.leadingCoeff := fun h => hi.not_isUnit
      (isUnit_of_dvd_unit h ((isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hk0)).map c))
    have hstrip (l : Multiset ℂ) : i ∣ (l.map (fun a => b - (i*s) * c a)).prod → i ∣ b := by
      induction l using Multiset.induction_on with
      | empty =>
        intro h
        exact (hi.not_isUnit (isUnit_of_dvd_unit (show i ∣ 1 by simpa using h) isUnit_one)).elim
      | cons a l il =>
        intro h
        rw [Multiset.map_cons, Multiset.prod_cons] at h
        rcases hi.prime.dvd_or_dvd h with H | H
        · have hh : i ∣ (i*s) * c a := ⟨s * c a, mul_assoc _ _ _⟩
          simpa only [sub_add_cancel] using dvd_add H hh
        · exact il H
    obtain ⟨b', hb'⟩ := hstrip k.roots ((hi.prime.dvd_or_dvd hfac).resolve_left hnot)
    have hi0 : ι i ≠ 0 := fun h => hi.ne_zero (hinj (h.trans (map_zero ι).symm))
    simp only [hb', map_mul, mul_assoc] at hb
    exact ih (fun hz => hne (by rw [hz, mul_zero])) b' (mul_left_cancel₀ hi0 hb)

theorem descend_vertical_plane_chart
    (ι : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] (ℂ[X])[X]) (hinj : Function.Injective ι)
    (A : MvPolynomial (Fin 2) ℂ) (k : ℂ[X]) (hk : 0 < k.natDegree)
    (hA : ι A = Polynomial.C k)
    (hopen : ∀ p : (ℂ[X])[X], ∃ j : ℕ, Polynomial.C (k^j) * p ∈ ι.range) :
    ∃ w : MvPolynomial (Fin 2) ℂ, IsCoordinate 2 w ∧
      ι w = Polynomial.C (Polynomial.X : ℂ[X]) ∧ A = Polynomial.aeval w k := by
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, map_zero] at hA
    exact hk0 (Polynomial.C_injective (hA.symm.trans (map_zero Polynomial.C).symm))
  have hpow (j : ℕ) : ι (A^j) = Polynomial.C (k^j) := by rw [map_pow, hA, map_pow]
  obtain ⟨j, u, hu⟩ := hopen (Polynomial.C (Polynomial.X : ℂ[X]))
  change ι u = Polynomial.C (k^j) * Polynomial.C (Polynomial.X : ℂ[X]) at hu
  obtain ⟨w, hw⟩ := descent_lift_parameter ι hinj A k hk hA (A^j) u
    (pow_ne_zero _ hA0) (by rwa [hpow])
  obtain ⟨m, v, hv⟩ := hopen Polynomial.X
  change ι v = Polynomial.C (k^m) * Polynomial.X at hv
  have hcm : (Polynomial.C (k^m) : (ℂ[X])[X]) ≠ 0 := by simpa using pow_ne_zero m hk0
  have hv' : (ι v).natDegree = 1 := by
    rw [hv, Polynomial.natDegree_mul hcm Polynomial.X_ne_zero,
      Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add]
  refine ⟨w, plane_coordinate_of_affine_lift ι hinj w hw ⟨v, hv'⟩, hw, hinj ?_⟩
  have he : ι.comp (Polynomial.aeval w) = (Polynomial.CAlgHom : ℂ[X] →ₐ[ℂ] (ℂ[X])[X]) := by
    apply Polynomial.algHom_ext
    change ι (Polynomial.aeval w Polynomial.X) = Polynomial.C Polynomial.X
    rw [Polynomial.aeval_X, hw]
  exact hA.trans (DFunLike.congr_fun he k).symm

/-- For a hypersurface `A*z+B=0`, a quotient-plane chart making `A` univariate
descends to a base-plane chart with exactly the same parameter and polynomial. -/
theorem descend_linear_modification_coefficient
    (A B : MvPolynomial (Fin 2) ℂ)
    (e : (Polynomial (MvPolynomial (Fin 2) ℂ) ⧸
      Ideal.span {Polynomial.C A * Polynomial.X + Polynomial.C B}) ≃ₐ[ℂ] (ℂ[X])[X])
    (k : ℂ[X]) (hk : 0 < k.natDegree)
    (hA : e (Ideal.Quotient.mk _ (Polynomial.C A)) = Polynomial.C k) :
    ∃ w : MvPolynomial (Fin 2) ℂ, IsCoordinate 2 w ∧
      e (Ideal.Quotient.mk _ (Polynomial.C w)) = Polynomial.C (Polynomial.X : ℂ[X]) ∧
      A = Polynomial.aeval w k := by
  classical
  let F : DescentPlane[X] := Polynomial.C A * Polynomial.X + Polynomial.C B
  let I : Ideal DescentPlane[X] := Ideal.span {F}
  let q := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I)
  let ι : DescentPlane →ₐ[ℂ] (ℂ[X])[X] := q.comp Polynomial.CAlgHom
  have hiC (a : DescentPlane) : ι a = q (Polynomial.C a) := rfl
  change ι A = Polynomial.C k at hA
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, map_zero] at hA
    exact hk0 (Polynomial.C_injective (hA.symm.trans (map_zero Polynomial.C).symm))
  have ker (p : DescentPlane[X]) : q p = 0 ↔ p ∈ I := by
    change e (Ideal.Quotient.mk I p) = 0 ↔ _
    constructor
    · intro h
      exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h.trans (map_zero e).symm))
    · intro h
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]
  have hinj : Function.Injective ι := by
    have hc : F.coeff 1 = A := by simp [F, Polynomial.coeff_C_mul]
    have hd : 1 ≤ F.natDegree := Polynomial.le_natDegree_of_ne_zero (hc ▸ hA0 : F.coeff 1 ≠ 0)
    apply (injective_iff_map_eq_zero _).2
    intro r hr
    by_contra hr0
    have hm : Polynomial.C r ∈ I := (ker _).mp hr
    have hdvd : F ∣ Polynomial.C r := Ideal.mem_span_singleton.mp hm
    have hle := Polynomial.natDegree_le_of_dvd hdvd
      (show (Polynomial.C r : DescentPlane[X]) ≠ 0 by simpa using hr0)
    rw [Polynomial.natDegree_C] at hle
    omega
  have hqF : q F = 0 := (ker F).mpr (Ideal.subset_span (Set.mem_singleton F))
  have hX : ι (-B) = Polynomial.C k * q Polynomial.X := by
    change q (Polynomial.C A * Polynomial.X + Polynomial.C B) = 0 at hqF
    rw [map_add, map_mul] at hqF
    change ι A * q Polynomial.X + ι B = 0 at hqF
    rw [map_neg, ← hA]
    linear_combination -hqF
  have hpow (i : ℕ) : ι (A^i) = Polynomial.C (k^i) := by rw [map_pow, hA, map_pow]
  have clear (p : DescentPlane[X]) :
      ∃ (j : ℕ) (u : DescentPlane), ι u = Polynomial.C (k^j) * q p := by
    induction p using Polynomial.induction_on' with
    | add p s ip is' =>
      obtain ⟨i, u, hu⟩ := ip
      obtain ⟨j, v, hv⟩ := is'
      refine ⟨i+j, A^j*u + A^i*v, ?_⟩
      simp only [map_add, map_mul, hpow, hu, hv, pow_add] <;> ring
    | monomial n a =>
      refine ⟨n, a * (-B)^n, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul ι, map_pow ι, hX,
        map_mul q, map_pow q, ← hiC, map_pow Polynomial.C, mul_pow]
      ring
  apply descend_vertical_plane_chart ι hinj A k hk hA
  intro p
  have hq : Function.Surjective q := e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  obtain ⟨f, rfl⟩ := hq p
  obtain ⟨j, u, hu⟩ := clear f
  exact ⟨j, u, hu⟩
```
