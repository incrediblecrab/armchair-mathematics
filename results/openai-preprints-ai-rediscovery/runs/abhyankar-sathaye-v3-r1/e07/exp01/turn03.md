```lean
open scoped Polynomial

theorem chart_linear_dvd_iff
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (F : R) (a : A)
    (hind : Function.Injective ((Ideal.Quotient.mkₐ k (Ideal.span {F - b a})).comp b))
    (p : A[X]) :
    F - b a ∣ Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) p ↔
      Polynomial.X - Polynomial.C a ∣ p := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have hC (s : A) : E (Polynomial.C s) = b s := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hL : E (Polynomial.X - Polynomial.C a) = F - b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have forward {u : A[X]} (hu : Polynomial.X - Polynomial.C a ∣ u) :
      F - b a ∣ E u := by
    obtain ⟨v, hv⟩ := hu
    exact ⟨E v, by rw [hv, map_mul, hL]⟩
  change F - b a ∣ E p ↔ _
  refine ⟨fun hp => ?_, forward⟩
  have hs : Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (p.eval a) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    change (p - Polynomial.C (p.eval a)).eval a = 0
    simp
  have hc : F - b a ∣ b (p.eval a) := by
    simpa only [map_sub, hC, sub_sub_cancel] using dvd_sub hp (forward hs)
  let q := Ideal.Quotient.mkₐ k (Ideal.span {F - b a})
  have hz : (q.comp b) (p.eval a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hc)
  apply Polynomial.dvd_iff_isRoot.mpr
  change p.eval a = 0
  apply hind
  change (q.comp b) (p.eval a) = (q.comp b) 0
  rwa [map_zero]

theorem chart_cancel_linear_power
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (F : R) (a : A) (hn : F - b a ≠ 0)
    (hind : Function.Injective ((Ideal.Quotient.mkₐ k (Ideal.span {F - b a})).comp b))
    (m : ℕ) (r : R) (p : A[X])
    (hp : (F - b a)^m * r = Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) p) :
    ∃ v : A[X], p = (Polynomial.X - Polynomial.C a)^m * v ∧
      r = Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) v := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have hL : E (Polynomial.X - Polynomial.C a) = F - b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  change (F - b a)^m * r = E p at hp
  change ∃ v : A[X], p = _ * v ∧ r = E v
  induction m generalizing p with
  | zero =>
    rw [pow_zero, one_mul] at hp
    exact ⟨p, by rw [pow_zero, one_mul], hp⟩
  | succ m ih =>
    have hm : (F - b a) * ((F - b a)^m * r) = E p := by
      rwa [← mul_assoc, ← pow_succ']
    obtain ⟨u, hu⟩ := (chart_linear_dvd_iff b F a hind p).mp ⟨_, hm.symm⟩
    rw [hu, map_mul, hL] at hm
    obtain ⟨v, hv, hr⟩ := ih u (mul_left_cancel₀ hn hm)
    exact ⟨v, by rw [hu, hv, ← mul_assoc, ← pow_succ'], hr⟩

theorem chart_cancel_roots
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (F : R) (l : List A) :
    (∀ a ∈ l, F - b a ≠ 0 ∧
      Function.Injective ((Ideal.Quotient.mkₐ k (Ideal.span {F - b a})).comp b)) →
    ∀ r : R, (l.map (fun a => F - b a)).prod * r ∈
        (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)).range →
      r ∈ (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)).range := by
  induction l with
  | nil =>
    intro _ r hr
    simpa only [List.map_nil, List.prod_nil, one_mul] using hr
  | cons a l ih =>
    intro hall r hr
    apply ih (fun d hd => hall d (List.mem_cons_of_mem _ hd)) r
    obtain ⟨hn, hind⟩ := hall a (by simp)
    obtain ⟨p, hp⟩ := hr
    let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
    change E p = ((a :: l).map (fun d => F - b d)).prod * r at hp
    rw [List.map_cons, List.prod_cons, mul_assoc] at hp
    have he : (F - b a)^1 * ((l.map (fun d => F - b d)).prod * r) = E p := by
      rw [pow_one]
      exact hp.symm
    obtain ⟨v, _, hv⟩ := chart_cancel_linear_power b F a hn hind 1 _ p he
    exact ⟨v, hv.symm⟩

open MvPolynomial

theorem isCoordinate_of_single_chart {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (l : List (MvPolynomial (Fin m) ℂ))
    (hres : ∀ a ∈ l, F - b a ≠ 0 ∧
      Function.Injective ((Ideal.Quotient.mkₐ ℂ (Ideal.span {F - b a})).comp b))
    (hinv : ∀ i : Fin (m + 1), (l.map (fun a => F - b a)).prod * X i ∈
      (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)).range) :
    IsCoordinate (m + 1) F := by
  classical
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have hX (i : Fin (m + 1)) : ∃ p, E p = X i :=
    chart_cancel_roots b F l hres (X i) (hinv i)
  choose v hv using hX
  let s : MvPolynomial (Fin (m+1)) ℂ →ₐ[ℂ] (MvPolynomial (Fin m) ℂ)[X] :=
    MvPolynomial.aeval v
  have hes : E.comp s = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change E (s (X i)) = X i
    have h : s (X i) = v i := MvPolynomial.aeval_X _ _
    exact (congrArg E h).trans (hv i)
  let e := MvPolynomial.finSuccEquiv ℂ m
  let θ := E.comp e.toAlgHom
  have hs : Function.Surjective θ := by
    intro y
    refine ⟨e.symm (s y), ?_⟩
    change E (e (e.symm (s y))) = y
    rw [AlgEquiv.apply_symm_apply]
    exact DFunLike.congr_fun hes y
  refine ⟨AlgEquiv.ofBijective θ ⟨Problem.pencil_hopfian θ.toRingHom hs, hs⟩, 0, ?_⟩
  change E ((MvPolynomial.finSuccEquiv ℂ m) (X 0)) = F
  rw [MvPolynomial.finSuccEquiv_X_zero]
  simp [E, Polynomial.eval₂AlgHom_apply]
```
