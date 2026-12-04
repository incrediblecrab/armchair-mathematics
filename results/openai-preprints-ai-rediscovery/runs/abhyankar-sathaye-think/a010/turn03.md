```lean
open scoped Polynomial

private theorem finite_chart_denominator
    {A B R : Type*} [CommRing A] [CommRing B] [Nontrivial B] [CommRing R]
    (f : A →+* R) (π : A →+* B) (t : A) (ht : π t = 0)
    {k : ℕ} (v : Fin k → R) (a : Fin k → A) (c : Fin k → Fin k → A)
    (h : ∀ i, v i - f (a i) = f t * ∑ j, f (c i j) * v j) :
    ∃ d : A, d ≠ 0 ∧ ∀ i, ∃ s : A, f s = f d * v i := by
  classical
  let M : Matrix (Fin k) (Fin k) A := Matrix.of fun i j =>
    (1 : Matrix (Fin k) (Fin k) A) i j - t * c i j
  have entry (i j : Fin k) : M i j =
      (1 : Matrix (Fin k) (Fin k) A) i j - t * c i j := rfl
  have hM : π.mapMatrix M = 1 := by
    apply Matrix.ext
    intro i j
    change π (M i j) = (1 : Matrix (Fin k) (Fin k) B) i j
    rw [entry, map_sub, map_mul, ht, zero_mul, sub_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hd : M.det ≠ 0 := by
    intro hz
    have e := π.map_det M
    rw [hz, map_zero, hM, Matrix.det_one] at e
    exact zero_ne_one e
  have hone (i : Fin k) :
      (∑ j, f ((1 : Matrix (Fin k) (Fin k) A) i j) * v j) = v i := by
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply]
    · intro j _ hj
      simp [Matrix.one_apply, Ne.symm hj, hj]
    · simp
  have row (i : Fin k) : ∑ j, f (M i j) * v j = f (a i) := by
    simp only [entry, map_sub, map_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hone]
    linear_combination h i
  refine ⟨M.det, hd, fun i => ⟨∑ j, M.adjugate i j * a j, ?_⟩⟩
  calc
    f (∑ j, M.adjugate i j * a j) =
        ∑ j, f (M.adjugate i j) * (∑ l, f (M j l) * v l) := by
          simp only [map_sum, map_mul, row]
    _ = ∑ l, f ((M.adjugate * M) i l) * v l := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, mul_assoc]
    _ = f M.det * v i := by
          rw [Matrix.adjugate_mul]
          change (∑ j, f (M.det * (1 : Matrix (Fin k) (Fin k) A) i j) * v j) = _
          simp only [map_mul, mul_assoc, ← Finset.mul_sum, hone]

private theorem finite_chart_cancel_denominator
    {A R : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing R] [IsDomain R] (f : A →+* R) (hf : Function.Injective f)
    (d : A) (hd : d ≠ 0) (hc : ∀ r : R, ∃ s : A, f s = f d * r) :
    Function.Surjective f := by
  induction d using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hd rfl).elim
  | unit d hu =>
    obtain ⟨u, rfl⟩ := hu
    intro r
    obtain ⟨s, hs⟩ := hc r
    refine ⟨(↑(u⁻¹) : A) * s, ?_⟩
    rw [map_mul, hs, ← mul_assoc, ← map_mul]
    simp
  | mul d p _ hp ih =>
    apply ih (fun hz => hd (by rw [hz, mul_zero]))
    intro r
    obtain ⟨s, hs⟩ := hc r
    obtain ⟨w, hw⟩ := hc (r * r)
    have hsq : s * s = (p * d) * w := by
      apply hf
      rw [map_mul f s s, map_mul f (p * d) w, hs, hw]
      ring
    have hdiv : p ∣ s * s := ⟨d * w, hsq.trans (mul_assoc p d w)⟩
    obtain ⟨z, hz⟩ := (hp.prime.dvd_or_dvd hdiv).elim id id
    have hnp : f p ≠ 0 := fun h => hp.ne_zero (hf (h.trans (map_zero f).symm))
    refine ⟨z, mul_left_cancel₀ hnp ?_⟩
    calc
      f p * f z = f s := by rw [hz, map_mul]
      _ = f p * (f d * r) := by rw [hs, map_mul, mul_assoc]

set_option maxHeartbeats 1000000 in
theorem isCoordinate_of_module_finite_chart {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ]
      MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s)
    {k : ℕ} (v : Fin k → MvPolynomial (Fin (m + 1)) ℂ)
    (hfin : ∀ r : MvPolynomial (Fin (m + 1)) ℂ,
      ∃ c : Fin k → (MvPolynomial (Fin m) ℂ)[X],
        r = ∑ i, Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) (c i) * v i) :
    IsCoordinate (m + 1) F := by
  classical
  let B := MvPolynomial (Fin m) ℂ
  let A := B[X]
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  let ρ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  change ∀ r : R, ∃ c : Fin k → A, r = ∑ i, E (c i) * v i at hfin
  have hC (s : B) : E (Polynomial.C s) = b s := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
  have hρb (s : B) : ρ (b s) = s := hsec s
  have hρF : ρ F = 0 := by
    change e (Ideal.Quotient.mk (Ideal.span {F}) F) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F)), map_zero]
  have hF : F ≠ 0 := by
    have hd := Problem.quotientPolynomial_totalDegree_pos
      (n := m + 1) (by omega) (F := F) ⟨e⟩
    intro hz
    simp [hz] at hd
  have red (p : A) : ρ (E p) = p.coeff 0 := calc
    ρ (E p) = ρ (E (Polynomial.X * p.divX + Polynomial.C (p.coeff 0))) :=
      congrArg (fun t => ρ (E t)) (Polynomial.X_mul_divX_add p).symm
    _ = _ := by simp only [map_add, map_mul, hX, hC, hρF, hρb, zero_mul, zero_add]
  have hinj : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).2
    intro p
    refine Polynomial.recOnHorner (M := fun t => E t = 0 → t = 0) p (fun _ => rfl) ?_ ?_
    · intro t a ht ha _ hz
      have h := red (t + Polynomial.C a)
      rw [hz, map_zero] at h
      exact (ha (by simpa [ht] using h.symm)).elim
    · intro t _ ih hz
      rw [map_mul, hX] at hz
      rw [ih ((mul_eq_zero.mp hz).resolve_right hF), zero_mul]
  have expand (i : Fin k) : ∃ (a : A) (c : Fin k → A),
      v i - E a = F * ∑ j, E (c j) * v j := by
    have hm : v i - b (ρ (v i)) ∈ Ideal.span {F} := by
      apply Ideal.Quotient.eq.mp
      apply e.injective
      exact (hsec _).symm
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hm
    obtain ⟨c, hc⟩ := hfin w
    exact ⟨Polynomial.C (ρ (v i)), c, by rw [hC, ← hc]; exact hw⟩
  choose a c hexp using expand
  have he (i : Fin k) : v i - E (a i) = E Polynomial.X * ∑ j, E (c i j) * v j := by
    simpa only [hX] using hexp i
  obtain ⟨d, hd, H⟩ := finite_chart_denominator E.toRingHom
    (Polynomial.evalRingHom (0 : B)) Polynomial.X (by simp) v a c he
  change ∀ i : Fin k, ∃ s : A, E s = E d * v i at H
  choose s hs using H
  have hc (r : R) : ∃ z : A, E z = E d * r := by
    obtain ⟨u, hu⟩ := hfin r
    refine ⟨∑ i, u i * s i, ?_⟩
    rw [hu, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, hs i]
    ring
  have hsurj := finite_chart_cancel_denominator E.toRingHom hinj d hd hc
  refine ⟨(MvPolynomial.finSuccEquiv ℂ m).trans
    (AlgEquiv.ofBijective E ⟨hinj, hsurj⟩), 0, ?_⟩
  rw [AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
  exact hX
```
