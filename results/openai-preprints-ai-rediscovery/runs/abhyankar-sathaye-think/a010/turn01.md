```lean
open scoped Polynomial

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
    have hd := quotientPolynomial_totalDegree_pos (n := m + 1) (by omega) (F := F) ⟨e⟩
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

  -- Modulo F each module generator is already in the chart.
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
  let M : Matrix (Fin k) (Fin k) A :=
    1 - (Polynomial.X : A) • (c : Matrix (Fin k) (Fin k) A)
  let π := Polynomial.evalRingHom (0 : B)
  have hπ : π (Polynomial.X : A) = 0 := by simp [π]
  have hM0 : π.mapMatrix M = 1 := by
    funext i j
    change π ((1 : Matrix (Fin k) (Fin k) A) i j - Polynomial.X * c i j) =
      (1 : Matrix (Fin k) (Fin k) B) i j
    rw [map_sub, map_mul, hπ, zero_mul, sub_zero]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hdet : M.det ≠ 0 := by
    intro hz
    have h := π.map_det M
    rw [hz, map_zero, hM0, Matrix.det_one] at h
    exact zero_ne_one h
  have hrow (i : Fin k) : ∑ j, E (M i j) * v j = E (a i) := by
    have hone : (∑ j, E ((1 : Matrix (Fin k) (Fin k) A) i j) * v j) = v i := by
      rw [Finset.sum_eq_single i]
      · simp [Matrix.one_apply]
      · intro j _ hj
        simp [Matrix.one_apply, hj, Ne.symm hj]
      · simp
    change (∑ j, E ((1 : Matrix (Fin k) (Fin k) A) i j - Polynomial.X * c i j) * v j) = _
    simp only [map_sub, map_mul, hX, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hone]
    linear_combination hexp i
  have hcol (i : Fin k) : ∃ s : A, E s = E M.det * v i := by
    refine ⟨∑ j, M.adjugate i j * a j, ?_⟩
    calc
      E (∑ j, M.adjugate i j * a j) =
          ∑ j, E (M.adjugate i j) * (∑ l, E (M j l) * v l) := by
            simp only [map_sum, map_mul, hrow]
      _ = ∑ l, E ((M.adjugate * M) i l) * v l := by
            simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
            rw [Finset.sum_comm]
            simp only [Matrix.mul_apply, map_sum, Finset.sum_mul]
      _ = E M.det * v i := by
            rw [Matrix.adjugate_mul]
            change (∑ j, E (M.det * (1 : Matrix (Fin k) (Fin k) A) i j) * v j) = _
            rw [Finset.sum_eq_single i]
            · simp [Matrix.one_apply]
            · intro j _ hj
              simp [Matrix.one_apply, hj, Ne.symm hj]
            · simp

  -- A single nonzero denominator now clears every element, including every square.
  let clears (d : A) : Prop := ∀ r : R, ∃ s : A, E s = E d * r
  have hclear : clears M.det := by
    choose s hs using hcol
    intro r
    obtain ⟨u, hu⟩ := hfin r
    refine ⟨∑ i, u i * s i, ?_⟩
    rw [hu, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, hs]
    ring
  have finish (d : A) : d ≠ 0 → clears d → Function.Surjective E := by
    induction d using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun hn => (hn rfl).elim
    | unit d hd =>
      intro _ hc r
      obtain ⟨u, rfl⟩ := hd
      obtain ⟨s, hs⟩ := hc r
      refine ⟨(↑(u⁻¹) : A) * s, ?_⟩
      rw [map_mul, hs, ← mul_assoc, ← map_mul]
      simp
    | mul d p _ hp ih =>
      intro hn hc
      apply ih (fun hz => hn (by rw [hz, mul_zero]))
      intro r
      obtain ⟨s, hs⟩ := hc r
      obtain ⟨w, hw⟩ := hc (r * r)
      have hsq : s * s = (p * d) * w := by
        apply hinj
        rw [map_mul E s s, map_mul E (p * d) w, hs, hw]
        ring
      have hdiv : p ∣ s * s := ⟨d * w, hsq.trans (mul_assoc p d w)⟩
      obtain ⟨z, hz⟩ := (hp.prime.dvd_or_dvd hdiv).elim id id
      have hnp : E p ≠ 0 := fun h => hp.ne_zero (hinj (h.trans (map_zero E).symm))
      refine ⟨z, mul_left_cancel₀ hnp ?_⟩
      calc
        E p * E z = E s := by rw [hz, map_mul]
        _ = E p * (E d * r) := by rw [hs, map_mul, mul_assoc]
  refine ⟨(MvPolynomial.finSuccEquiv ℂ m).trans
    (AlgEquiv.ofBijective E ⟨hinj, finish M.det hdet hclear⟩), 0, ?_⟩
  rw [AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
  exact hX
```
