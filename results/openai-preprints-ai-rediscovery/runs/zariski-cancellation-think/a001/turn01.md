```lean
open MvPolynomial in
theorem cancellation_of_quadratic_generators_with_affine_velocities
    (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    {ι : Type} [Fintype ι] (q : ι → MvPolynomial (Fin (n + 1)) ℂ)
    (f : MvPolynomial ι ℂ) (hs : aeval q f = e Polynomial.X)
    (hq : ∀ i, (q i).totalDegree ≤ 2)
    (hv : ∀ i, (e (Polynomial.derivative (e.symm (q i)))).totalDegree ≤ 1) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  let S := MvPolynomial (Fin (n + 1)) ℂ
  let D : S → S := fun p => e (Polynomial.derivative (e.symm p))
  let F : MvPolynomial ι ℂ →ₐ[ℂ] S := aeval q
  have hF : F f = e Polynomial.X := hs
  have hFX (i : ι) : F (X i) = q i := aeval_X _ _
  have hFC (c : ℂ) : F (C c) = C c := F.commutes c
  have hC (c : ℂ) : D (C c) = 0 := by
    change e (Polynomial.derivative (e.symm (algebraMap ℂ _ c))) = 0
    rw [AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  have hAdd (p r : S) : D (p + r) = D p + D r := by simp [D]
  have hMul (p r : S) : D (p * r) = D p * r + p * D r := by
    simp [D, Polynomial.derivative_mul, mul_comm, add_comm]
  have hSlice : D (e Polynomial.X) = 1 := by simp [D]
  have hchain := qc_chain F (fun p => D (F p))
    (by intro c; rw [hFC, hC])
    (by intro p r; rw [map_add, hAdd])
    (by intro p r; rw [map_mul, hMul]) f
  have hbez : (∑ i, D (q i) * F (pderiv i f)) = 1 := by
    simpa only [hFX, hF, hSlice] using hchain.symm

  -- The affine space of simultaneous velocities misses the origin.
  choose L hL using fun i => qc_affine (D (q i)) (hv i)
  let M := LinearMap.pi L
  let b := fun i => eval 0 (D (q i))
  have heval (x : Fin (n + 1) → ℂ) :
      (fun i => eval x (D (q i))) = b + M x := by
    funext i
    exact hL i x
  have hb : b ∉ M.range := by
    rintro ⟨x, hx⟩
    have hz : (fun i => eval (-x) (D (q i))) = 0 := by
      rw [heval, map_neg, hx, add_neg_cancel]
    have hz' (i : ι) : eval (-x) (D (q i)) = 0 := congrFun hz i
    have h := congrArg (eval (-x)) hbez
    simp [map_sum, hz'] at h
  obtain ⟨u, hu, hker⟩ := Submodule.exists_le_ker_of_notMem hb
  let g := (u b)⁻¹ • u
  have hgb : g b = 1 := by simp [g, smul_eq_mul, hu]
  have hgM (x : Fin (n + 1) → ℂ) : g (M x) = 0 := by
    have h : u (M x) = 0 := hker (LinearMap.mem_range_self M x)
    simp [g, h]
  let c : ι → ℂ := fun i => g (Pi.single i 1)
  have decomp (y : ι → ℂ) : (∑ i, c i * y i) = g y := by
    calc
      _ = ∑ i, g (Pi.single i (y i)) := by
        apply Finset.sum_congr rfl
        intro i _
        have hh : (Pi.single i (y i) : ι → ℂ) = y i • Pi.single i 1 := by
          ext j
          by_cases h : j = i
          · subst j; simp
          · simp [h]
        change g (Pi.single i 1) * y i = g (Pi.single i (y i))
        rw [hh, map_smul, smul_eq_mul, mul_comm]
      _ = g y := by rw [← map_sum, Finset.univ_sum_single]

  -- The separating functional selects a quadratic slice, even if e(X)
  -- itself has arbitrarily high degree.
  let l : S := ∑ i, C (c i) * q i
  let d : S →+ S :=
    { toFun := D
      map_zero' := by simp [D]
      map_add' := hAdd }
  have hDl : D l = 1 := by
    change d (∑ i, C (c i) * q i) = 1
    rw [map_sum]
    change (∑ i, D (C (c i) * q i)) = 1
    simp only [hMul, hC, zero_mul, zero_add]
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, map_mul, eval_C, map_one]
    rw [decomp (fun i => eval x (D (q i))), heval, map_add, hgM, add_zero, hgb]
  have hdeg : l.totalDegree ≤ 2 := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro i _
    calc
      _ ≤ (C (c i) : S).totalDegree + (q i).totalDegree := totalDegree_mul _ _
      _ ≤ 2 := by simpa using hq i

  -- Pulling the new slice back gives X plus a coefficient. Check this
  -- after an injective coefficient map to avoid assuming A is a domain.
  have hder : Polynomial.derivative (e.symm l) = 1 := by
    apply e.injective
    rw [map_one]
    exact hDl
  let t := e.symm l - Polynomial.X
  have ht : Polynomial.derivative t = 0 := by
    simp [t, Polynomial.derivative_sub, hder]
  let ρ : A →+* S := e.toAlgHom.toRingHom.comp Polynomial.C
  have hρ : Function.Injective ρ := e.injective.comp Polynomial.C_injective
  have htm : Polynomial.derivative (t.map ρ) = 0 := by
    rw [Polynomial.derivative_map, ht, Polynomial.map_zero]
  let a := t.coeff 0
  have htC : t = Polynomial.C a := by
    apply Polynomial.map_injective ρ hρ
    simpa only [a, Polynomial.coeff_map, Polynomial.map_C] using
      Polynomial.eq_C_of_derivative_eq_zero htm
  have hshape : e.symm l = Polynomial.X + Polynomial.C a := by
    change e.symm l - Polynomial.X = Polynomial.C a at htC
    linear_combination htC
  let E := ((Polynomial.algEquivAevalXAddC a).restrictScalars ℂ).trans e
  have hE : E Polynomial.X = l := by
    change e (Polynomial.algEquivAevalXAddC a Polynomial.X) = l
    rw [Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_X, ← hshape,
      e.apply_symm_apply]
  exact cancellation_of_quadratic_slice n A E (hE ▸ hdeg)
```
