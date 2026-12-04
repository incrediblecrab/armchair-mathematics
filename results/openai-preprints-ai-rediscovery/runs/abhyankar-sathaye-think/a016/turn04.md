```lean
open MvPolynomial

private theorem curve_avoid_countably_many (m : ℕ)
    (f : ℕ → MvPolynomial (Fin m) ℂ) :
    ∃ u : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ℂ, ∀ i, f i ≠ 0 → u (f i) ≠ 0 := by
  classical
  induction m with
  | zero =>
    let u : MvPolynomial (Fin 0) ℂ →ₐ[ℂ] ℂ := aeval (fun _ => 0)
    let t : ℂ →ₐ[ℂ] MvPolynomial (Fin 0) ℂ := Algebra.ofId _ _
    have h : t.comp u = AlgHom.id ℂ _ := by
      apply MvPolynomial.algHom_ext
      intro i
      exact Fin.elim0 i
    refine ⟨u, fun i hi hz => hi ?_⟩
    have he : t (u (f i)) = f i := DFunLike.congr_fun h (f i)
    rwa [hz, map_zero, eq_comm] at he
  | succ m ih =>
    let E := MvPolynomial.finSuccEquiv ℂ m
    let p (i : ℕ) := E (f i)
    obtain ⟨u, hu⟩ := ih (fun i => (p i).leadingCoeff)
    let v (i : ℕ) := (p i).map u.toRingHom
    have hv (i : ℕ) (hi : f i ≠ 0) : v i ≠ 0 := by
      have hp : p i ≠ 0 := fun h => hi (E.injective (h.trans (map_zero E).symm))
      have hc := hu i (Polynomial.leadingCoeff_ne_zero.mpr hp)
      intro h
      have hz := congrArg (fun q : Polynomial ℂ => q.coeff (p i).natDegree) h
      change ((p i).map u.toRingHom).coeff (p i).natDegree =
        (0 : Polynomial ℂ).coeff (p i).natDegree at hz
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hz
      exact hc hz
    let s (i : ℕ) : Set ℂ := ↑(v i).roots.toFinset
    have hs (i : ℕ) : (s i).Countable := (v i).roots.toFinset.finite_toSet.countable
    have hc : (⋃ i, s i).Countable := Set.countable_iUnion hs
    obtain ⟨x, hx⟩ : ∃ x : ℂ, x ∉ ⋃ i, s i := by
      apply Classical.byContradiction
      intro h
      have hall : (⋃ i, s i) = Set.univ :=
        Set.eq_univ_of_forall fun z => Classical.byContradiction fun hz => h ⟨z, hz⟩
      rw [hall] at hc
      haveI : Countable ℂ := by
        first
        | exact Set.countable_univ_iff.mp hc
        | letI : Countable (Set.univ : Set ℂ) := hc.to_subtype
          exact Countable.of_injective (fun z : ℂ => (⟨z, trivial⟩ : (Set.univ : Set ℂ)))
            (fun _ _ he => congrArg Subtype.val he)
      haveI hR : Countable ℝ := Countable.of_injective _ Complex.ofReal_injective
      first
      | exact (not_countable ℝ) hR
      | exact (Uncountable.not_countable (α := ℝ)) hR
      | have hcard : Cardinal.mk ℝ ≤ Cardinal.aleph0 := by
          first
          | exact Cardinal.mk_le_aleph0_iff.mpr hR
          | exact Cardinal.mk_le_aleph0 ℝ
          | exact Cardinal.mk_le_aleph0
          | exact?
        rw [Cardinal.mk_real] at hcard
        exact Cardinal.aleph0_lt_continuum.not_ge hcard
    let g := Polynomial.eval₂AlgHom u x (fun _ => Commute.all _ _)
    refine ⟨g.comp E.toAlgHom, fun i hi hzero => hx (Set.mem_iUnion.mpr ⟨i, ?_⟩)⟩
    have he : (v i).eval x = 0 := by
      change (p i).eval₂ u.toRingHom x = 0 at hzero
      simpa only [v, Polynomial.eval_map] using hzero
    have hm := (Polynomial.mem_roots (hv i hi)).mpr he
    simpa [s] using hm

/-- It suffices that over every complex point of one nonempty principal open,
the fiber of the lifted parameters contains a polynomial curve on which `F`
varies. The curves need not have uniformly bounded degree. -/
theorem isCoordinate_of_curves_on_open_base {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ]
      MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s)
    (g : MvPolynomial (Fin m) ℂ) (hg : g ≠ 0)
    (harc : ∀ u : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ℂ, u g ≠ 0 →
      ∃ j : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] Polynomial ℂ,
        (∀ s, j (b s) = Polynomial.C (u s)) ∧ 0 < (j F).natDegree) :
    IsCoordinate (m + 1) F := by
  classical
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let ρ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have divide (r : R) : ∃ q : R, r - b (ρ r) = F * q := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    exact e.injective (hsec (ρ r)).symm
  choose D hD using divide
  have hpos := Problem.quotientPolynomial_totalDegree_pos
    (n := m + 1) (by omega) (F := F) ⟨e⟩
  have hF : F ≠ 0 := by
    intro hz
    simp [hz] at hpos
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have hC (s) : E (Polynomial.C s) = b s := by simp [E, Polynomial.eval₂AlgHom_apply]
  have hX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
  have represent (r : R) : r ∈ E.range := by
    let v : ℕ → R := Nat.rec r (fun _ t => D t)
    let a (i : ℕ) := ρ (v i)
    have step (i : ℕ) : v i - b (a i) = F * v (i + 1) := hD (v i)
    obtain ⟨u, hu⟩ := curve_avoid_countably_many m (fun | 0 => g | i+1 => a i)
    obtain ⟨j, hb, hdeg⟩ := harc u (hu 0 hg)
    have hjF : j F ≠ 0 := by
      intro hz
      simp [hz] at hdeg
    have image (i : ℕ) :
        j (v i) - Polynomial.C (u (a i)) = j F * j (v (i + 1)) := by
      simpa only [map_sub, hb, map_mul] using congrArg (fun t : R => j t) (step i)
    have separate : ∀ d : ℕ, ∀ i : ℕ,
        (v i).totalDegree = d → j (v i) = 0 → v i = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i hd hj
        have h := image i
        rw [hj, zero_sub] at h
        have ha : a i = 0 := by
          by_contra hn
          have hn' : u (a i) ≠ 0 := hu (i + 1) hn
          have hdvd : j F ∣ Polynomial.C (u (a i)) := by
            refine ⟨-j (v (i + 1)), ?_⟩
            rw [mul_neg, ← h, neg_neg]
          have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr hn')
          rw [Polynomial.natDegree_C] at hle
          omega
        have he := step i
        rw [ha, map_zero, sub_zero] at he
        rw [he, map_mul] at hj
        have hj' := (mul_eq_zero.mp hj).resolve_left hjF
        by_cases hz : v (i + 1) = 0
        · rw [he, hz, mul_zero]
        have hlt : (v (i + 1)).totalDegree < d := by
          rw [he, totalDegree_mul_of_isDomain hF hz] at hd
          omega
        rw [he, ih _ hlt (i + 1) rfl hj', mul_zero]
    have expand : ∀ d : ℕ, ∀ i : ℕ, (j (v i)).natDegree = d → v i ∈ E.range := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i hd
        have he : v i = b (a i) + F * v (i + 1) := by rw [← step i]; abel
        rw [he]
        apply E.range.add_mem (show b (a i) ∈ E.range from ⟨_, hC _⟩)
        apply E.range.mul_mem (show F ∈ E.range from ⟨_, hX⟩)
        by_cases hz : j (v (i + 1)) = 0
        · rw [separate _ (i + 1) rfl hz]
          exact E.range.zero_mem
        have hle := Polynomial.natDegree_sub_le (j (v i)) (Polynomial.C (u (a i)))
        rw [image i, Polynomial.natDegree_mul hjF hz, Polynomial.natDegree_C,
          Nat.max_zero, hd] at hle
        exact ih _ (by omega) (i + 1) rfl
    exact expand _ 0 rfl
  apply Problem.isCoordinate_of_single_chart F b []
  · simp
  · intro i
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact represent (X i)
```
