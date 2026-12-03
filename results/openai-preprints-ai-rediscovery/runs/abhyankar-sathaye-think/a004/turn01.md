```lean
/-- Fix lifts of the quotient coordinates. Either `x` has an expansion of degree
at most `d` in `F` over those lifts, or one nonzero polynomial on the base
vanishes at every point admitting a transverse polynomial curve with
`deg (c x) < (d + 1) * deg (c F)`. The obstruction is independent of the curve. -/
theorem quotientChart_bounded_curve_locus {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) ℂ}
    (e : (MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ]
      MvPolynomial (Fin (n - 1)) ℂ)
    (s : MvPolynomial (Fin (n - 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (hs : ∀ b, e (Ideal.Quotient.mk (Ideal.span {F}) (s b)) = b)
    (x : MvPolynomial (Fin n) ℂ) (d : ℕ) :
    (∃ a : ℕ → MvPolynomial (Fin (n - 1)) ℂ,
      x = (Finset.range (d + 1)).sum (fun i => s (a i) * F ^ i)) ∨
    ∃ b : MvPolynomial (Fin (n - 1)) ℂ, b ≠ 0 ∧
      ∀ (v : MvPolynomial (Fin (n - 1)) ℂ →ₐ[ℂ] ℂ)
        (c : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ),
        (∀ a, c (s a) = Polynomial.C (v a)) →
        0 < (c F).natDegree →
        (c x).natDegree < (d + 1) * (c F).natDegree →
        v b = 0 := by
  classical
  let q := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have rem_exists (a : MvPolynomial (Fin n) ℂ) :
      ∃ r, a = s (q a) + F * r := by
    have he : Ideal.Quotient.mk (Ideal.span {F}) a =
        Ideal.Quotient.mk (Ideal.span {F}) (s (q a)) :=
      e.injective (hs (q a)).symm
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
    exact ⟨r, by linear_combination hr⟩
  choose r hr using rem_exists
  let u : ℕ → MvPolynomial (Fin n) ℂ := Nat.rec x (fun _ z => r z)
  have u0 : u 0 = x := rfl
  have hu (k : ℕ) : u k = s (q (u k)) + F * u (k + 1) := hr (u k)
  by_cases hlast : u (d + 1) = 0
  · left
    refine ⟨fun i => q (u i), ?_⟩
    have expansion (k : ℕ) : x =
        (Finset.range k).sum (fun i => s (q (u i)) * F ^ i) + u k * F ^ k := by
      induction k with
      | zero => simp [u0]
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ]
        linear_combination ih + F ^ k * (hu k)
    simpa only [hlast, zero_mul, add_zero] using expansion (d + 1)
  · right
    have hpos := quotientPolynomial_totalDegree_pos hn (F := F) ⟨e⟩
    have hF : F ≠ 0 := by
      intro h
      simp [h] at hpos
    have later : ∀ t k : ℕ, (u k).totalDegree = t → u k ≠ 0 →
        ∃ j : ℕ, k ≤ j ∧ q (u j) ≠ 0 := by
      intro t
      induction t using Nat.strong_induction_on
      rename_i t ih
      intro k ht hk
      by_cases h : q (u k) = 0
      · have hfac : u k = F * u (k + 1) := by
          simpa only [h, map_zero, zero_add] using hu k
        have hk' : u (k + 1) ≠ 0 := by
          intro hz
          exact hk (by rw [hfac, hz, mul_zero])
        have hd := congrArg MvPolynomial.totalDegree hfac
        rw [MvPolynomial.totalDegree_mul_of_isDomain hF hk'] at hd
        have hlt : (u (k + 1)).totalDegree < t := by omega
        obtain ⟨j, hj, hb⟩ := ih _ hlt (k + 1) rfl hk'
        exact ⟨j, by omega, hb⟩
      · exact ⟨k, le_rfl, h⟩
    obtain ⟨j, hj, hb⟩ := later _ (d + 1) rfl hlast
    refine ⟨q (u j), hb, ?_⟩
    intro v c hc hdeg hbound
    have hcf : c F ≠ 0 := by
      intro h
      simp [h] at hdeg
    have curve_rec (k : ℕ) : c (u k) =
        Polynomial.C (v (q (u k))) + c F * c (u (k + 1)) := by
      simpa only [map_add, map_mul, hc] using congrArg c (hu k)
    have step (k : ℕ) (hz : c (u (k + 1)) ≠ 0) :
        (c F).natDegree + (c (u (k + 1))).natDegree ≤ (c (u k)).natDegree := by
      have he : c (u k) - Polynomial.C (v (q (u k))) =
          c F * c (u (k + 1)) := by linear_combination (curve_rec k)
      have hle := Polynomial.natDegree_sub_le (c (u k)) (Polynomial.C (v (q (u k))))
      rw [he, Polynomial.natDegree_mul hcf hz, Polynomial.natDegree_C, Nat.max_zero] at hle
      exact hle
    have length_bound : ∀ k : ℕ, c (u k) ≠ 0 →
        k * (c F).natDegree + (c (u k)).natDegree ≤ (c x).natDegree := by
      intro k
      induction k with
      | zero => simp [u0]
      | succ k ih =>
        intro hz
        have hle := step k hz
        have hp : c (u k) ≠ 0 := by
          intro h
          rw [h, Polynomial.natDegree_zero] at hle
          omega
        have hi := ih hp
        rw [Nat.succ_mul]
        omega
    have vanishes (k : ℕ) (hk : d + 1 ≤ k) : c (u k) = 0 := by
      by_contra h
      have h₁ := length_bound k h
      have h₂ := Nat.mul_le_mul_right (c F).natDegree hk
      omega
    have he := curve_rec j
    rw [vanishes j hj, vanishes (j + 1) (by omega), mul_zero, add_zero] at he
    simpa using he.symm
```
