```lean
open MvPolynomial

/-- A free module over `K[T]` can certify a coordinate without an inverse chart.
The lifted quotient parameters must act as faithful scalars, but `F` may act
as any polynomial of positive degree, not necessarily `T`. -/
theorem isCoordinate_of_generic_free_curve {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ]
      MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s)
    {K S : Type*} [Field K] [CommRing S] [Nontrivial S]
    [Algebra (Polynomial K) S] [Module.Free (Polynomial K) S]
    (u : MvPolynomial (Fin m) ℂ →+* K) (hu : Function.Injective u)
    (j : MvPolynomial (Fin (m + 1)) ℂ →+* S)
    (H : Polynomial K) (hH : 0 < H.natDegree)
    (hjF : j F = algebraMap (Polynomial K) S H)
    (hjb : ∀ a, j (b a) = algebraMap (Polynomial K) S (Polynomial.C (u a))) :
    IsCoordinate (m + 1) F := by
  classical
  let B := Module.Free.chooseBasis (Polynomial K) S
  have hi : Nonempty (Module.Free.ChooseBasisIndex (Polynomial K) S) := by
    by_contra hn
    have h : B.repr (1 : S) = B.repr 0 := by
      apply Finsupp.ext
      intro k
      exact (hn ⟨k⟩).elim
    exact one_ne_zero (B.repr.injective h)
  obtain ⟨i⟩ := hi
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let L (r : R) : Polynomial K := B.repr (j r * B i) i
  have Lsub (r t : R) : L (r - t) = L r - L t := by
    simp [L, sub_mul]
  have Lbase (a) : L (b a) = Polynomial.C (u a) := by
    change B.repr (j (b a) * B i) i = _
    rw [hjb a, ← Algebra.smul_def, map_smul]
    simp [Finsupp.smul_apply]
  have Lmul (r : R) : L (F * r) = H * L r := by
    change B.repr (j (F * r) * B i) i = H * B.repr (j r * B i) i
    rw [map_mul, hjF, mul_assoc, ← Algebra.smul_def, map_smul] <;> rfl
  let ρ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have divide (r : R) :
      ∃ a : MvPolynomial (Fin m) ℂ, ∃ q : R, r - b a = F * q := by
    refine ⟨ρ r, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
    exact e.injective (hsec (ρ r)).symm
  have hpos := quotientPolynomial_totalDegree_pos (n := m + 1) (by omega) (F := F) ⟨e⟩
  have hF0 : F ≠ 0 := by
    intro hz
    simp [hz] at hpos
  have hH0 : H ≠ 0 := by
    intro hz
    simp [hz] at hH
  have separate : ∀ d : ℕ, ∀ r : R, r.totalDegree = d → L r = 0 → r = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r hd hr
      obtain ⟨a, q, he⟩ := divide r
      have h := congrArg L he
      rw [Lsub, Lbase, hr, zero_sub, Lmul] at h
      have ha : u a = 0 := by
        by_contra hn
        have hdiv : H ∣ Polynomial.C (u a) := by
          refine ⟨-L q, ?_⟩
          rw [mul_neg, ← h, neg_neg]
        have hle := Polynomial.natDegree_le_of_dvd hdiv (Polynomial.C_ne_zero.mpr hn)
        rw [Polynomial.natDegree_C] at hle
        omega
      have ha0 : a = 0 := hu (ha.trans (map_zero u).symm)
      rw [ha0, map_zero, sub_zero] at he
      rw [he, Lmul] at hr
      have hq := (mul_eq_zero.mp hr).resolve_left hH0
      by_cases hz : q = 0
      · rw [he, hz, mul_zero]
      have hlt : q.totalDegree < d := by
        rw [he, totalDegree_mul_of_isDomain hF0 hz] at hd
        omega
      rw [he, ih _ hlt q rfl hq, mul_zero]
  apply isCoordinate_of_poleDescent F e b hsec (fun r => (L r).natDegree)
  · intro r a
    rw [Lsub, Lbase]
    simpa using Polynomial.natDegree_sub_le (L r) (Polynomial.C (u a))
  · intro q hq
    have hL : L q ≠ 0 := fun hz => hq (separate _ q rfl hz)
    rw [Lmul, Polynomial.natDegree_mul hH0 hL]
    omega
```
