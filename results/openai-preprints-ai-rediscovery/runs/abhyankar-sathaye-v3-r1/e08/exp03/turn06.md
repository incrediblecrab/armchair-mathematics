```lean
open scoped Polynomial
open MvPolynomial

theorem triangular_repair_kernel {A : Type*} [CommRing A] (d f : A) :
    RingHom.ker ((Ideal.Quotient.mkₐ A (Ideal.span {Polynomial.C d})).comp
      (Polynomial.aeval (Polynomial.C f + Polynomial.C d * Polynomial.X : A[X]))) =
      Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X]) := by
  let v : A[X] := Polynomial.C f + Polynomial.C d * Polynomial.X
  let S : A[X] →ₐ[A] A[X] := Polynomial.aeval v
  let Q := Ideal.Quotient.mkₐ A (Ideal.span {Polynomial.C d})
  let I := Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X])
  have sC (a : A) : S (Polynomial.C a) = Polynomial.C a := S.commutes a
  have sX : S Polynomial.X = v := Polynomial.aeval_X _
  have diviff (p : A[X]) : p ∈ RingHom.ker (Q.comp S) ↔ Polynomial.C d ∣ S p :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hin : I ≤ RingHom.ker (Q.comp S) := by
    apply Ideal.span_le.mpr
    intro g hg
    apply (diviff g).mpr
    rcases Set.mem_insert_iff.mp hg with h | h
    · subst g
      rw [sC]
    · obtain rfl := Set.mem_singleton_iff.mp h
      rw [map_sub, sX, sC]
      exact ⟨Polynomial.X, by dsimp [v]; ring⟩
  refine le_antisymm ?_ hin
  intro p hp
  obtain ⟨q, hq⟩ : Polynomial.X - Polynomial.C f ∣ p - Polynomial.C (p.eval f) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    change (p - Polynomial.C (p.eval f)).eval f = 0
    simp
  have hL : Polynomial.X - Polynomial.C f ∈ I := Ideal.subset_span (by simp)
  have hc : Polynomial.C d ∈ I := Ideal.subset_span (by simp)
  have hrem : p - Polynomial.C (p.eval f) ∈ I := by
    rw [hq]
    exact I.mul_mem_right q hL
  have hconst : Polynomial.C (p.eval f) ∈ RingHom.ker (Q.comp S) := by
    simpa only [sub_sub_cancel] using (RingHom.ker (Q.comp S)).sub_mem hp (hin hrem)
  obtain ⟨w, hw⟩ := (diviff _).mp hconst
  rw [sC] at hw
  have hd := congrArg (Polynomial.eval (0 : A)) hw
  simp only [Polynomial.eval_C, Polynomial.eval_mul] at hd
  have hmem : Polynomial.C (p.eval f) ∈ I := by
    rw [hd, map_mul]
    exact I.mul_mem_right _ hc
  simpa only [sub_add_cancel] using I.add_mem hrem hmem

theorem repair_factor_degree {ι : Type*} (F : MvPolynomial ι ℂ)
    (hF : 0 < F.totalDegree) {s : ℂ} (hs : s ≠ 0) :
    (1 - C s * F).totalDegree = F.totalDegree := by
  have hn : F ≠ 0 := by intro h; simp [h] at hF
  have hc : (C s : MvPolynomial ι ℂ) ≠ 0 := by simpa using hs
  have hm : (C s * F).totalDegree = F.totalDegree := by
    rw [totalDegree_mul_of_isDomain hc hn, totalDegree_C, zero_add]
  have upper := totalDegree_sub (1 : MvPolynomial ι ℂ) (C s * F)
  have lower := totalDegree_sub (1 : MvPolynomial ι ℂ) (1 - C s * F)
  rw [sub_sub_cancel] at lower
  have h1 : (1 : MvPolynomial ι ℂ).totalDegree = 0 := by simp
  exact Nat.le_antisymm (by simpa only [hm, h1, Nat.zero_max] using upper)
    (by simpa only [hm, h1, Nat.zero_max] using lower)

theorem scalar_repair_degree_budget {ι : Type*} (F : MvPolynomial ι ℂ)
    (hF : 0 < F.totalDegree) (J : ℕ → MvPolynomial ι ℂ) (s : ℕ → ℂ) (N : ℕ)
    (hJ : J 0 ≠ 0)
    (step : ∀ i < N, s i ≠ 0 ∧ J i = (1 - C (s i) * F) * J (i + 1)) :
    N * F.totalDegree + (J N).totalDegree = (J 0).totalDegree := by
  have aux : ∀ i ≤ N, J i ≠ 0 ∧
      i * F.totalDegree + (J i).totalDegree = (J 0).totalDegree := by
    intro i
    induction i with
    | zero => intro _; exact ⟨hJ, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨hn, he⟩ := ih (by omega)
      obtain ⟨hs, hstep⟩ := step i (by omega)
      have hd : 1 - C (s i) * F ≠ 0 := fun h => hn (by rw [hstep, h, zero_mul])
      have hn' : J (i + 1) ≠ 0 := fun h => hn (by rw [hstep, h, mul_zero])
      have hdeg := congrArg MvPolynomial.totalDegree hstep
      rw [totalDegree_mul_of_isDomain hd hn', repair_factor_degree F hF hs] at hdeg
      refine ⟨hn', ?_⟩
      rw [Nat.succ_mul]
      omega
  exact (aux N le_rfl).2
```
