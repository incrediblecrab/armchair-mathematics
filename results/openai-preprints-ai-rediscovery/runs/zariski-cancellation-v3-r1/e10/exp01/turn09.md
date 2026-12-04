```lean
namespace SplitMonodromy

open MvPolynomial

-- Any two points over the nonexceptional values can be joined there.
-- On their complex affine line only finitely many parameters are forbidden.
theorem joined_over_good_values {I : Type} (f : MvPolynomial I ℂ) (S : Finset ℂ)
    (x y : I → ℂ) (hx : eval x f ∉ S) (hy : eval y f ∉ S) :
    JoinedIn {z : I → ℂ | eval z f ∉ S} x y := by
  classical
  let L : ℂ → (I → ℂ) := fun t i => x i + (y i - x i) * t
  have L0 : L 0 = x := by ext i; simp [L]
  have L1 : L 1 = y := by ext i; simp [L]
  have hL : Continuous L := by
    apply continuous_pi
    intro i
    exact continuous_const.add (continuous_const.mul continuous_id)
  let Q : MvPolynomial I ℂ →ₐ[ℂ] Polynomial ℂ :=
    aeval fun i => Polynomial.C (x i) + Polynomial.C (y i - x i) * Polynomial.X
  have hQ (t : ℂ) : (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] ℂ).comp Q =
      aeval (L t) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Q, L]
  have he (t : ℂ) : (Q f).eval t = eval (L t) f := by
    simpa using DFunLike.congr_fun (hQ t) f
  let B : Set ℂ := {t | (Q f).eval t ∈ S}
  have hn (b : ℂ) (hb : b ∈ S) : Q f - Polynomial.C b ≠ 0 := by
    intro hz
    have hc := congrArg (Polynomial.eval (0 : ℂ)) (sub_eq_zero.mp hz)
    rw [Polynomial.eval_C, he, L0] at hc
    exact hx (hc.symm ▸ hb)
  have hfin : B.Finite := by
    apply (S.finite_toSet.biUnion (fun b hb =>
      Polynomial.finite_setOf_isRoot (hn b hb))).subset
    intro t ht
    apply Set.mem_iUnion₂.mpr
    refine ⟨(Q f).eval t, ht, ?_⟩
    change (Q f - Polynomial.C ((Q f).eval t)).eval t = 0
    simp
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have hpath := hfin.countable.isPathConnected_compl_of_one_lt_rank hrank
  have h0 : (0 : ℂ) ∈ Bᶜ := by
    change (Q f).eval 0 ∉ S
    rwa [he, L0]
  have h1 : (1 : ℂ) ∈ Bᶜ := by
    change (Q f).eval 1 ∉ S
    rwa [he, L1]
  have hsub : L '' Bᶜ ⊆ {z : I → ℂ | eval z f ∉ S} := by
    rintro z ⟨t, ht, rfl⟩
    change eval (L t) f ∉ S
    rwa [← he]
  simpa only [L0, L1] using
    (((hpath.joinedIn 0 h0 1 h1).map hL.continuousOn).mono hsub)

end SplitMonodromy
```
