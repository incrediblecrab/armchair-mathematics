```lean
open MvPolynomial

private theorem plane_pd_lt {σ B : Type*} [CommRing B]
    (i : σ) (f : MvPolynomial σ B) (hi : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  classical
  have ht (d : σ →₀ ℕ) (hd : d ∈ (pderiv i f).support) :
      (d.sum fun _ k => k) + 1 ≤ f.totalDegree := by
    have hc : f.coeff (d + Finsupp.single i 1) ≠ 0 := by
      intro hz
      exact mem_support_iff.mp hd (by rw [coeff_pderiv, hz, zero_mul])
    have H := le_totalDegree (mem_support_iff.mpr hc)
    simpa only [Finsupp.sum_add_index' (h := fun (_ : σ) (m : ℕ) => m)
      (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index
      (h := fun (_ : σ) (m : ℕ) => m) (by rfl)] using H
  cases hN : f.totalDegree with
  | zero =>
    exfalso
    apply hi
    ext d
    by_contra hn
    have hc : (pderiv i f).coeff d ≠ 0 := by simpa using hn
    have := ht d (mem_support_iff.mpr hc)
    omega
  | succ k =>
    apply Nat.lt_succ_of_le
    change (pderiv i f).support.sup _ ≤ k
    exact Finset.sup_le fun d hd => by have := ht d hd; omega

private theorem plane_integral {B : Type*} [CommRing B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (F : Polynomial B) : ∃ G : Polynomial B, G.derivative = F := by
  induction F using Polynomial.induction_on' with
  | add F H hF hH =>
    obtain ⟨G, rfl⟩ := hF
    obtain ⟨K, rfl⟩ := hH
    exact ⟨G + K, Polynomial.derivative_add⟩
  | monomial n b =>
    refine ⟨Polynomial.monomial (n+1) (b * u n), ?_⟩
    simp [Polynomial.derivative_monomial, mul_assoc, hu]

private theorem plane_invariant_step {B : Type*} [CommRing B]
    (p q s f : MvPolynomial (Fin 2) B)
    (hdiv : pderiv 0 p + pderiv 1 q = 0)
    (hs : p * pderiv 0 s + q * pderiv 1 s = 1)
    (hf : p * pderiv 0 f + q * pderiv 1 f = 0) :
    ∃ g : MvPolynomial (Fin 2) B,
      pderiv 0 f = -q * g ∧ pderiv 1 f = p * g ∧
      p * pderiv 0 g + q * pderiv 1 g = 0 := by
  let g := pderiv 0 s * pderiv 1 f - pderiv 1 s * pderiv 0 f
  have hx : pderiv 0 f = -q * g := by
    dsimp only [g]
    linear_combination (pderiv 0 s) * hf - (pderiv 0 f) * hs
  have hy : pderiv 1 f = p * g := by
    dsimp only [g]
    linear_combination (pderiv 1 s) * hf - (pderiv 1 f) * hs
  refine ⟨g, hx, hy, ?_⟩
  have H := pderiv_comm 0 1 f
  rw [hy, hx, Derivation.leibniz, Derivation.leibniz, map_neg] at H
  simp only [smul_eq_mul] at H
  linear_combination H - g * hdiv
```
