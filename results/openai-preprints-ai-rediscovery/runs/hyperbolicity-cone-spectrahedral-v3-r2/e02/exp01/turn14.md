```lean
open Polynomial MvPolynomial in
theorem vamos_lift_parallel_divisibility {σ : Type}
    (h g : Polynomial (MvPolynomial σ ℝ)) (hm : h.Monic)
    (hs : ∀ y : σ → ℝ, h.map (MvPolynomial.eval y) ∣ g.map (MvPolynomial.eval y)) :
    h ∣ g := by
  apply (Polynomial.modByMonic_eq_zero_iff_dvd hm).mp
  ext n
  apply MvPolynomial.funext
  intro y
  let E := MvPolynomial.eval y
  have hc : (g %ₘ h).map E = g.map E %ₘ h.map E := by exact?
  have hz : g.map E %ₘ h.map E = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (hm.map E)).mpr (hs y)
  have he := congrArg (fun q : Polynomial ℝ => q.coeff n) (hc.trans hz)
  simpa [Polynomial.coeff_map, E] using he

#check MvPolynomial.optionEquivLeft
#check Polynomial.natDegree_le_of_degree_le
#check Polynomial.natDegree_mul
#check Polynomial.natDegree_sum_le
```
