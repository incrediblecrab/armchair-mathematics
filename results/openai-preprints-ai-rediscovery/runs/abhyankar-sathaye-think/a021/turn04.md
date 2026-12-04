```lean
open MvPolynomial

set_option maxHeartbeats 800000 in
theorem square_remainder_forces_scalar_residue {n : ℕ} (hn : 1 ≤ n)
    (F U G V : MvPolynomial (Fin n) ℂ)
    (hquot : QuotientIsPolynomialRing n F) (h : F = U ^ 2 + G ^ 2 * V) :
    ∃ c : ℂ, c ≠ 0 ∧ F ∣ G - C c := by
  classical
  have hpos := Problem.quotientPolynomial_totalDegree_pos hn hquot
  have hF : F ≠ 0 := by
    intro hz
    simp [hz] at hpos
  obtain ⟨e⟩ := hquot
  let R := MvPolynomial (Fin n) ℂ
  let B := MvPolynomial (Fin (n - 1)) ℂ
  let I : Ideal R := Ideal.span {F}
  let q := Ideal.Quotient.mkₐ ℂ I
  let ρ : R →ₐ[ℂ] B := e.toAlgHom.comp q
  have hsur : Function.Surjective ρ :=
    e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  choose v hv using fun i : Fin (n - 1) => hsur (X i)
  let b : B →ₐ[ℂ] R := aeval v
  have hb : ρ.comp b = AlgHom.id ℂ B := by
    apply MvPolynomial.algHom_ext
    intro i
    change ρ (b (X i)) = X i
    rw [show b (X i) = v i from MvPolynomial.aeval_X _ _]
    exact hv i
  let s := b.comp ρ
  have hqs (r : R) : q (s r) = q r := by
    apply e.injective
    change ρ (b (ρ r)) = ρ r
    exact DFunLike.congr_fun hb (ρ r)
  have hqF : q F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
  have hsF : s F = 0 := by
    change b (e (q F)) = 0
    rw [hqF, map_zero, map_zero]
  have diff (r : R) : F ∣ r - s r :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hqs r).symm)
  obtain ⟨u, hu⟩ := diff U
  obtain ⟨g, hg⟩ := diff G
  obtain ⟨w, hw⟩ := diff V
  have hzero : (s U) ^ 2 + (s G) ^ 2 * s V = 0 := calc
    _ = s (U ^ 2 + G ^ 2 * V) := by simp only [map_add, map_pow, map_mul]
    _ = s F := congrArg s h.symm
    _ = 0 := hsF
  have hmul :
      F * 1 = F * (u * (U + s U) + g * (G + s G) * V + (s G) ^ 2 * w) := calc
    F * 1 = (U - s U) * (U + s U) + (G - s G) * (G + s G) * V +
        (s G) ^ 2 * (V - s V) := by linear_combination h + hzero
    _ = _ := by rw [hu, hg, hw]; ring
  have h1 := mul_left_cancel₀ hF hmul

  -- Modulo both F and G, U is nilpotent, but the divided identity makes it a unit.
  let K : Ideal (R ⧸ I) := Ideal.span {q G}
  let π := Ideal.Quotient.mk K
  let k := π.comp q.toRingHom
  have hks (r : R) : k (s r) = k r := congrArg π (hqs r)
  have hkG : k G = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (show q G ∈ K from Ideal.subset_span (Set.mem_singleton (q G)))
  have hkF : k F = 0 := (congrArg π hqF).trans (map_zero π)
  have hsq : k U ^ 2 = 0 := by
    simpa only [map_add, map_mul, map_pow, hkG, zero_pow (by decide : 2 ≠ 0),
      zero_mul, add_zero] using (congrArg k h).symm.trans hkF
  have hone : (1 : (R ⧸ I) ⧸ K) = k u * (k U + k U) := by
    simpa only [map_one, map_add, map_mul, map_pow, hks, hkG, zero_add, mul_zero,
      zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] using congrArg k h1
  have htriv : (1 : (R ⧸ I) ⧸ K) = 0 := calc
    1 = (k u * (k U + k U)) ^ 2 := by rw [← hone, one_pow]
    _ = (4 * k u ^ 2) * k U ^ 2 := by ring
    _ = 0 := by rw [hsq, mul_zero]
  have hm : (1 : R ⧸ I) ∈ K :=
    Ideal.Quotient.eq_zero_iff_mem.mp (show π 1 = 0 from (map_one π).trans htriv)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hm
  have hprod : IsUnit (q G * a) := by rw [← ha]; exact isUnit_one
  have hunit : IsUnit (ρ G) := (isUnit_of_mul_isUnit_left hprod).map e.toAlgHom
  obtain ⟨hc, hdeg⟩ := isUnit_iff_totalDegree_of_isReduced.mp hunit
  let c : ℂ := (ρ G).coeff 0
  have he : ρ G = C c := totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hres : q G = q (C c) := by
    apply e.injective
    exact he.trans (ρ.commutes c).symm
  exact ⟨c, isUnit_iff_ne_zero.mp hc, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hres)⟩
```
