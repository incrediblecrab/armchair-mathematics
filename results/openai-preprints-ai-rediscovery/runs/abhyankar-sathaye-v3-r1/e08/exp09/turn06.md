```lean
open scoped Polynomial

theorem section_relation_dvd {K : Type*} [Field K] (f : K[X]) (p : (K[X])[X]) :
    f.map (Polynomial.C : K →+* K[X]) - Polynomial.C Polynomial.X ∣ p ↔
      Polynomial.eval₂AlgHom (Polynomial.aeval f) (Polynomial.X : K[X])
        (fun _ => Commute.all _ _) p = 0 := by
  let b : K[X] →ₐ[K] (K[X])[X] := Polynomial.mapAlgHom (Algebra.ofId K K[X])
  let E := Polynomial.eval₂AlgHom (Polynomial.aeval f) (Polynomial.X : K[X])
    (fun _ => Commute.all _ _)
  let H := b f - Polynomial.C Polynomial.X
  change H ∣ p ↔ E p = 0
  have bx : b Polynomial.X = Polynomial.X := Polynomial.map_X _
  have ex : E Polynomial.X = Polynomial.X := by simp [E, Polynomial.eval₂AlgHom_apply]
  have ec (c : K[X]) : E (Polynomial.C c) = Polynomial.aeval f c := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have eb : E.comp b = AlgHom.id K _ := by
    apply Polynomial.algHom_ext
    change E (b Polynomial.X) = Polynomial.X
    rw [bx, ex]
  have eh : E H = 0 := by
    change E (b f - Polynomial.C Polynomial.X) = 0
    rw [map_sub, show E (b f) = f from DFunLike.congr_fun eb f, ec, Polynomial.aeval_X, sub_self]
  let I := Ideal.span {H}
  let Q := Ideal.Quotient.mkₐ K I
  have hQ : Q (b f) = Q (Polynomial.C Polynomial.X) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton H))
  have agreeC : (Q.comp b).comp (Polynomial.aeval f) = Q.comp Polynomial.CAlgHom := by
    apply Polynomial.algHom_ext
    change Q (b (Polynomial.aeval f Polynomial.X)) = Q (Polynomial.C Polynomial.X)
    rwa [Polynomial.aeval_X]
  have hc (c : K[X]) : Q (b (Polynomial.aeval f c)) = Q (Polynomial.C c) :=
    DFunLike.congr_fun agreeC c
  have agree (s : (K[X])[X]) : Q (b (E s)) = Q s := by
    induction s using Polynomial.induction_on' with
    | add u v hu hv => simp only [map_add, hu, hv]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, ec, ex, bx, hc]
  constructor
  · rintro ⟨v, rfl⟩
    rw [map_mul, eh, zero_mul]
  · intro hp
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    change Q p = 0
    rw [← agree p, hp, map_zero, map_zero]

theorem section_relation_degree {K : Type*} [Field K] (f : K[X]) (hf : 0 < f.natDegree) :
    (f.map (Polynomial.C : K →+* K[X]) - Polynomial.C Polynomial.X).natDegree =
      f.natDegree := by
  have hd : (f.map (Polynomial.C : K →+* K[X])).natDegree = f.natDegree := by
    first | exact Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective _
          | simp
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, hd]
  rw [Polynomial.natDegree_C, hd]
  exact hf

theorem section_relation_prime {K : Type*} [Field K] (f : K[X]) (hf : 0 < f.natDegree) :
    Prime (f.map (Polynomial.C : K →+* K[X]) - Polynomial.C Polynomial.X) := by
  let H := f.map (Polynomial.C : K →+* K[X]) - Polynomial.C Polynomial.X
  let E := Polynomial.eval₂AlgHom (Polynomial.aeval f) (Polynomial.X : K[X])
    (fun _ => Commute.all _ _)
  have he (v) : H ∣ v ↔ E v = 0 := section_relation_dvd f v
  have hz : E H = 0 := (he H).1 dvd_rfl
  change Prime H
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have d : H.natDegree = f.natDegree := section_relation_degree f hf
    rw [h, Polynomial.natDegree_zero] at d
    omega
  · intro hu
    have hu' := hu.map E
    rw [hz] at hu'
    exact not_isUnit_zero hu'
  · intro u v huv
    have huv' := (he _).1 huv
    rw [map_mul, mul_eq_zero] at huv'
    exact huv'.imp (he _).2 (he _).2

#check Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
#check Polynomial.Monic.isPrimitive
#check Polynomial.Monic.sub_of_left
#check Polynomial.Monic.map
#check Polynomial.natDegree_map_eq_of_injective
#check Polynomial.aeval_def
```
