```lean
open Set Topology

theorem strata_no_rational_sqrt_X (k : Type) [Field k] :
    ¬ ∃ u : RatFunc k, u ^ 2 = RatFunc.X := by
  rintro ⟨u, h⟩
  have hu : u ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using h.symm)
  rw [pow_two] at h
  have hd := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_mul hu hu, RatFunc.intDegree_X] at hd
  omega

theorem strata_square_layout_iff {k : Type} [Field k] [CharP k 2] (u t : k) :
    (Polynomial.C u * Polynomial.X + 1)^2 = Polynomial.C t * Polynomial.X^2 + 1
      ↔ u^2 = t := by
  have h2 : (2 : Polynomial k) = 0 := by
    simp [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
  have he : (Polynomial.C u * Polynomial.X + 1)^2 =
      Polynomial.C (u^2) * Polynomial.X^2 + 1 := by
    simp [add_sq, h2, mul_pow]
  rw [he]
  constructor
  · intro h
    have hc := congrArg (fun p : Polynomial k => p.coeff 2) h
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] using hc
  · rintro rfl
    rfl

theorem strata_square_layout_generic_rational (k : Type) [Field k] [CharP k 2] :
    ¬ ∃ u : RatFunc k, (Polynomial.C u * Polynomial.X + 1)^2 =
      Polynomial.C RatFunc.X * Polynomial.X^2 + 1 := by
  rintro ⟨u, hu⟩
  exact strata_no_rational_sqrt_X k ⟨u, (strata_square_layout_iff _ _).mp hu⟩

theorem strata_square_layout_geometric {k : Type} [Field k] [CharP k 2]
    [IsAlgClosed k] (t : k) :
    ∃ u : k, (Polynomial.C u * Polynomial.X + 1)^2 =
      Polynomial.C t * Polynomial.X^2 + 1 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t (n := 2) (by decide)
  exact ⟨u, (strata_square_layout_iff _ _).mpr hu⟩

section
variable {X : Type} [TopologicalSpace X] {s : Set X}
example (hs : IsConstructible s) : True := by
  unfold IsConstructible at hs
  trace_state
  trivial

def strataGerm (x : X) (s : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, (y ∈ s ↔ x ∈ s)

theorem strataGerm_of_open {x : X} (hx : IsGenericPoint x univ) (hs : IsOpen s) :
    strataGerm x s := by
  by_cases h : x ∈ s
  · exact ⟨s, hs, h, fun _ hy => iff_of_true hy h⟩
  · refine ⟨univ, isOpen_univ, mem_univ _, fun y _ => iff_of_false ?_ h⟩
    exact fun hy => h ((hx.mem_open_set_iff hs).mpr ⟨y, mem_univ _, hy⟩)

theorem strataGerm_compl {x : X} (hs : strataGerm x s) : strataGerm x sᶜ := by
  obtain ⟨U, hU, hx, h⟩ := hs
  exact ⟨U, hU, hx, fun y hy => not_congr (h y hy)⟩

theorem strataGerm_union {x : X} {t : Set X} (hs : strataGerm x s)
    (ht : strataGerm x t) : strataGerm x (s ∪ t) := by
  obtain ⟨U, hU, hx, hu⟩ := hs
  obtain ⟨V, hV, hx', hv⟩ := ht
  exact ⟨U ∩ V, hU.inter hV, ⟨hx, hx'⟩, fun y hy => or_congr (hu y hy.1) (hv y hy.2)⟩
end

#find _ → ∃ P : Ideal _, P.IsPrime ∧ Disjoint _ _
#check Ideal.exists_le_prime_disjoint
#check Ideal.exists_le_prime_disjoint_submonoid
#check Ideal.comap_bot
#check RingHom.injective_iff_ker_eq_bot
#check PrimeSpectrum.isConstructible_range_comap
```
