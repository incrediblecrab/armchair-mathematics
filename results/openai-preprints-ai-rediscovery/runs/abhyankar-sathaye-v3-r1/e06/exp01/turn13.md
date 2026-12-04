```lean
namespace ConeOrbit

open scoped Polynomial

variable {k : Type*} [Field k] [CharZero k]

theorem one_mem_of_derivative_closed (J : Ideal k[X])
    (hD : ∀ p ∈ J, Polynomial.derivative p ∈ J)
    (hex : ∃ p ∈ J, p ≠ 0) : (1 : k[X]) ∈ J := by
  obtain ⟨p, hp, hp0⟩ := hex
  suffices H : ∀ n : ℕ, ∀ q : k[X], q.natDegree = n → q ∈ J → q ≠ 0 → 1 ∈ J from
    H _ p rfl hp hp0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hqn hq hq0
    by_cases hn : n = 0
    · have he := Polynomial.eq_C_of_natDegree_eq_zero (hqn.trans hn)
      have hc : q.coeff 0 ≠ 0 := by
        intro hz
        exact hq0 (he.trans (by rw [hz, map_zero]))
      have hm : Polynomial.C (q.coeff 0) ∈ J := he ▸ hq
      have hh := J.mul_mem_left (Polynomial.C (q.coeff 0)⁻¹) hm
      rwa [← map_mul, inv_mul_cancel₀ hc, map_one] at hh
    · have hqdeg : q.natDegree ≠ 0 := fun h => hn (hqn.symm.trans h)
      have hd : q.derivative ≠ 0 := by
        intro hz
        have he := Polynomial.eq_C_of_derivative_eq_zero hz
        exact hqdeg ((congrArg Polynomial.natDegree he).trans (Polynomial.natDegree_C _))
      exact ih _ ((Polynomial.natDegree_derivative_lt hqdeg).trans_eq hqn)
        q.derivative rfl (hD q hq) hd

theorem derivative_closed_span (S : Set k[X])
    (hS : ∀ p ∈ S, Polynomial.derivative p ∈ Ideal.span S) :
    ∀ p ∈ Ideal.span S, Polynomial.derivative p ∈ Ideal.span S := by
  let J := Ideal.span S
  let K : Ideal k[X] :=
    { carrier := {p | p ∈ J ∧ Polynomial.derivative p ∈ J}
      zero_mem' := ⟨J.zero_mem, by simpa using J.zero_mem⟩
      add_mem' := by
        intro p q hp hq
        exact ⟨J.add_mem hp.1 hq.1, by
          rw [Polynomial.derivative_add]
          exact J.add_mem hp.2 hq.2⟩
      smul_mem' := by
        intro a p hp
        refine ⟨J.mul_mem_left a hp.1, ?_⟩
        change Polynomial.derivative (a * p) ∈ J
        rw [Polynomial.derivative_mul]
        apply J.add_mem <;>
          first | exact J.mul_mem_left _ hp.1 | exact J.mul_mem_left _ hp.2
                | rw [mul_comm]; exact J.mul_mem_left _ hp.1
                | rw [mul_comm]; exact J.mul_mem_left _ hp.2 }
  have h : Ideal.span S ≤ K :=
    Ideal.span_le.mpr (fun x hx => ⟨Ideal.subset_span hx, hS x hx⟩)
  exact fun p hp => (h hp).2

theorem orbit_ideal_contains_one {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k A A) (I : Ideal A) (f : A →+* k[X])
    (htangent : ∀ x ∈ I, D x ∈ I)
    (hcurve : ∀ x, (f x).derivative = f (D x))
    (haway : ∃ x ∈ I, f x ≠ 0) :
    (1 : k[X]) ∈ Ideal.map f I := by
  let S : Set k[X] := f '' (I : Set A)
  change 1 ∈ Ideal.span S
  apply one_mem_of_derivative_closed
  · apply derivative_closed_span
    rintro _ ⟨x, hx, rfl⟩
    rw [hcurve]
    exact Ideal.subset_span ⟨D x, htangent x hx, rfl⟩
  · obtain ⟨x, hx, hn⟩ := haway
    exact ⟨f x, Ideal.subset_span ⟨x, hx, rfl⟩, hn⟩

theorem unimodular_triple_of_tangency (x y z : k[X])
    (htangent : ∀ p ∈ ({x,y,z} : Set k[X]),
      Polynomial.derivative p ∈ Ideal.span ({x,y,z} : Set k[X]))
    (hnz : x ≠ 0) :
    ∃ u v w : k[X], u*x + v*y + w*z = 1 := by
  let S : Set k[X] := {x,y,z}
  have hone : (1 : k[X]) ∈ Ideal.span S :=
    one_mem_of_derivative_closed _ (derivative_closed_span S htangent)
      ⟨x, Ideal.subset_span (by simp [S]), hnz⟩
  let B : Ideal k[X] :=
    { carrier := {p | ∃ u v w : k[X], u*x + v*y + w*z = p}
      zero_mem' := ⟨0, 0, 0, by simp⟩
      add_mem' := by
        rintro p q ⟨u,v,w, rfl⟩ ⟨l,m,n, rfl⟩
        exact ⟨u+l,v+m,w+n, by ring⟩
      smul_mem' := by
        rintro a p ⟨u,v,w,rfl⟩
        refine ⟨a*u,a*v,a*w,?_⟩
        change _ = a * _
        ring }
  have h : Ideal.span S ≤ B := by
    apply Ideal.span_le.mpr
    intro p hp
    change p ∈ ({x,y,z} : Set k[X]) at hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact ⟨1,0,0,by simp⟩
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact ⟨0,1,0,by simp⟩
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact ⟨0,0,1,by simp⟩
  exact h hone

end ConeOrbit

#check Polynomial.coeff_monomial
#check Polynomial.coeff_derivative
#check Function.iterate_add_apply
#check Polynomial.eval_zero
#check Nat.factorial_succ
```
