```lean
theorem sum_plugBits_eq_support_sum_fixed {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (∑ e : Fin r → Bool, plugBits e p) =
      ∑ d ∈ p.support, if ∀ i, d (.inr i) ≠ 0 then
        plugBits (fun _ => true) (monomial d (p.coeff d)) else 0 := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support, plugBits e (monomial d (p.coeff d)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (plugBits e) p.as_sum
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, plugBits e (monomial d (p.coeff d)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => sum_plugBits_monomial d (p.coeff d)

theorem sum_plugBits_zero_of_degree_lt_fixed {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : p.totalDegree < r) :
    (∑ e : Fin r → Bool, plugBits e p) = 0 := by
  classical
  rw [sum_plugBits_eq_support_sum_fixed]
  apply Finset.sum_eq_zero
  intro d hd
  apply ite_eq_right.mpr
  intro hall
  exact (Nat.not_le_of_lt hp) ((arity_le_exponent_sum d hall).trans (le_totalDegree hd))

theorem mem_joint_span_finite {A ι : Type} [CommRing A] (E : ι → Set A)
    {x : A} (hx : x ∈ Ideal.span (⋃ i, E i)) :
    ∃ t : Finset ι, x ∈ Ideal.span (⋃ i ∈ t, E i) := by
  classical
  let J (t : Finset ι) : Ideal A := Ideal.span (⋃ i ∈ t, E i)
  have monoJ {s t : Finset ι} (h : s ⊆ t) : J s ≤ J t := by
    apply Ideal.span_mono
    intro y hy
    simp only [Set.mem_iUnion] at hy ⊢
    obtain ⟨i, hi, he⟩ := hy
    exact ⟨i, h hi, he⟩
  let K : Ideal A := {
    carrier := {y | ∃ t, y ∈ J t}
    zero_mem' := ⟨∅, (J ∅).zero_mem⟩
    add_mem' := by
      rintro y z ⟨s, hs⟩ ⟨t, ht⟩
      exact ⟨s ∪ t, (J (s ∪ t)).add_mem
        (monoJ (show s ⊆ s ∪ t by simp) hs)
        (monoJ (show t ⊆ s ∪ t by simp) ht)⟩
    smul_mem' := by
      rintro a y ⟨t, ht⟩
      exact ⟨t, (J t).smul_mem a ht⟩ }
  suffices h : Ideal.span (⋃ i, E i) ≤ K from h hx
  apply Ideal.span_le.mpr
  intro y hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  exact ⟨{i}, Ideal.subset_span (Set.mem_iUnion.mpr
    ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_singleton_self i, hi⟩⟩)⟩

theorem finite_unit_iff_no_common_field {A ι : Type} [CommRing A] (E : ι → Set A) :
    (∃ t : Finset ι, (1 : A) ∈ Ideal.span (⋃ i ∈ t, E i)) ↔
      ¬ ∃ (F : Type) (_ : Field F) (φ : A →+* F), ∀ i, ∀ q ∈ E i, φ q = 0 := by
  classical
  constructor
  · rintro ⟨t, ht⟩ ⟨F, inst, φ, hφ⟩
    letI : Field F := inst
    have hle : Ideal.span (⋃ i ∈ t, E i) ≤ RingHom.ker φ := by
      apply Ideal.span_le.mpr
      intro q hq
      simp only [Set.mem_iUnion] at hq
      obtain ⟨i, _, he⟩ := hq
      exact hφ i q he
    have hz : φ 1 = 0 := hle ht
    simpa using hz
  · intro hn
    apply mem_joint_span_finite E
    let I : Ideal A := Ideal.span (⋃ i, E i)
    change (1 : A) ∈ I
    by_contra h1
    have hp : I ≠ ⊤ := by
      intro h
      exact h1 (by rw [h]; trivial)
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hp
    letI : M.IsMaximal := hM
    letI : Field (A ⧸ M) := Ideal.Quotient.field M
    apply hn
    refine ⟨A ⧸ M, inferInstance, Ideal.Quotient.mk M, ?_⟩
    intro i q hq
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hIM (Ideal.subset_span (Set.mem_iUnion.mpr ⟨i, hq⟩))

#check MvPolynomial.map_map
#check MvPolynomial.coeff_map
#check MvPolynomial.eval₂Hom
#check MvPolynomial.eval₂Hom_X
#check MvPolynomial.map_C
#check MvPolynomial.map_X
#check MvPolynomial.mem_support_iff
#check MvPolynomial.ext
```
