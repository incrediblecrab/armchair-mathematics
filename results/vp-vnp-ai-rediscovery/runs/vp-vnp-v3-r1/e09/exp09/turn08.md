REPORT:

Neither `answer_P` nor `answer_notP` is proved. The fixed-budget result is **simultaneous**: on each irreducible verifier component, there is one dense principal open on which every candidate layout has the same geometric feasibility status as at the generic point. Thus, if no layout works generically, none works anywhere on that open. If a particular layout works generically, that same layout works throughout the open, though its constants need not be rational functions of the verifier parameters.

**Application to circuits.** Fix the variable counts, verifier layout, and output gate budget. There are finitely many output layouts: only the constant *values*, not the gate instructions or output indices, range over an infinite set. Give the verifier constants parameters and expand its gates as polynomials. Vanishing of the output coefficients above the verifier degree bound cuts out the degree-valid locus; this does not constrain intermediate degrees. On a reduced irreducible component with coordinate domain \(A\), the Boolean sum has coefficients in \(A\). For each output layout, introduce unknown constants \(u_1,\ldots,u_h\). Equating coefficients with the Boolean sum gives a finite list of equations generating an ideal \(I\subset A[u_1,\ldots,u_h]\).

Write \(K=\operatorname{Frac}(A)\). The two generic cases have explicit specialization arguments:

1. **Feasible over \(\overline K\).** Choose a solution \(u\). Clear the denominators of the coefficients of monic equations for all \(u_j\) over \(K\), obtaining \(0\ne d\in A\). Then \(A_d\subset A_d[u_1,\ldots,u_h]\) is finite integral, and the layout equations still hold there. For each prime in \(D(d)\), lying-over gives a prime above it with finite residue-field extension. Embedding that extension into an algebraic closure of the base residue field gives a specialized solution.
2. **Infeasible over \(\overline K\).** The extended ideal in \(K[u_1,\ldots,u_h]\) is the unit ideal: otherwise a maximal-ideal quotient would be a finite extension of \(K\) and yield a solution in \(\overline K\). Clear denominators in an expression for \(1\) to obtain \(0\ne d\in A\) with \(d\in I\). At every point of \(D(d)\), a solution would force the nonzero image of \(d\) to vanish.

Taking the product of the finitely many denominators gives one open for all layouts. On a Noetherian closed remainder, repeat on its finitely many irreducible components. Removing the other components from each chosen component-open makes these pieces disjoint and open relative to the remainder; each still contains its component’s generic point. Their complement is proper closed, so Noetherian induction gives a finite stratification. This recursion and the circuit-to-presentation construction are mathematical arguments here, not Lean-checked circuit lemmas.

**Lean status.** Turn 7 locally elaborated the spectrum-level dense-open step, the cleared ideal certificate, the geometric Nullstellensatz test, and the characteristic-two example. The example detects an actual false negative from testing over \(k(t)\): the layout equation is equivalent to \(u^2=t\); a nonzero rational square has even integer degree, whereas \(t\) has degree one. Over an algebraically closed field every \(t\) has a square root.

The whole submission did **not** compile. The supplied prefix failed at l09’s `coeff d p` and downstream at l11. Separately, `strata_points_of_presentation` supplied the zero and multiplication proofs in the opposite order from the generated goals. I therefore do not count that Lean bridge, or the fiber equivalence depending on it, as verified. The independent proof text that elaborated follows; unused tactic alternatives are omitted.

```lean
open Set Topology

section
variable {X : Type} [TopologicalSpace X] {x : X} {Z s t : Set X}

def strataRel (x : X) (Z s : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ Z, y ∈ U → (y ∈ s ↔ x ∈ s)

theorem strataRelOpen (hx : IsGenericPoint x Z) (hs : IsOpen s) :
    strataRel x Z s := by
  by_cases h : x ∈ s
  · exact ⟨s, hs, h, fun _ _ hy => iff_of_true hy h⟩
  · refine ⟨univ, isOpen_univ, mem_univ _, fun y hy _ => iff_of_false ?_ h⟩
    exact fun hys => h ((hx.mem_open_set_iff hs).mpr ⟨y, hy, hys⟩)

theorem strataRelCompl (hs : strataRel x Z s) : strataRel x Z sᶜ := by
  obtain ⟨U, hU, hx, h⟩ := hs
  exact ⟨U, hU, hx, fun y hy hyU => not_congr (h y hy hyU)⟩

theorem strataRelUnion (hs : strataRel x Z s) (ht : strataRel x Z t) :
    strataRel x Z (s ∪ t) := by
  obtain ⟨U, hU, hx, hu⟩ := hs
  obtain ⟨V, hV, hx', hv⟩ := ht
  exact ⟨U ∩ V, hU.inter hV, ⟨hx, hx'⟩,
    fun y hy h => or_congr (hu y hy h.1) (hv y hy h.2)⟩

theorem strataRelInter (hs : strataRel x Z s) (ht : strataRel x Z t) :
    strataRel x Z (s ∩ t) := by
  obtain ⟨U, hU, hx, hu⟩ := hs
  obtain ⟨V, hV, hx', hv⟩ := ht
  exact ⟨U ∩ V, hU.inter hV, ⟨hx, hx'⟩,
    fun y hy h => and_congr (hu y hy h.1) (hv y hy h.2)⟩

theorem strataRelConstructible (hx : IsGenericPoint x Z) (hs : IsConstructible s) :
    strataRel x Z s := by
  let B : BooleanSubalgebra (Set X) :=
    { carrier := {t | strataRel x Z t}
      supClosed' := by
        intro a b c d
        exact strataRelUnion (by assumption) (by assumption)
      infClosed' := by
        intro a b c d
        exact strataRelInter (by assumption) (by assumption)
      compl_mem' := fun ha => strataRelCompl ha
      bot_mem' := strataRelOpen hx isOpen_empty }
  have hB : BooleanSubalgebra.closure {U : Set X | IsOpen U ∧ IsRetrocompact U} ≤ B :=
    BooleanSubalgebra.closure_le.mpr fun _ hU => strataRelOpen hx hU.1
  exact hB hs

theorem strataCommonOpen {ι : Type} (L : ι → Set X) (hx : IsGenericPoint x Z)
    (hL : ∀ i, IsConstructible (L i)) (T : Finset ι) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ i ∈ T, ∀ y ∈ Z, y ∈ U → (y ∈ L i ↔ x ∈ L i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨univ, isOpen_univ, mem_univ _, by simp⟩
  | @insert i T _ ih =>
    obtain ⟨U, hU, hxU, hu⟩ := ih
    obtain ⟨V, hV, hxV, hv⟩ := strataRelConstructible hx (hL i)
    refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
    intro j hj y hy hUV
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hv y hy hUV.2
    · exact hu j hj y hy hUV.1
end

theorem strata_basic_layouts {A ι : Type} [CommRing A] [Fintype ι]
    {B : ι → Type} [∀ i, CommRing (B i)] (φ : ∀ i, A →+* B i)
    (hφ : ∀ i, (φ i).FinitePresentation) (x : PrimeSpectrum A) :
    ∃ d : A, x ∈ PrimeSpectrum.basicOpen d ∧
      ∀ i y, y ∈ closure ({x} : Set (PrimeSpectrum A)) → y ∈ PrimeSpectrum.basicOpen d →
        (y ∈ range (PrimeSpectrum.comap (φ i)) ↔ x ∈ range (PrimeSpectrum.comap (φ i))) := by
  have hx : IsGenericPoint x (closure {x}) := rfl
  obtain ⟨U, hU, hxU, h⟩ := strataCommonOpen _ hx
    (fun i => PrimeSpectrum.isConstructible_range_comap (hφ i)) Finset.univ
  obtain ⟨_, ⟨d, rfl⟩, hxd, hdU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxU hU
  exact ⟨d, hxd, fun i y hy hyd => h i (Finset.mem_univ _) y hy (hdU hyd)⟩

theorem strata_dense_step {A ι : Type} [CommRing A] [Fintype ι]
    {B : ι → Type} [∀ i, CommRing (B i)] (φ : ∀ i, A →+* B i)
    (hφ : ∀ i, (φ i).FinitePresentation) (x : PrimeSpectrum A) :
    let Z := closure ({x} : Set (PrimeSpectrum A))
    ∃ d : A, let U : Set (PrimeSpectrum A) := PrimeSpectrum.basicOpen d
      closure (Z ∩ U) = Z ∧ IsClosed (Z \ U) ∧ Z \ U ⊂ Z ∧
      ∀ i y, y ∈ Z ∩ U →
        (y ∈ range (PrimeSpectrum.comap (φ i)) ↔ x ∈ range (PrimeSpectrum.comap (φ i))) := by
  dsimp only
  obtain ⟨d, hxd, h⟩ := strata_basic_layouts φ hφ x
  have hxZ : x ∈ closure ({x} : Set (PrimeSpectrum A)) := subset_closure (mem_singleton x)
  refine ⟨d, le_antisymm (closure_minimal inter_subset_left isClosed_closure) ?_,
    isClosed_closure.inter (PrimeSpectrum.basicOpen d).isOpen.isClosed_compl,
    ⟨fun _ hy => hy.1, fun hh => (hh hxZ).2 hxd⟩, fun i y hy => h i y hy.1 hy.2⟩
  exact closure_mono (singleton_subset_iff.mpr ⟨hxZ, hxd⟩)

theorem strata_generic_obstruction {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    (φ : A →+* B)
    (h : (⟨⊥, inferInstance⟩ : PrimeSpectrum A) ∉ range (PrimeSpectrum.comap φ)) :
    ∃ d : A, d ≠ 0 ∧ φ d = 0 := by
  classical
  by_contra hn
  let S : Submonoid B :=
    { carrier := {b | ∃ a : A, a ≠ 0 ∧ φ a = b}
      one_mem' := ⟨1, one_ne_zero, map_one φ⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a*b, mul_ne_zero ha hb, map_mul φ _ _⟩ }
  have hd : Disjoint (↑(⊥ : Ideal B) : Set B) (↑S : Set B) := by
    apply Set.disjoint_left.mpr
    intro z hz hS
    obtain ⟨a, ha, he⟩ := hS
    exact hn ⟨a, ha, he.trans (Ideal.mem_bot.mp hz)⟩
  obtain ⟨q, hq, _, hdis⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal B) S hd
  apply h
  refine ⟨⟨q, hq⟩, ?_⟩
  apply PrimeSpectrum.ext
  apply le_antisymm _ bot_le
  intro a ha
  by_contra h0
  exact Set.disjoint_left.mp hdis (show φ a ∈ q from ha)
    (show φ a ∈ S from ⟨a, fun he => h0 (Ideal.mem_bot.mpr he), rfl⟩)

theorem strata_cleared_certificate {A σ : Type} [CommRing A] [IsDomain A]
    (I : Ideal (MvPolynomial σ A))
    (h : (⟨⊥, inferInstance⟩ : PrimeSpectrum A) ∉
      range (PrimeSpectrum.comap ((Ideal.Quotient.mk I).comp C))) :
    ∃ d : A, d ≠ 0 ∧ C d ∈ I := by
  obtain ⟨d, hd, he⟩ := strata_generic_obstruction _ h
  exact ⟨d, hd, Ideal.Quotient.eq_zero_iff_mem.mp he⟩

theorem strata_geometric_test {k σ : Type} (K : Type) [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [Finite σ] (I : Ideal (MvPolynomial σ k)) :
    (MvPolynomial.zeroLocus K I).Nonempty ↔ I ≠ ⊤ := by
  classical
  constructor
  · rintro ⟨z, hz⟩ rfl
    have h := MvPolynomial.mem_zeroLocus_iff.mp hz 1 (Submodule.mem_top)
    exact one_ne_zero ((map_one (aeval z)).symm.trans h)
  · intro h
    by_contra h0
    have he := Set.not_nonempty_iff_eq_empty.mp h0
    apply h
    apply Ideal.radical_eq_top.mp
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I, he,
      MvPolynomial.vanishingIdeal_empty]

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
    have hc := congrArg (fun p : Polynomial k => p.coeff 2) (add_right_cancel h)
    simp only [Polynomial.coeff_C_mul_X_pow] at hc
    simpa using hc
  · rintro rfl
    rfl

theorem strata_square_layout_generic_rational (k : Type) [Field k] [CharP k 2] :
    ¬ ∃ u : RatFunc k, (Polynomial.C u * Polynomial.X + 1)^2 =
      Polynomial.C RatFunc.X * Polynomial.X^2 + 1 := by
  rintro ⟨u, h⟩
  have he := (strata_square_layout_iff _ _).mp h
  have hu : u ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using he.symm)
  rw [pow_two] at he
  have hd := congrArg RatFunc.intDegree he
  rw [RatFunc.intDegree_mul hu hu, RatFunc.intDegree_X] at hd
  omega

theorem strata_square_layout_geometric {k : Type} [Field k] [CharP k 2]
    [IsAlgClosed k] (t : k) :
    ∃ u : k, (Polynomial.C u * Polynomial.X + 1)^2 =
      Polynomial.C t * Polynomial.X^2 + 1 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t (n := 2) (by decide)
  exact ⟨u, (strata_square_layout_iff _ _).mpr hu⟩
```

The line is useful for distinguishing generic hardness from hardness confined to exceptional verifier parameters. Its limit is the order of quantifiers: stratification classifies feasibility **after** the budgets are fixed. It supplies neither one polynomial budget covering every stratum for all \(m\) over a field, nor violations of every polynomial budget over every field. It also gives no descent of geometric circuit constants to a non-algebraically-closed base field.
