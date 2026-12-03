```lean
namespace PathBudget

abbrev Gate (V : Type) (k : ℕ) :=
  V ⊕ (Unit ⊕ ((Fin k × Fin k) ⊕ (Fin k × Fin k)))

abbrev Wiring (V : Type) (s : ℕ) := (i : Fin s) → Gate V i.val

def step {V A : Type} [Add A] [Mul A] {k : ℕ}
    (x : V → A) (c : A) (prev : Fin k → A) : Gate V k → A
  | .inl v => x v
  | .inr (.inl _) => c
  | .inr (.inr (.inl (a, b))) => prev a + prev b
  | .inr (.inr (.inr (a, b))) => prev a * prev b

def earlier {s : ℕ} (i : Fin s) (j : Fin i.val) : Fin s :=
  ⟨j.val, j.isLt.trans i.isLt⟩

noncomputable def template {V : Type} {s : ℕ} (w : Wiring V s) (i : Fin s) :
    MvPolynomial V (MvPolynomial (Fin s) ℤ) :=
  step X (C (X i)) (fun j => template w (earlier i j)) (w i)
termination_by i.val
decreasing_by exact j.isLt

noncomputable def parameters {K : Type} [Field K] {s : ℕ} (c : Fin s → K) :
    MvPolynomial (Fin s) ℤ →+* K := eval₂Hom (Int.castRingHom K) c

theorem specialize_step {V K : Type} [Field K] {s : ℕ} (w : Wiring V s)
    (c : Fin s → K) (i : Fin s) :
    map (parameters c) (template w i) =
      step X (C (c i)) (fun j => map (parameters c) (template w (earlier i j))) (w i) := by
  rw [template]
  rcases w i with v | u | ab | ab <;> simp [step, parameters]

theorem computes_iff_wiring {V K : Type} [Field K] (p : MvPolynomial V K) (s : ℕ) :
    Computes p s ↔ ∃ (w : Wiring V s) (o : Fin s) (c : Fin s → K),
      map (parameters c) (template w o) = p := by
  classical
  constructor
  · rintro ⟨l, hl, k, hk, hout⟩
    have hex (i : Fin s) : ∃ (t : Gate V i.val) (b : K),
        step X (C b) (fun j => l j.val) t = l i.val := by
      rcases hl i.val i.isLt with ⟨v, h⟩ | ⟨b, h⟩ |
        ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
      · exact ⟨.inl v, 0, h.symm⟩
      · exact ⟨.inr (.inl ()), b, h.symm⟩
      · exact ⟨.inr (.inr (.inl (⟨a, ha⟩, ⟨b, hb⟩))), 0, h.symm⟩
      · exact ⟨.inr (.inr (.inr (⟨a, ha⟩, ⟨b, hb⟩))), 0, h.symm⟩
    choose w c hc using hex
    have agree (t : ℕ) (ht : t < s) : map (parameters c) (template w ⟨t, ht⟩) = l t := by
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        rw [specialize_step, ← hc ⟨t, ht⟩]
        apply congrArg (fun prev => step X (C (c ⟨t, ht⟩)) prev (w ⟨t, ht⟩))
        exact funext fun j => ih j.val j.isLt (j.isLt.trans ht)
    exact ⟨w, ⟨k, hk⟩, c, (agree k hk).trans hout⟩
  · rintro ⟨w, o, c, ho⟩
    let l (k : ℕ) := if h : k < s then map (parameters c) (template w ⟨k, h⟩) else 0
    refine ⟨l, ?_, o.val, o.isLt, ?_⟩
    · intro k hk
      let i : Fin s := ⟨k, hk⟩
      have hprev (j : Fin i.val) :
          map (parameters c) (template w (earlier i j)) = l j.val := by
        simp [l, j.isLt.trans i.isLt, earlier]
      have hcur : l k = step X (C (c i)) (fun j => l j.val) (w i) :=
        (specialize_step w c i).trans (congrArg (fun prev => step X (C (c i)) prev (w i))
          (funext hprev)) |> fun h => by simpa [l, hk, i] using h
      generalize ht : w i = t at hcur
      rcases t with v | u | ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inl ⟨v, hcur⟩
      · exact Or.inr (Or.inl ⟨c i, hcur⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a.val, a.isLt, b.val, b.isLt, hcur⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a.val, a.isLt, b.val, b.isLt, hcur⟩))
    · simpa [l, o.isLt] using ho

noncomputable def equations {V : Type} {s : ℕ} (p : MvPolynomial V ℤ)
    (w : Wiring V s) (o : Fin s) : Set (MvPolynomial (Fin s) ℤ) :=
  Set.range fun d => (template w o).coeff d - C (p.coeff d)

def Point {s : ℕ} (S : Set (MvPolynomial (Fin s) ℤ)) (K : Type) [Field K] : Prop :=
  ∃ c : Fin s → K, ∀ q ∈ S, parameters c q = 0

theorem computes_iff_point {V K : Type} [Field K] (p : MvPolynomial V ℤ) (s : ℕ) :
    Computes (map (Int.castRingHom K) p) s ↔
      ∃ (w : Wiring V s) (o : Fin s), Point (equations p w o) K := by
  rw [computes_iff_wiring]
  apply exists_congr
  intro w
  apply exists_congr
  intro o
  apply exists_congr
  intro c
  have hc (z : ℤ) : parameters c (C z) = (Int.castRingHom K) z := eval₂_C ..
  constructor
  · intro h q hq
    obtain ⟨d, rfl⟩ := hq
    rw [map_sub, sub_eq_zero, hc]
    simpa only [coeff_map] using congrArg (fun f : MvPolynomial V K => f.coeff d) h
  · intro h
    ext d
    have hd := h _ (Set.mem_range_self d)
    change parameters c ((template w o).coeff d - C (p.coeff d)) = 0 at hd
    rwa [map_sub, sub_eq_zero, hc, ← coeff_map, ← coeff_map] at hd

theorem certificate_obstruction {s : ℕ} (S : Set (MvPolynomial (Fin s) ℤ))
    {D : ℤ} (hD : C D ∈ Ideal.span S) (K : Type) [Field K] (hn : (D : K) ≠ 0) :
    ¬ Point S K := by
  rintro ⟨c, hc⟩
  have hle : Ideal.span S ≤ RingHom.ker (parameters c) := Ideal.span_le.mpr hc
  have h : parameters c (C D) = 0 := hle hD
  exact hn (by simpa [parameters] using h)

theorem rational_unit {s : ℕ} (S : Set (MvPolynomial (Fin s) ℤ))
    (h : ¬ Point S (AlgebraicClosure ℚ)) :
    1 ∈ (Ideal.span S).map (map (Int.castRingHom ℚ)) := by
  classical
  let I := (Ideal.span S).map (map (Int.castRingHom ℚ))
  have hempty : zeroLocus (AlgebraicClosure ℚ) I = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply h
    refine ⟨x, fun q hq => ?_⟩
    have hz := mem_zeroLocus_iff.mp hx _ (Ideal.mem_map_of_mem _
      (Ideal.subset_span hq))
    have conv (f : MvPolynomial (Fin s) ℤ) :
        aeval x (map (Int.castRingHom ℚ) f) = parameters x f := by
      induction f using MvPolynomial.induction_on <;> simp_all [parameters]
    exact (conv q).symm.trans hz
  have hr : 1 ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ), hempty]
    simp [vanishingIdeal]
  obtain ⟨n, hn⟩ := hr
  simpa [I] using hn

end PathBudget

#check IsLocalization.mem_map_algebraMap_iff
#check IsLocalization.mem_map_algebraMap_iff_exists
#check IsLocalization.mem_comap_map
#check IsLocalization.eq_iff_exists
#check IsLocalization.exists_integer_multiples
#check IsLocalization.Away.lift
#check IsLocalization.Away.lift_eq
#check IsLocalization.injective
#check IsLocalization.Away.map
#check Ideal.Quotient.algebraQuotientOfLEComap
#check Algebra.IsIntegral.quotient
#check Ideal.Quotient.algebraMap_quotient
#check Ideal.IsPrime.isMaximal_of_isIntegral_of_isMaximal_comap
#check Ideal.IsMaximal.of_isIntegral_of_isMaximal_comap
#check ZMod.castHom
#check ZMod.charP_iff_prime_eq_zero
#check Int.cast_zmod_eq_zero_iff_dvd
#check IsAlgClosed.exists_ringHom_of_isIntegral
#check IsIntegralClosure.isLocalization
#check IsLocalization.Away.surj
```
