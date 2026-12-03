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
      | h t ih =>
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
  constructor
  · intro h q hq
    obtain ⟨d, rfl⟩ := hq
    have hd := congrArg (fun f : MvPolynomial V K => f.coeff d) h
    simpa [parameters, coeff_map, sub_eq_zero] using hd
  · intro h
    ext d
    have hd := h _ (Set.mem_range_self d)
    simpa [parameters, coeff_map, sub_eq_zero] using hd

theorem certificate_obstruction {s : ℕ} (S : Set (MvPolynomial (Fin s) ℤ))
    {D : ℤ} (hD : C D ∈ Ideal.span S) (K : Type) [Field K] (hn : (D : K) ≠ 0) :
    ¬ Point S K := by
  rintro ⟨c, hc⟩
  have hle : Ideal.span S ≤ RingHom.ker (parameters c) := Ideal.span_le.mpr hc
  have h : parameters c (C D) = 0 := hle hD
  exact hn (by simpa [parameters] using h)

end PathBudget

#check Ideal.exists_le_prime_disjoint
#check Ideal.exists_le_prime
#check MvPolynomial.zeroLocus_empty_iff_eq_top
#check MvPolynomial.mem_zeroLocus_iff
#check MvPolynomial.zeroLocus
#check Ideal.map_eq_top_iff
#check IsLocalization.idealMap_eq_top_iff
#check MvPolynomial.isLocalization
#check IsIntegralClosure.isLocalization
#check IsIntegral.exists_multiple_integral_of_isLocalization
#check IsIntegralClosure.exists_algebraMap_eq
#check IsLocalization.surj
#check IsAlgClosed.exists_aeval_eq_zero
```
