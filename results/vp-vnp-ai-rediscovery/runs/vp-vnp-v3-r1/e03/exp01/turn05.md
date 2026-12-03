```lean
open FirstOrder

abbrev ParamPoly (I : Type) := MvPolynomial I ℕ

noncomputable def assignParam {I F : Type} [CommSemiring F] (c : I → F) :
    ParamPoly I →+* F := eval₂Hom (Nat.castRingHom F) c

theorem assignParam_X {I F : Type} [CommSemiring F] (c : I → F) (i : I) :
    assignParam c (X i) = c i := by simp [assignParam]

theorem assignParam_C {I F : Type} [CommSemiring F] (c : I → F) (n : ℕ) :
    assignParam c (C n) = n := by simp [assignParam]

theorem nat_ringTerm (α : Type) (n : ℕ) :
    ∃ t : Language.ring.Term α, ∀ (F : Type) [Field F] (v : α → F),
      t.realize v = (n : F) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    intro F inst v
    first | rfl | simp
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 1, ?_⟩
    intro F inst v
    first
    | change t.realize v + 1 = ((n + 1 : ℕ) : F)
      rw [ht, Nat.cast_succ]
    | simp [ht]

theorem exists_paramTerm {I α : Type} (h : I → α) (p : ParamPoly I) :
    ∃ t : Language.ring.Term α, ∀ (F : Type) [Field F] (v : α → F),
      t.realize v = assignParam (v ∘ h) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨t, ht⟩ := nat_ringTerm α a
    exact ⟨t, fun F _ v => (ht F v).trans (assignParam_C _ _).symm⟩
  | add p q hp hq =>
    obtain ⟨t, ht⟩ := hp
    obtain ⟨u, hu⟩ := hq
    refine ⟨t + u, ?_⟩
    intro F inst v
    rw [map_add]
    first
    | change t.realize v + u.realize v = _
      rw [ht, hu]
    | simp [ht, hu]
  | mul_X p i hp =>
    obtain ⟨t, ht⟩ := hp
    refine ⟨t * Language.var (h i), ?_⟩
    intro F inst v
    rw [map_mul, assignParam_X]
    first
    | change t.realize v * v (h i) = _
      rw [ht]
      rfl
    | change t.realize v * v (h i) = _
      rw [ht]
    | simp [ht]

noncomputable def paramTerm {I α : Type} (h : I → α) (p : ParamPoly I) :
    Language.ring.Term α := Classical.choose (exists_paramTerm h p)

theorem realize_paramTerm {I α : Type} (h : I → α) (p : ParamPoly I)
    (F : Type) [Field F] (v : α → F) :
    (paramTerm h p).realize v = assignParam (v ∘ h) p :=
  Classical.choose_spec (exists_paramTerm h p) F v

noncomputable def degreeGuard {I α V : Type} (h : I → α)
    (p : MvPolynomial V (ParamPoly I)) (m : ℕ) : Language.ring.Formula α := by
  classical
  exact Language.Formula.iInf fun d : ↥(p.support.filter (fun d => m < d.sum (fun _ n => n))) =>
    (paramTerm h (p.coeff d.val)).equal 0

theorem realize_degreeGuard {I α V F : Type} [Field F] (h : I → α)
    (p : MvPolynomial V (ParamPoly I)) (m : ℕ) (v : α → F) :
    (degreeGuard h p m).Realize v ↔ (MvPolynomial.map (assignParam (v ∘ h)) p).totalDegree ≤ m := by
  classical
  rw [degreeGuard, Language.Formula.realize_iInf]
  let S := p.support.filter fun d => m < d.sum (fun _ n => n)
  change (∀ d : ↥S, (paramTerm h (p.coeff d.val)).realize v = (0 : F)) ↔ _
  simp only [realize_paramTerm]
  constructor
  · intro hz
    apply Finset.sup_le
    intro d hd
    by_contra! hbig
    have hne := mem_support_iff.mp hd
    rw [coeff_map] at hne
    have hmem : d ∈ p.support := mem_support_iff.mpr (fun z => hne (by simp [z]))
    exact hne (hz ⟨d, Finset.mem_filter.mpr ⟨hmem, hbig⟩⟩)
  · intro hd d
    have hbig := (Finset.mem_filter.mp d.property).2
    by_contra hn
    have hm : d.val ∈ (MvPolynomial.map (assignParam (v ∘ h)) p).support :=
      mem_support_iff.mpr (by simpa only [coeff_map] using hn)
    exact (Nat.not_le_of_lt hbig) ((le_totalDegree hm).trans hd)

noncomputable def equalGuard {I J α V : Type} (h : I → α) (j : J → α)
    (p : MvPolynomial V (ParamPoly I)) (q : MvPolynomial V (ParamPoly J)) :
    Language.ring.Formula α := by
  classical
  exact Language.Formula.iInf fun d : ↥(p.support ∪ q.support) =>
    (paramTerm h (p.coeff d.val)).equal (paramTerm j (q.coeff d.val))

theorem realize_equalGuard {I J α V F : Type} [Field F] (h : I → α) (j : J → α)
    (p : MvPolynomial V (ParamPoly I)) (q : MvPolynomial V (ParamPoly J)) (v : α → F) :
    (equalGuard h j p q).Realize v ↔
      MvPolynomial.map (assignParam (v ∘ h)) p = MvPolynomial.map (assignParam (v ∘ j)) q := by
  classical
  rw [equalGuard, Language.Formula.realize_iInf]
  change (∀ d : ↥(p.support ∪ q.support),
    (paramTerm h (p.coeff d.val)).realize v = (paramTerm j (q.coeff d.val)).realize v) ↔ _
  simp only [realize_paramTerm]
  constructor
  · intro hz
    ext d
    rw [coeff_map, coeff_map]
    by_cases hd : d ∈ p.support ∪ q.support
    · exact hz ⟨d,hd⟩
    · have hp : p.coeff d = 0 := not_not.mp fun hn =>
        hd (Finset.mem_union.mpr (Or.inl (mem_support_iff.mpr hn)))
      have hq : q.coeff d = 0 := not_not.mp fun hn =>
        hd (Finset.mem_union.mpr (Or.inr (mem_support_iff.mpr hn)))
      simp [hp, hq]
  · intro h d
    simpa only [coeff_map] using congrArg (fun z : MvPolynomial V F => z.coeff d.val) h

#check Language.Formula.realize_imp
#check Language.Sentence.realize_iff
#check Language.Formula.iInf
#check Language.Formula.iSup
#check Language.Sentence
#synth Language.ring.Structure ℚ
```
