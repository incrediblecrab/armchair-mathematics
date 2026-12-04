```lean
namespace TorusSpread
open MvPolynomial

theorem lift_family {ι σ : Type} [Fintype ι] (f : ι → MvPolynomial σ ℂ) :
    ∃ B : Subalgebra ℤ ℂ, Algebra.FiniteType ℤ B ∧
      ∃ g : ι → MvPolynomial σ B, ∀ i, map B.val.toRingHom (g i) = f i := by
  classical
  let S := Finset.univ.biUnion (fun i => (f i).coeffs)
  let B := Algebra.adjoin ℤ (S : Set ℂ)
  have hfg : B.FG := ⟨S, rfl⟩
  refine ⟨B, B.fg_iff_finiteType.mp hfg, ?_⟩
  have hr (i : ι) : f i ∈ Set.range (map (σ := σ) B.val.toRingHom) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    have hcS : c ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩
    exact ⟨⟨c, Algebra.subset_adjoin hcS⟩, rfl⟩
  exact Classical.skolem.mp hr

theorem map_subst {R S α β : Type} [CommRing R] [CommRing S] (h : R →+* S)
    (u : α → MvPolynomial β R) (p : MvPolynomial α R) :
    map h (aeval u p) = aeval (fun i => map h (u i)) (map h p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, hp]

theorem eval_subst {K α β : Type} [Field K] (x : β → K)
    (u : α → MvPolynomial β K) (p : MvPolynomial α K) :
    eval x (aeval u p) = eval (fun i => eval x (u i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_X, hp]

-- The cylinder certificate can be taken to be one involution: swap w with
-- a new variable. Include auxiliary polynomials (such as G) in the same model.
theorem spread_involution {σ δ : Type} [Fintype σ] [Fintype δ]
    (u : σ → MvPolynomial σ ℂ) (extra : δ → MvPolynomial σ ℂ)
    (hu : ∀ i, aeval u (u i) = X i) :
    ∃ B : Subalgebra ℤ ℂ, Algebra.FiniteType ℤ B ∧
      ∃ (v : σ → MvPolynomial σ B) (g : δ → MvPolynomial σ B),
        (∀ i, map B.val.toRingHom (v i) = u i) ∧
        (∀ j, map B.val.toRingHom (g j) = extra j) ∧
        ∀ i, aeval v (v i) = X i := by
  obtain ⟨B, hB, f, hf⟩ := lift_family (Sum.elim u extra)
  let v := fun i => f (Sum.inl i)
  have hv : ∀ i, map B.val.toRingHom (v i) = u i := fun i => hf (Sum.inl i)
  refine ⟨B, hB, v, fun j => f (Sum.inr j), hv, fun j => hf (Sum.inr j), ?_⟩
  intro i
  apply MvPolynomial.map_injective B.val.toRingHom Subtype.val_injective
  rw [map_subst, show (fun j => map B.val.toRingHom (v j)) = u from funext hv,
    hv, hu, map_X]

theorem specialize_involution {σ R K : Type} [CommRing R] [Field K]
    (h : R →+* K) (v : σ → MvPolynomial σ R) (hv : ∀ i, aeval v (v i) = X i) :
    ∃ e : (σ → K) ≃ (σ → K), ∀ x i, e x i = eval x (map h (v i)) := by
  let w := fun i => map h (v i)
  have hw (i : σ) : aeval w (w i) = X i := by
    rw [← map_X (f := h) i, ← hv i, map_subst]
  let T := fun (x : σ → K) i => eval x (w i)
  have hi (x : σ → K) : T (T x) = x := by
    funext i
    change eval (fun j => eval x (w j)) (w i) = x i
    rw [← eval_subst, hw, eval_X]
  exact ⟨⟨T, T, hi, hi⟩, fun _ _ => rfl⟩

theorem swap_count {X K : Type} [Fintype X] [Field K] [Fintype K] [DecidableEq K]
    (s : X → K) (e : X × K ≃ X × K) (he : ∀ p, s (e p).1 = p.2) :
    Fintype.card X = Fintype.card {x // s x = 0} * Fintype.card K := by
  let S := {x // s x = 0}
  let u (z : S × K) : X × K := (z.1.1, z.2)
  have hz (z : S × K) : (e.symm (u z)).2 = 0 := by
    rw [← he, e.apply_symm_apply]
    exact z.1.2
  let d : X ≃ S × K :=
    { toFun := fun x => (⟨(e (x,0)).1, he (x,0)⟩, (e (x,0)).2)
      invFun := fun z => (e.symm (u z)).1
      left_inv := fun x => by
        change (e.symm (e (x,0))).1 = x
        rw [e.symm_apply_apply]
      right_inv := fun z => by
        have hpair : ((e.symm (u z)).1, (0 : K)) = e.symm (u z) :=
          Prod.ext rfl (hz z).symm
        have hh := (congrArg e hpair).trans (e.apply_symm_apply (u z))
        exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (congrArg Prod.snd hh) }
  simpa only [Fintype.card_prod] using Fintype.card_congr d

#find RingHom.FiniteType _ → RingHom.IsIntegral _
#find RingHom.FiniteType _ → RingHom.Finite _
#find RingHom.IsIntegral ((Ideal.Quotient.mk _).comp _)
#find RingHom.Finite ((Ideal.Quotient.mk _).comp _)
#find RingHom.FiniteType _ → (RingHom.ker _).IsMaximal
#find ¬ IsField ℤ
#find (⊥ : Ideal _).IsMaximal ↔ _
#find Module.Finite _ _ → Finite _
#check Module.Finite.of_restrictScalars_finite
#check RingHom.finiteType_algebraMap
#check IsPrincipalIdealRing.principal

example (K : Type) [Field K] [Algebra.FiniteType ℤ K] : Module.Finite ℤ K := by
  have hf : (algebraMap ℤ K).FiniteType := by exact?
  first
  | exact?
  | have hi : (algebraMap ℤ K).IsIntegral := by exact?
    exact?

end TorusSpread
```
