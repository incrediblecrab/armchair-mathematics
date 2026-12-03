```lean
noncomputable def packVerifier {k K V I : Type} [Field k] [Field K]
    (ι : k →+* K) (c : I → Polynomial K) :
    MvPolynomial (V ⊕ I) k →+* Polynomial (MvPolynomial V K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C.comp ι))
    (Sum.elim (fun v => Polynomial.C (MvPolynomial.X v))
      (fun i => (c i).map MvPolynomial.C))

theorem pack_eval_verifier {K V : Type} [Field K] {r : ℕ}
    (ι : ZMod 2 →+* K) (c : Fin r → Polynomial K)
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (t : K) (e : Fin r → Bool)
    (h : ∀ i, (c i).eval t = if e i then 1 else 0) :
    (packVerifier ι c p).eval (MvPolynomial.C t) = MvPolynomial.map ι (plugBits e p) := by
  have hx (v : V ⊕ Fin r) :
      (packVerifier ι c (X v)).eval (MvPolynomial.C t) =
        MvPolynomial.map ι (plugBits e (X v)) := by
    cases v with
    | inl v => simp [packVerifier, plugBits]
    | inr i =>
      cases hb : e i <;>
        simp [packVerifier, plugBits, Polynomial.eval_map, Polynomial.eval₂_at_apply, h, hb]
  induction p using MvPolynomial.induction_on with
  | C a => simp [packVerifier, plugBits]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, Polynomial.eval_mul]
    exact congrArg₂ (· * ·) ih (hx v)

def packBoolEquiv : Bool ≃ ZMod 2 where
  toFun := fun b => if b then 1 else 0
  invFun := fun z => decide (z = 1)
  left_inv := by decide
  right_inv := by decide

noncomputable def packBitIndex {K : Type} [Field K] [Algebra (ZMod 2) K] {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) K) : K ≃ (Fin r → Bool) :=
  b.equivFun.toEquiv.trans (Equiv.piCongrRight fun _ => packBoolEquiv.symm)

theorem pack_bit_coord {K : Type} [Field K] [Algebra (ZMod 2) K] {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) K) (t : K) (i : Fin r) :
    b.equivFun t i = if packBitIndex b t i then 1 else 0 :=
  (packBoolEquiv.apply_symm_apply (b.equivFun t i)).symm

theorem pack_trace_coord {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] [Algebra.IsSeparable (ZMod 2) K] {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) K) (t : K) (i : Fin r) :
    Algebra.trace (ZMod 2) K (b.traceDual i * t) = b.equivFun t i := by
  calc
    _ = Algebra.trace (ZMod 2) K (b.traceDual i * ∑ j, b.repr t j • b j) :=
      congrArg (fun u => Algebra.trace (ZMod 2) K (b.traceDual i * u)) (b.sum_repr t).symm
    _ = _ := by
      rw [Finset.mul_sum, map_sum]
      simp [mul_smul_comm, b.trace_traceDual_mul, smul_ite, Module.Basis.equivFun_apply]

theorem pack_sum_verifier {K V : Type} [Field K] [Fintype K] {r : ℕ}
    (ι : ZMod 2 →+* K) (c : Fin r → Polynomial K) (E : K ≃ (Fin r → Bool))
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2))
    (h : ∀ t i, (c i).eval t = if E t i then 1 else 0) :
    MvPolynomial.map ι (∑ e, plugBits e p) =
      ∑ t : K, (packVerifier ι c p).eval (MvPolynomial.C t) := by
  classical
  rw [map_sum, ← E.sum_comp (fun e => MvPolynomial.map ι (plugBits e p))]
  exact Finset.sum_congr rfl fun t _ => (pack_eval_verifier ι c p t (E t) (h t)).symm

#check Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
#check Polynomial.eq_zero_of_forall_eval_zero_of_natDegree_lt_card
#check Polynomial.eq_zero_of_natDegree_lt_card_of_isRoot
#check Polynomial.card_roots
#check Polynomial.mem_roots
#check Multiset.toFinset_card_le
#check Polynomial.natDegree_sum_le_of_forall_le
#check Polynomial.natDegree_sum_le
#check Polynomial.degree_sum_lt
#check Polynomial.coeff_monomial
#check Polynomial.eval_monomial
#check sum_pow_char_pow
#check Finset.sum_pow_char_pow
#check add_pow_char_pow
#check Finite.injective_iff_surjective
#check LinearMap.injective_iff_map_eq_zero
#check Fintype.bijective_iff_injective_and_card
#check pow_right_strictMono₀
#check Algebra.smul_def
#check CharTwo.neg_eq
#check ZMod.castHom
#check AlgHom.linearIndependent
#check Algebra.trace_eq_sum_automorphisms'
#check Algebra.trace_eq_sum_embeddings_gen
#check Algebra.trace_eq_sum_automorphisms_of_isGalois
#check Algebra.trace_apply
```
