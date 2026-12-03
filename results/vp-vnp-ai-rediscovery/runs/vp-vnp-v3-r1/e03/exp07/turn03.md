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
  induction p using MvPolynomial.induction_on with
  | C a => simp [packVerifier, plugBits]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v ih =>
    cases v with
    | inl v => simp [map_mul, Polynomial.eval_mul, ih, packVerifier, plugBits]
    | inr i =>
      simp only [map_mul, Polynomial.eval_mul, ih]
      congr 1
      simp [packVerifier, plugBits, Polynomial.eval_map, Polynomial.eval₂_at_apply, h,
        apply_ite]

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
  conv_lhs => rw [← b.sum_repr t]
  simp [Finset.mul_sum, mul_smul_comm, b.trace_traceDual_mul, Module.Basis.equivFun_apply]

theorem pack_sum_verifier {K V : Type} [Field K] [Fintype K] {r : ℕ}
    (ι : ZMod 2 →+* K) (c : Fin r → Polynomial K) (E : K ≃ (Fin r → Bool))
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2))
    (h : ∀ t i, (c i).eval t = if E t i then 1 else 0) :
    MvPolynomial.map ι (∑ e, plugBits e p) =
      ∑ t : K, (packVerifier ι c p).eval (MvPolynomial.C t) := by
  classical
  rw [map_sum, ← E.sum_comp (fun e => MvPolynomial.map ι (plugBits e p))]
  exact Finset.sum_congr rfl fun t _ => (pack_eval_verifier ι c p t (E t) (h t)).symm

#find Algebra.trace _ _ _ = ∑ _, _
#find algebraMap _ _ (Algebra.trace _ _ _) = ∑ _, _
#find _ = ∑ _ ∈ Finset.range _, _ ^ (_ ^ _)
#check FiniteField.frobeniusAlgEquiv_apply
#check Polynomial.eval_map
#check Polynomial.eval_comp
#check Module.Basis.equivFun_apply
```
