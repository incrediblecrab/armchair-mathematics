```lean
noncomputable def packLinPoly {K : Type} [Field K] {r : ℕ} (a : Fin r → K) :
    Polynomial K :=
  ∑ j, Polynomial.monomial (2 ^ j.val) (a j)

noncomputable def packLinear {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {r : ℕ} (a : Fin r → K) : K →ₗ[ZMod 2] K where
  toFun := fun t => ∑ j, a j * t ^ (2 ^ j.val)
  map_add' := by
    intro x y
    simp [add_pow_char_pow, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro z t
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) z with rfl | rfl <;> simp

theorem packLinPoly_eval {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {r : ℕ} (a : Fin r → K) (t : K) :
    (packLinPoly a).eval t = packLinear a t := by
  simp [packLinPoly, Polynomial.eval_monomial, Polynomial.eval_finset_sum, packLinear]

theorem packLinPoly_degree {K : Type} [Field K] {r : ℕ} (a : Fin r → K) :
    (packLinPoly a).natDegree ≤ 2 ^ r - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  have h : (2 : ℕ) ^ j.val < 2 ^ r := pow_right_strictMono₀ (by decide : 1 < (2 : ℕ)) j.isLt
  exact Polynomial.natDegree_monomial_le.trans (by omega)

theorem packLinPoly_coeff {K : Type} [Field K] {r : ℕ} (a : Fin r → K) (i : Fin r) :
    (packLinPoly a).coeff (2 ^ i.val) = a i := by
  classical
  simp only [packLinPoly, Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_monomial]
  · intro j _ hji
    have h : (2 : ℕ) ^ j.val ≠ 2 ^ i.val := fun he =>
      hji (Fin.ext ((pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective he))
    simp [Polynomial.coeff_monomial, Finsupp.single_apply, h, Ne.symm h]
  · simp

theorem packLinear_surj {K : Type} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
    {r : ℕ} (b : Module.Basis (Fin r) (ZMod 2) K) (f : K →ₗ[ZMod 2] K) :
    ∃ a : Fin r → K, packLinear a = f := by
  classical
  have hc : Fintype.card K = 2 ^ r := by simpa using Module.card_fintype b
  let φ : (Fin r → K) → (Fin r → K) := fun a i => packLinear a (b i)
  have hi : Function.Injective φ := by
    intro a d had
    have hl : packLinear a = packLinear d := b.ext (fun j => congrFun had j)
    have hzero : packLinPoly a - packLinPoly d = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := id) Function.injective_id
      · intro t
        simp only [Polynomial.eval_sub, packLinPoly_eval, hl, sub_self]
      · rw [hc]
        have h1 := packLinPoly_degree a
        have h2 := packLinPoly_degree d
        have h3 := Polynomial.natDegree_sub_le (packLinPoly a) (packLinPoly d)
        have h4 : 0 < (2 : ℕ) ^ r := pow_pos (by decide) _
        omega
    funext j
    simpa only [packLinPoly_coeff] using
      congrArg (fun p : Polynomial K => p.coeff (2 ^ j.val)) (sub_eq_zero.mp hzero)
  obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp hi (fun j => f (b j))
  exact ⟨a, b.ext (fun j => congrFun ha j)⟩

theorem pack_coordinate_polynomials {K : Type} [Field K] [Fintype K] [CharP K 2]
    [Algebra (ZMod 2) K] {r : ℕ} (b : Module.Basis (Fin r) (ZMod 2) K) :
    ∃ a : Fin r → Fin r → K, ∀ t i,
      (packLinPoly (a i)).eval t = algebraMap (ZMod 2) K (b.equivFun t i) := by
  classical
  choose a ha using fun i => packLinear_surj b ((Algebra.linearMap (ZMod 2) K).comp (b.coord i))
  refine ⟨a, fun t i => ?_⟩
  rw [packLinPoly_eval, ha]
  rfl
```
