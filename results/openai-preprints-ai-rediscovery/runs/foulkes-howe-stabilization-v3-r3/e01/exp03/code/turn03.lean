import Mathlib

universe u

namespace Problem

noncomputable def symMonomialRaw (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymmetricAlgebra ℂ V :=
  ∏ i : Fin n, SymmetricAlgebra.ι ℂ V (v i)

noncomputable def symPowSubmodule (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (SymmetricAlgebra ℂ V) :=
  Submodule.span ℂ (Set.range (symMonomialRaw n V))

abbrev SymPow (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :=
  ↥(symPowSubmodule n V)

noncomputable def symMonomial (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymPow n V :=
  ⟨symMonomialRaw n V v, Submodule.subset_span (Set.mem_range_self v)⟩

noncomputable def canonicalFormula (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin b → Fin a → V) : SymPow a (SymPow b V) := by
  classical
  exact
    ((a.factorial : ℂ) ^ b)⁻¹ •
      ∑ σ : Fin b → Equiv.Perm (Fin a),
        symMonomial a (SymPow b V)
          (fun i => symMonomial b V (fun j => v j ((σ j) i)))

def IsCanonicalMap (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) : Prop :=
  ∀ v : Fin b → Fin a → V,
    μ (symMonomial b (SymPow a V) (fun j => symMonomial a V (v j))) =
      canonicalFormula a b V v

def P : Prop :=
  ∃ k : ℕ, ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a b : ℕ),
    2 ≤ a → a ^ k + k ≤ b →
      ∃ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
        IsCanonicalMap a b V μ ∧ Function.Surjective μ ∧
          ∀ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
            IsCanonicalMap a b V ν → ν = μ


private abbrev RPR (a : ℕ) := MvPolynomial (Fin a × Fin a) ℂ

private noncomputable def rpL {a : ℕ} (i : Fin a) : (Fin a → ℂ) →ₗ[ℂ] RPR a where
  toFun w := ∑ t, MvPolynomial.C (w t) * MvPolynomial.X (i, t)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [MvPolynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc]

private noncomputable def rpT {a m : ℕ} (v : Fin a → Fin m → Fin a → ℂ) : RPR a :=
  ∑ σ : Equiv.Perm (Fin a), ∏ i, ∏ j, rpL i (v (σ i) j)

private def rpW {a D : ℕ} (s : Fin D) (t : Fin a) : ℂ := (s.val : ℂ) ^ t.val

private theorem rp_frame {a D : ℕ} (B : Finset (Fin D)) (h : a ≤ B.card)
    (S : Submodule ℂ (Fin a → ℂ)) (hS : ∀ s ∈ B, rpW s ∈ S)
    (y : Fin a → ℂ) : y ∈ S := by
  classical
  obtain ⟨b, hb, hcard⟩ := Finset.exists_subset_card_eq h
  let e : Fin a ≃ ↥b := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let x : Fin a → ℂ := fun i => ((e i).val.val : ℂ)
  have hx : Function.Injective x := by
    intro i j hij
    change ((e i).val.val : ℂ) = ((e j).val.val : ℂ) at hij
    apply e.injective
    apply Subtype.ext
    apply Fin.ext
    exact_mod_cast hij
  have hd : IsUnit (Matrix.vandermonde x).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  have hunit : IsUnit (Matrix.vandermonde x) := by
    first
    | exact (Matrix.isUnit_iff_isUnit_det _).mpr hd
    | exact?
  obtain ⟨c, hc⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr hunit) y
  have hy : y = ∑ i, c i • (rpW (a := a) (e i).val) := by
    rw [← hc]
    ext t
    simp [Matrix.vecMul, dotProduct, rpW, x, Matrix.vandermonde, Finset.sum_apply]
  rw [hy]
  exact S.sum_mem fun i _ => S.smul_mem _ (hS _ (hb (e i).property))

private theorem rp_slot {a m : ℕ} (v : Fin a → Fin m → Fin a → ℂ) (p : Fin a) (k : Fin m) :
    ∃ F : (Fin a → ℂ) →ₗ[ℂ] RPR a, ∀ y,
      F y = rpT (Function.update v p (Function.update (v p) k y)) := by
  classical
  let K (σ : Equiv.Perm (Fin a)) : RPR a :=
    (∏ j ∈ Finset.univ.erase k, rpL (σ.symm p) (v p j)) *
    ∏ i ∈ Finset.univ.erase (σ.symm p), ∏ j, rpL i (v (σ i) j)
  let F : (Fin a → ℂ) →ₗ[ℂ] RPR a :=
    { toFun := fun y => ∑ σ : Equiv.Perm (Fin a), rpL (σ.symm p) y * K σ
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp [MvPolynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc] }
  refine ⟨F, fun y => ?_⟩
  change (∑ σ : Equiv.Perm (Fin a), rpL (σ.symm p) y * K σ) = _
  unfold rpT
  apply Finset.sum_congr rfl
  intro σ _
  symm
  let v' := Function.update v p (Function.update (v p) k y)
  change (∏ i, ∏ j, rpL i (v' (σ i) j)) = _
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∏ j, rpL i (v' (σ i) j))
    (Finset.mem_univ (σ.symm p))]
  have hrest : (∏ i ∈ Finset.univ.erase (σ.symm p), ∏ j, rpL i (v' (σ i) j)) =
      ∏ i ∈ Finset.univ.erase (σ.symm p), ∏ j, rpL i (v (σ i) j) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hn : σ i ≠ p := fun h =>
      (Finset.mem_erase.mp hi).1 (σ.injective (by simpa using h))
    simp [v', Function.update_of_ne hn]
  rw [hrest]
  simp only [Equiv.apply_symm_apply, v', Function.update_self]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => rpL (σ.symm p) (Function.update (v p) k y j)) (Finset.mem_univ k)]
  simp only [Function.update_self]
  have hrest' : (∏ j ∈ Finset.univ.erase k, rpL (σ.symm p) (Function.update (v p) k y j)) =
      ∏ j ∈ Finset.univ.erase k, rpL (σ.symm p) (v p j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest']
  simp [K, mul_assoc]

private theorem rp_common {a : ℕ} (ha : 2 ≤ a) (B : Fin a → Finset (Fin (a ^ 2)))
    (h : ∀ r, (B r).card < a) : ∃ s, ∀ r, s ∉ B r := by
  classical
  by_contra! hall
  have H : Finset.univ.biUnion B = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro s
    obtain ⟨r, hr⟩ := hall s
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hr⟩
  have hcard : (Finset.univ.biUnion B).card ≤ a * (a - 1) := calc
    _ ≤ ∑ r, (B r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin a, (a - 1) := Finset.sum_le_sum (fun r _ => by have := h r; omega)
    _ = _ := by simp
  have hbad : a * a ≤ a * (a - 1) := by simpa [H, pow_two] using hcard
  exact (Nat.not_lt_of_ge hbad) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

private theorem rp_factor {a m : ℕ} (v : Fin a → Fin (m+1) → Fin a → ℂ)
    (w : Fin a → ℂ) (pos : Fin a → Fin (m+1)) (hw : ∀ r, v r (pos r) = w) :
    rpT v = (∏ i, rpL i w) * rpT (fun r j => v r ((pos r).succAbove j)) := by
  classical
  unfold rpT
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [hw] using Fin.prod_univ_succAbove (fun j => rpL i (v (σ i) j)) (pos (σ i))

private theorem rp_expand {a m : ℕ} (ha : 2 ≤ a) (hm : a ^ 2 ≤ m)
    (S : Submodule ℂ (RPR a))
    (hbase : ∀ (v : Fin a → Fin (m+1) → Fin a → ℂ) (s : Fin (a^2)),
      (∀ r, ∃ j, v r j = rpW s) → rpT v ∈ S)
    (v : Fin a → Fin (m+1) → Fin a → ℂ) : rpT v ∈ S := by
  classical
  have aux (U : Finset (Fin a × Fin (a ^ 2))) :
      ∀ v : Fin a → Fin (m+1) → Fin a → ℂ,
        (∀ r s, (r,s) ∉ U → ∃ j, v r j = rpW s) → rpT v ∈ S := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      intro v hv
      let B (r : Fin a) := Finset.univ.filter (fun s : Fin (a^2) => (r,s) ∈ U)
      by_cases hex : ∃ p, a ≤ (B p).card
      · obtain ⟨p, hp⟩ := hex
        let pick (s : Fin (a^2)) : Fin (m+1) := Classical.epsilon (fun j => v p j = rpW s)
        have hpick (t : Fin (a^2)) (ht : (p,t) ∉ U) : v p (pick t) = rpW t :=
          Classical.epsilon_spec (hv p t ht)
        have hns : ¬ Function.Surjective pick := by
          intro hs
          have hh := Fintype.card_le_of_surjective pick hs
          simp only [Fintype.card_fin] at hh
          omega
        unfold Function.Surjective at hns
        push_neg at hns
        obtain ⟨k, hk⟩ := hns
        obtain ⟨F, hF⟩ := rp_slot v p k
        have hgoal : v p k ∈ S.comap F := by
          apply rp_frame (B p) hp
          intro s hs
          change F (rpW s) ∈ S
          rw [hF]
          have hps : (p,s) ∈ U := (Finset.mem_filter.mp hs).2
          apply ih (U.erase (p,s)) (Finset.erase_ssubset hps)
          intro r t ht
          by_cases hr : r = p
          · subst r
            by_cases ht' : t = s
            · subst t
              exact ⟨k, by simp⟩
            · have old : (p,t) ∉ U := fun h => ht (Finset.mem_erase.mpr ⟨by simp [ht'], h⟩)
              exact ⟨pick t, by simp [Function.update_of_ne (hk t), hpick t old]⟩
          · have old : (r,t) ∉ U := fun h => ht (Finset.mem_erase.mpr ⟨by simp [hr], h⟩)
            simpa [Function.update_of_ne hr] using hv r t old
        change F (v p k) ∈ S at hgoal
        simpa [hF] using hgoal
      · push_neg at hex
        obtain ⟨s, hs⟩ := rp_common ha B hex
        apply hbase v s
        intro r
        apply hv r s
        simpa [B] using hs r
  apply aux Finset.univ v
  simp

theorem exists_row_peeling_frame (a : ℕ) (ha : 2 ≤ a) :
    let L (i : Fin a) (w : Fin a → ℂ) : MvPolynomial (Fin a × Fin a) ℂ :=
      ∑ t : Fin a, MvPolynomial.C (w t) * MvPolynomial.X (i, t)
    let N (w : Fin a → ℂ) := ∏ i : Fin a, L i w
    let T (m : ℕ) (v : Fin a → Fin m → Fin a → ℂ) :=
      ∑ σ : Equiv.Perm (Fin a), ∏ i : Fin a, ∏ j : Fin m, L i (v (σ i) j)
    ∃ w : Fin (a ^ 2) → Fin a → ℂ, ∀ (m : ℕ), a ^ 2 ≤ m →
      ∀ v : Fin a → Fin (m + 1) → Fin a → ℂ,
        T (m + 1) v ∈ Submodule.span ℂ (Set.range (fun q :
          Fin (a ^ 2) × (Fin a → Fin m → Fin a → ℂ) =>
          N (w q.1) * T m q.2)) := by
  classical
  refine ⟨rpW, ?_⟩
  intro m hm v
  let S := Submodule.span ℂ (Set.range (fun q :
    Fin (a^2) × (Fin a → Fin m → Fin a → ℂ) =>
      (∏ i, rpL i (rpW q.1)) * rpT q.2))
  change rpT v ∈ S
  apply rp_expand ha hm S _ v
  intro z s h
  choose pos hpos using h
  rw [rp_factor z (rpW s) pos hpos]
  exact Submodule.subset_span ⟨(s, fun r j => z r ((pos r).succAbove j)), rfl⟩



end Problem
