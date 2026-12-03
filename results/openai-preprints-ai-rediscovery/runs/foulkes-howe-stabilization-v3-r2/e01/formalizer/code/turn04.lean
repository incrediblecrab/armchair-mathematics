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


-- from e01/library/l00
private theorem assembly_budget (a : ℕ) (ha : 2 ≤ a) :
    (a - 1)^2 + (a * (a - 1) + 1) * ((a - 1) * (a - 1)^2) ≤ a^5 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = n + 2 := ⟨a - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega]
  ring_nf
  omega

private theorem assembly_fiber {b d q : ℕ} (S : Finset (Fin b))
    (f : Fin b → Fin (d + 1)) (h : S.card + (d + 1) * q ≤ b) :
    ∃ t : Fin (d + 1), q ≤ ((Finset.univ \ S).filter (fun j => f j = t)).card := by
  classical
  let T := Finset.univ \ S
  have hT : T.card = b - S.card := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have hle : (d + 1) * q ≤ T.card := by
    rw [hT]
    omega
  have hsum : (∑ t : Fin (d + 1), (T.filter (fun j => f j = t)).card) = T.card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  by_contra! hsmall
  apply (Nat.not_lt_of_ge hle)
  calc
    T.card = ∑ t : Fin (d + 1), (T.filter (fun j => f j = t)).card := hsum.symm
    _ < ∑ _t : Fin (d + 1), q :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hsmall t)
    _ = (d + 1) * q := by simp

theorem answer_P_of_blueprint
    (canonical_exists_unique : ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V], ∃! μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
        IsCanonicalMap a b V μ)
    (row_powers_span : ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V],
      Submodule.span ℂ (Set.range (fun y : Fin a → V =>
        symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)))) = ⊤)
    (bounded_core_span : ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V],
      2 ≤ a → ∀ y : Fin a → V, ∃ L : Fin (a * (a - 1) + 1) → V,
        symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)) ∈
          Submodule.span ℂ {z : SymPow a (SymPow b V) |
            ∃ (w : Fin a → Fin b → V) (S : Finset (Fin b)),
              z = symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) ∧
              S.card ≤ (a - 1)^2 ∧
              ∀ j : Fin b, j ∉ S →
                ∃ t : Fin (a * (a - 1) + 1), ∀ i : Fin a, w i j = L t})
    (shared_columns_mem_range : ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V], 2 ≤ a →
      ∀ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ →
      ∀ (w : Fin a → Fin b → V) (S C : Finset (Fin b)) (x : V), Disjoint S C →
        (∀ j : Fin b, j ∉ S → ∀ i i' : Fin a, w i j = w i' j) →
        (∀ j ∈ C, ∀ i : Fin a, w i j = x) → (a - 1) * S.card ≤ C.card →
        symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) ∈ LinearMap.range μ) :
    P.{u} := by
  classical
  refine ⟨5, ?_⟩
  intro V _ _ _ a b ha hb
  obtain ⟨μ, hμ, hUnique⟩ := canonical_exists_unique a b V
  refine ⟨μ, hμ, ?_, hUnique⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← row_powers_span a b V]
  apply Submodule.span_le.mpr
  rintro _ ⟨y, rfl⟩
  obtain ⟨L, hL⟩ := bounded_core_span a b V ha y
  refine (Submodule.span_le.mpr ?_) hL
  rintro _ ⟨w, S, rfl, hS, hPalette⟩
  let f : Fin b → Fin (a * (a - 1) + 1) := fun j =>
    if hj : j ∉ S then Classical.choose (hPalette j hj) else 0
  have hf (j : Fin b) (hj : j ∉ S) (i : Fin a) : w i j = L (f j) := by
    simpa only [f, dif_pos hj] using Classical.choose_spec (hPalette j hj) i
  have hbudget : S.card + (a * (a - 1) + 1) * ((a - 1) * (a - 1)^2) ≤ b :=
    (Nat.add_le_add_right hS _).trans ((assembly_budget a ha).trans (by omega))
  obtain ⟨t, ht⟩ := assembly_fiber S f hbudget
  refine shared_columns_mem_range a b V ha μ hμ w S
    ((Finset.univ \ S).filter (fun j => f j = t)) (L t) ?_ ?_ ?_
    ((Nat.mul_le_mul_left _ hS).trans ht)
  · apply Finset.disjoint_left.mpr
    intro j hj hC
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hC).1).2 hj
  · intro j hj i i'
    exact (hf j hj i).trans (hf j hj i').symm
  · intro j hj i
    obtain ⟨hj₀, hjt⟩ := Finset.mem_filter.mp hj
    simpa only [hjt] using hf j (Finset.mem_sdiff.mp hj₀).2 i

-- from e01/library/l01
private theorem raw_powers_force_products (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (P₀ : Submodule ℂ (SymmetricAlgebra ℂ V))
    (hp : ∀ y : V, symMonomialRaw n V (fun _ => y) ∈ P₀)
    (v : Fin n → V) : symMonomialRaw n V v ∈ P₀ := by
  classical
  let supp (f : Fin n → Fin n) := Finset.univ.image f
  let term (f : Fin n → Fin n) := symMonomialRaw n V (fun i => v (f i))
  let H (T : Finset (Fin n)) :=
    ∑ f : Fin n → Fin n, if supp f = T then term f else 0
  have hsupp (f : Fin n → Fin n) (T : Finset (Fin n)) :
      supp f ⊆ T ↔ ∀ i, f i ∈ T := by simp [supp, Finset.image_subset_iff]
  have hcum (T : Finset (Fin n)) :
      ∑ S ∈ T.powerset, H S = symMonomialRaw n V (fun _ => ∑ j ∈ T, v j) := by
    let z (j : Fin n) := if j ∈ T then SymmetricAlgebra.ι ℂ V (v j) else 0
    have hz : SymmetricAlgebra.ι ℂ V (∑ j ∈ T, v j) = ∑ j, z j := by
      rw [map_sum, ← Finset.sum_subset (s₁ := T) (s₂ := Finset.univ) (f := z)
        (Finset.subset_univ _) (by intro j _ hj; simp [z, hj])]
      exact Finset.sum_congr rfl (fun j hj => by simp [z, hj])
    change (∑ S ∈ T.powerset, ∑ f : Fin n → Fin n, if supp f = S then term f else 0) =
      ∏ _i : Fin n, SymmetricAlgebra.ι ℂ V (∑ j ∈ T, v j)
    rw [hz, Fintype.prod_sum (fun (_i j : Fin n) => z j), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : supp f ⊆ T
    · simp [Finset.mem_powerset, h, z, (hsupp f T).mp h, term, symMonomialRaw]
    · obtain ⟨i, hi⟩ : ∃ i, f i ∉ T := by simpa [hsupp] using h
      have hzero : (∏ i, z (f i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z, hi])
      simp [Finset.mem_powerset, h, hzero]
  have hH (T : Finset (Fin n)) : H T ∈ P₀ := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      have hfull : (∑ S ∈ T.powerset, H S) ∈ P₀ := by rw [hcum]; apply hp
      have hrest : (∑ S ∈ T.powerset.erase T, H S) ∈ P₀ := by
        apply P₀.sum_mem
        intro S hS
        obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hS
        exact ih S (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub, hne⟩)
      have heq : H T = (∑ S ∈ T.powerset, H S) - ∑ S ∈ T.powerset.erase T, H S := by
        rw [← Finset.sum_erase_add _ H (show T ∈ T.powerset by simp)]
        abel
      exact heq.symm ▸ P₀.sub_mem hfull hrest
  let F := Finset.univ.filter (fun f : Fin n → Fin n => supp f = Finset.univ)
  have hid : (id : Fin n → Fin n) ∈ F := by simp [F, supp]
  have hc : (F.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨_, hid⟩)
  have ho : H Finset.univ = (F.card : ℂ) • symMonomialRaw n V v := by
    change (∑ f : Fin n → Fin n, if supp f = Finset.univ then term f else 0) = _
    rw [← Finset.sum_filter]
    change (∑ f ∈ F, term f) = _
    calc
      _ = ∑ _f ∈ F, symMonomialRaw n V v := by
        apply Finset.sum_congr rfl
        intro f hf
        have hsur : Function.Surjective f := by
          intro j
          have hj : j ∈ supp f := by rw [(Finset.mem_filter.mp hf).2]; exact Finset.mem_univ j
          obtain ⟨i, _, he⟩ := Finset.mem_image.mp hj
          exact ⟨i, he⟩
        exact (Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsur)).prod_comp
          (fun i => SymmetricAlgebra.ι ℂ V (v i))
      _ = _ := by simp [Algebra.smul_def]
  exact (P₀.smul_mem_iff hc).mp (ho ▸ hH Finset.univ)

private theorem monomials_force_top (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (Q : Submodule ℂ (SymPow n V)) (hq : ∀ v, symMonomial n V v ∈ Q) : Q = ⊤ := by
  have hp : symPowSubmodule n V ≤ Q.map (symPowSubmodule n V).subtype :=
    Submodule.span_le.mpr (by
      rintro _ ⟨v, rfl⟩
      exact ⟨symMonomial n V v, hq v, rfl⟩)
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := hp x.property
  exact (Subtype.ext he : y = x) ▸ hy

private theorem powers_force_top (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (Q : Submodule ℂ (SymPow n V))
    (hq : ∀ y : V, symMonomial n V (fun _ => y) ∈ Q) : Q = ⊤ := by
  apply monomials_force_top
  intro v
  obtain ⟨z, hz, he⟩ := raw_powers_force_products n V (Q.map (symPowSubmodule n V).subtype)
    (fun y => ⟨symMonomial n V (fun _ => y), hq y, rfl⟩) v
  exact (Subtype.ext he : z = symMonomial n V v) ▸ hz

private noncomputable def assembly_monomialML (n : ℕ) (V : Type u)
    [AddCommGroup V] [Module ℂ V] :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymPow n V) :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ V)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ V))).codRestrict (symPowSubmodule n V)
    (fun v => (symMonomial n V v).property)

private theorem assembly_multilinear_mem {n : ℕ} {W U : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (M : MultilinearMap ℂ (fun _ : Fin n => W) U) (s : Set W)
    (hs : Submodule.span ℂ s = ⊤) (Q : Submodule ℂ U)
    (hq : ∀ w : Fin n → W, (∀ i, w i ∈ s) → M w ∈ Q) : ∀ w, M w ∈ Q := by
  classical
  have aux (T : Finset (Fin n)) :
      ∀ w : Fin n → W, (∀ i, i ∉ T → w i ∈ s) → M w ∈ Q := by
    induction T using Finset.induction_on with
    | empty =>
      intro w hw
      exact hq w (fun i => hw i (by simp))
    | @insert j T hj ih =>
      intro w hw
      let g := M.toLinearMap w j
      have hh : Submodule.span ℂ s ≤ Q.comap g := by
        apply Submodule.span_le.mpr
        intro x hx
        change M (Function.update w j x) ∈ Q
        apply ih
        intro i hi
        by_cases hij : i = j
        · subst i
          simpa using hx
        · rw [Function.update_of_ne hij]
          exact hw i (by simp [hij, hi])
      rw [hs] at hh
      have h : M (Function.update w j (w j)) ∈ Q :=
        hh (show w j ∈ (⊤ : Submodule ℂ W) from trivial)
      rwa [Function.update_eq_self] at h
  exact fun w => aux Finset.univ w (by simp)

theorem row_powers_span (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule.span ℂ (Set.range (fun y : Fin a → V =>
      symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)))) = ⊤ := by
  classical
  let s : Set (SymPow b V) := Set.range (fun y : V => symMonomial b V (fun _ => y))
  have hs : Submodule.span ℂ s = ⊤ :=
    powers_force_top b V _ (fun y => Submodule.subset_span ⟨y, rfl⟩)
  refine monomials_force_top a (SymPow b V) _ ?_
  apply assembly_multilinear_mem (assembly_monomialML a (SymPow b V)) s hs _
  intro w hw
  change ∀ i, ∃ y : V, symMonomial b V (fun _ => y) = w i at hw
  choose y hy using hw
  apply Submodule.subset_span
  exact ⟨y, congrArg (symMonomial a (SymPow b V)) (funext hy)⟩

theorem canonical_maps_equal (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (hν : IsCanonicalMap a b V ν) : μ = ν := by
  classical
  let Q := LinearMap.ker (μ - ν)
  have heq : Q = ⊤ := by
    refine monomials_force_top b (SymPow a V) Q ?_
    let s := Set.range (symMonomial a V)
    have hs : Submodule.span ℂ s = ⊤ :=
      monomials_force_top a V _ (fun v => Submodule.subset_span ⟨v, rfl⟩)
    apply assembly_multilinear_mem (assembly_monomialML b (SymPow a V)) s hs Q
    intro w hw
    change ∀ j, ∃ v : Fin a → V, symMonomial a V v = w j at hw
    choose v hv using hw
    change (μ - ν) (symMonomial b (SymPow a V) w) = 0
    rw [← funext hv]
    exact sub_eq_zero.mpr ((hμ v).trans (hν v).symm)
  apply LinearMap.ext
  intro x
  have hx : x ∈ Q := by rw [heq]; trivial
  exact sub_eq_zero.mp (show μ x - ν x = 0 from hx)

-- from e01/library/l02
private theorem re_sep (W : Type*) [AddCommGroup W] [Module ℂ W]
    (x : SymmetricAlgebra ℂ W)
    (h : ∀ g : W →ₗ[ℂ] ℂ, SymmetricAlgebra.lift g x = 0) : x = 0 := by
  classical
  let e := SymmetricAlgebra.equivMvPolynomial (Module.Free.chooseBasis ℂ W)
  apply e.injective
  rw [map_zero]
  apply MvPolynomial.funext
  intro t
  let A := (MvPolynomial.aeval (R := ℂ) t).comp e.toAlgHom
  have H := h (SymmetricAlgebra.lift.symm A)
  rw [Equiv.apply_symm_apply] at H
  simpa [A, MvPolynomial.aeval_eq_eval] using H

private theorem re_finite (b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : FiniteDimensional ℂ (SymPow b V) := by
  classical
  let I := LinearMap.range (SymmetricAlgebra.ι ℂ V)
  have hI : I.FG := I.fg_iff_finiteDimensional.mpr
    (LinearMap.finiteDimensional_range _)
  let : FiniteDimensional ℂ ↥(I ^ b) :=
    (I ^ b).fg_iff_finiteDimensional.mp (hI.pow b)
  apply Submodule.finiteDimensional_of_le (S₂ := I ^ b)
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  have hp (s : Finset (Fin b)) :
      ∏ i ∈ s, SymmetricAlgebra.ι ℂ V (v i) ∈ I ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
      exact Submodule.mul_mem_mul (show SymmetricAlgebra.ι ℂ V (v i) ∈ I from ⟨_, rfl⟩) ih
  simpa [symMonomialRaw] using hp Finset.univ

private noncomputable def re_ev (b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] ℂ) : SymPow b V →ₗ[ℂ] ℂ :=
  (SymmetricAlgebra.lift f).toLinearMap.comp (symPowSubmodule b V).subtype

private theorem re_span (b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    Submodule.span ℂ (Set.range (re_ev b V)) = ⊤ := by
  classical
  let := re_finite b V
  let S := Submodule.span ℂ (Set.range (re_ev b V))
  change S = ⊤
  have h : S.dualCoannihilator = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    apply Subtype.ext
    apply re_sep
    intro f
    have hf : re_ev b V f ∈ S := Submodule.subset_span (Set.mem_range_self f)
    exact (Submodule.mem_dualCoannihilator x).mp hx _ hf
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S), h, Submodule.dualAnnihilator_bot]

private noncomputable def re_deg (a : ℕ) (k : Fin a → Fin a) : Fin a →₀ ℕ :=
  ∑ i, Finsupp.single (k i) 1

private theorem re_deg_iff (a : ℕ) (k : Fin a → Fin a) :
    re_deg a k = re_deg a id ↔ Function.Bijective k := by
  classical
  constructor
  · intro h
    apply Finite.surjective_iff_bijective.mp
    intro j
    by_contra hn
    have hh (i : Fin a) : k i ≠ j := fun hij => hn ⟨i, hij⟩
    have H := DFunLike.congr_fun h j
    simp [re_deg, Finsupp.finsetSum_apply, Finsupp.single_apply, hh] at H
  · intro h
    exact (Equiv.ofBijective k h).sum_comp (fun j => Finsupp.single j (1 : ℕ))

private theorem re_prod_mono (a : ℕ) (s : Finset (Fin a)) (k : Fin a → Fin a)
    (d : Fin a → ℂ) :
    ∏ i ∈ s, (MvPolynomial.monomial (Finsupp.single (k i) 1)) (d i) =
    (MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (k i) 1)) (∏ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.prod_insert hj, Finset.sum_insert hj, ih,
      MvPolynomial.monomial_mul]

private theorem re_coeff (a : ℕ) (c : Fin a → Fin a → ℂ) :
    MvPolynomial.coeff (re_deg a id)
      (∏ i, ∑ j, (MvPolynomial.monomial (Finsupp.single j 1)) (c i j)) =
    ∑ τ : Equiv.Perm (Fin a), ∏ i, c (τ i) i := by
  classical
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  simp_rw [re_prod_mono, MvPolynomial.coeff_monomial]
  change (∑ k : Fin a → Fin a, if re_deg a k = re_deg a id then ∏ i, c i (k i) else 0) = _
  simp_rw [re_deg_iff]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun k hk => (Equiv.ofBijective k (Finset.mem_filter.mp hk).2).symm)
    (fun τ _ => ⇑τ.symm) ?_ ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · intro τ hτ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.symm.bijective⟩
  · intro k hk
    rfl
  · intro τ hτ
    apply Equiv.symm_bijective.1
    ext i
    rfl
  · intro k hk
    let e := Equiv.ofBijective k (Finset.mem_filter.mp hk).2
    change (∏ i, c i (e i)) = ∏ i, c (e.symm i) i
    simpa only [Equiv.symm_apply_apply] using (e.prod_comp (fun j => c (e.symm j) j))

private noncomputable def re_pol (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Fin a → W →ₗ[ℂ] ℂ) : SymmetricAlgebra ℂ W →ₗ[ℂ] ℂ :=
  ((a.factorial : ℂ)⁻¹) •
    (MvPolynomial.lcoeff ℂ (re_deg a id)).comp
      (SymmetricAlgebra.lift (∑ j, (g j).smulRight (MvPolynomial.X j))).toLinearMap

private theorem re_pol_mono (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Fin a → W →ₗ[ℂ] ℂ) (z : Fin a → W) :
    re_pol a W g (symMonomialRaw a W z) =
    (a.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin a), ∏ i, g i (z (τ i)) := by
  classical
  unfold re_pol symMonomialRaw
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_prod, SymmetricAlgebra.lift_ι_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
  congr 1
  convert re_coeff a (fun i j => g j (z i)) using 1
  simp [Algebra.smul_def, MvPolynomial.X, MvPolynomial.C_mul_monomial]

private noncomputable def re_permForm (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (z : Fin a → W) : MultilinearMap ℂ (fun _ : Fin a => W →ₗ[ℂ] ℂ) ℂ :=
  (a.factorial : ℂ)⁻¹ • ∑ τ : Equiv.Perm (Fin a),
    (MultilinearMap.mkPiAlgebra ℂ (Fin a) ℂ).compLinearMap
      (fun i => Module.Dual.eval ℂ W (z (τ i)))

private theorem re_permForm_apply (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (z : Fin a → W) (g : Fin a → W →ₗ[ℂ] ℂ) :
    re_permForm a W z g = re_pol a W g (symMonomialRaw a W z) := by
  classical
  rw [re_pol_mono]
  simp [re_permForm, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]

private theorem re_witness (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (x : SymPow a W) :
    ∃ T : MultilinearMap ℂ (fun _ : Fin a => W →ₗ[ℂ] ℂ) ℂ,
      (∀ g, T g = re_pol a W g x.val) ∧
      (∀ h, T (fun _ => h) = SymmetricAlgebra.lift h x.val) := by
  classical
  rcases x with ⟨x,hx⟩
  change x ∈ Submodule.span ℂ (Set.range (symMonomialRaw a W)) at hx
  change ∃ T : MultilinearMap ℂ (fun _ : Fin a => W →ₗ[ℂ] ℂ) ℂ,
      (∀ g, T g = re_pol a W g x) ∧ (∀ h, T (fun _ => h) = SymmetricAlgebra.lift h x)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z,rfl⟩
    refine ⟨re_permForm a W z, re_permForm_apply a W z, ?_⟩
    intro h
    rw [re_permForm_apply, re_pol_mono]
    have ht (τ : Equiv.Perm (Fin a)) : (∏ i, h (z (τ i))) = ∏ i, h (z i) :=
      Equiv.prod_comp τ (fun j => h (z j))
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, symMonomialRaw, map_prod, SymmetricAlgebra.lift_ι_apply]
    have hn : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
    field_simp
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨Tx,hx,dx⟩ := ix
    obtain ⟨Ty,hy,dy⟩ := iy
    exact ⟨Tx + Ty, fun g => by simp [hx, hy], fun h => by simp [dx, dy]⟩
  | smul r x _ ix =>
    obtain ⟨T,ht,dt⟩ := ix
    exact ⟨r • T, fun g => by simp [ht], fun h => by simp [dt]⟩

private noncomputable def re_E (a b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    SymPow a (SymPow b V) →ₗ[ℂ] ((Fin a → (V →ₗ[ℂ] ℂ)) → ℂ) :=
  LinearMap.pi (fun f => (re_pol a (SymPow b V) (fun i => re_ev b V (f i))).comp
    (symPowSubmodule a (SymPow b V)).subtype)

theorem row_evaluation (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ E : SymPow a (SymPow b V) →ₗ[ℂ] ((Fin a → (V →ₗ[ℂ] ℂ)) → ℂ),
      Function.Injective E ∧
      ∀ (w : Fin a → Fin b → V) (f : Fin a → (V →ₗ[ℂ] ℂ)),
        E (symMonomial a (SymPow b V) (fun i => symMonomial b V (w i))) f =
          (a.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin a),
            ∏ i : Fin a, ∏ j : Fin b, f i (w (τ i) j) := by
  classical
  refine ⟨re_E a b V, ?_, ?_⟩
  · intro x y he
    have hz : re_E a b V (x-y) = 0 := by rw [map_sub, he, sub_self]
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply re_sep
    obtain ⟨T,hm,hd⟩ := re_witness a (SymPow b V) (x-y)
    intro l
    rw [← hd]
    suffices h : T = 0 by simp [h]
    apply MultilinearMap.ext_of_span_eq_top (g := fun {_} => re_ev b V) (fun _ => re_span b V)
    intro f
    rw [hm]
    exact congrFun hz f
  · intro w f
    change re_pol a (SymPow b V) (fun i => re_ev b V (f i))
      (symMonomialRaw a (SymPow b V) (fun i => symMonomial b V (w i))) = _
    rw [re_pol_mono]
    simp [re_ev, symMonomial, symMonomialRaw, SymmetricAlgebra.lift_ι_apply]

private noncomputable def bcPalette {a : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (y : Fin a → V) {D : ℕ} (t : Fin D) : V :=
  ∑ i, ((t.val : ℂ) ^ i.val) • y i

private theorem bcPalette_span {a D : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (y : Fin a → V) (T : Finset (Fin D)) (h : a ≤ T.card) :
    Submodule.span ℂ (Set.range y) ≤ Submodule.span ℂ (bcPalette y '' (T : Set (Fin D))) := by
  classical
  obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq h
  let e := (Fintype.equivFinOfCardEq (α := ↥S) (by simpa using hS : Fintype.card ↥S = a)).symm
  let v (i : Fin a) : ℂ := ((e i).val.val : ℂ)
  have hv : Function.Injective v := by
    intro i j hij
    change (((e i).val.val : ℕ) : ℂ) = (((e j).val.val : ℕ) : ℂ) at hij
    exact e.injective (Subtype.ext (Fin.ext (Nat.cast_injective hij)))
  let M := Matrix.vandermonde v
  have hd : M.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun he => (Finset.mem_Ioi.mp hj).ne' (hv he))
  have hm := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hd)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have heq : ∑ j, (M⁻¹ i j) • bcPalette y (e j).val = y i := by
    simp only [bcPalette, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    change (∑ k, ((M⁻¹ * M) i k) • y k) = y i
    simp [hm, Matrix.one_apply]
  rw [← heq]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨_, hST (e j).property, rfl⟩

private noncomputable def bcRepr {a b D : ℕ} {V : Type u} (L : Fin D → V)
    (R : Finset (Fin b)) (w : Fin a → Fin b → V) (i : Fin a) : Finset (Fin D) := by
  classical
  exact Finset.univ.filter fun t => ∃ j ∈ R, w i j = L t

private theorem bcRepr_mem {a b D : ℕ} {V : Type u} (L : Fin D → V)
    (R : Finset (Fin b)) (w : Fin a → Fin b → V) (i : Fin a) (t : Fin D) :
    t ∈ bcRepr L R w i ↔ ∃ j ∈ R, w i j = L t := by classical simp [bcRepr]

private theorem bcCommonOrMiss {a : ℕ} (D := a * (a - 1) + 1)
    (hD : D = a * (a - 1) + 1) (A : Fin a → Finset (Fin D)) :
    (∃ t, ∀ i, t ∈ A i) ∨ ∃ i, a ≤ (Finset.univ \ A i).card := by
  classical
  by_contra! h
  have H : Finset.univ = Finset.univ.biUnion (fun i => Finset.univ \ A i) := by
    apply Finset.ext
    intro t
    obtain ⟨i, hi⟩ := h.1 t
    simp [Finset.mem_biUnion, show ∃ i, t ∉ A i from ⟨i,hi⟩]
  have hle : (Finset.univ : Finset (Fin D)).card ≤ a * (a-1) := calc
    _ = _ := congrArg Finset.card H
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin a, (a-1) := Finset.sum_le_sum fun i _ => by have := h.2 i; omega
    _ = _ := by simp
  simp at hle
  omega

private def bcChange {a b : ℕ} {V : Type u} (w : Fin a → Fin b → V)
    (i : Fin a) (j : Fin b) (x : V) :=
  Function.update w i (Function.update (w i) j x)

private theorem bcChange_span {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (Q : Submodule ℂ (SymPow a (SymPow b V))) (w : Fin a → Fin b → V)
    (i : Fin a) (j : Fin b) (s : Set V) (hx : w i j ∈ Submodule.span ℂ s)
    (hs : ∀ x ∈ s, symMonomial a (SymPow b V)
      (fun r => symMonomial b V (bcChange w i j x r)) ∈ Q) :
    symMonomial a (SymPow b V) (fun r => symMonomial b V (w r)) ∈ Q := by
  classical
  let g := ((assembly_monomialML a (SymPow b V)).toLinearMap
    (fun r => symMonomial b V (w r)) i).comp ((assembly_monomialML b V).toLinearMap (w i) j)
  have hg (x : V) : g x = symMonomial a (SymPow b V)
      (fun r => symMonomial b V (bcChange w i j x r)) := by
    change symMonomial a _ (Function.update _ i (symMonomial b V (Function.update (w i) j x))) = _
    congr 1
    funext r
    by_cases hr : r = i
    · subst r; simp [bcChange]
    · simp [bcChange, Function.update_of_ne hr]
  have hle : Submodule.span ℂ s ≤ Q.comap g :=
    Submodule.span_le.mpr (fun x hx' => show g x ∈ Q by rw [hg]; exact hs x hx')
  have H : g (w i j) ∈ Q := hle hx
  simpa only [hg, bcChange, Function.update_eq_self] using H

private theorem bcRoom {a b D : ℕ} {V : Type u} (L : Fin D → V)
    (R : Finset (Fin b)) (w : Fin a → Fin b → V) (i : Fin a)
    (h : (bcRepr L R w i).card < R.card) :
    ∃ j ∈ R, ∀ x : V, bcRepr L R w i ⊆ bcRepr L R (bcChange w i j x) i := by
  classical
  let A := bcRepr L R w i
  have hA (t : ↥A) := (bcRepr_mem L R w i t.val).mp t.property
  choose r hr he using hA
  let Z := Finset.univ.image r
  have hz : Z.card ≤ A.card := by simpa [Z] using Finset.card_image_le (s := Finset.univ) (f := r)
  have hn : ¬ R ⊆ Z := fun hs => (Nat.not_lt_of_ge ((Finset.card_le_card hs).trans hz)) h
  obtain ⟨j,hj,hjZ⟩ := Finset.not_subset.mp hn
  refine ⟨j,hj,fun x t ht => ?_⟩
  let t' : ↥A := ⟨t, ht⟩
  have hne : r t' ≠ j := fun hh => hjZ (Finset.mem_image.mpr ⟨t', Finset.mem_univ _, hh⟩)
  apply (bcRepr_mem ..).mpr
  exact ⟨r t', hr t', by simpa [bcChange, Function.update_of_ne hne] using he t'⟩

private theorem bcPermute {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (w : Fin a → Fin b → V) (e : Fin a → Equiv.Perm (Fin b)) :
    symMonomial a (SymPow b V) (fun i => symMonomial b V (fun j => w i (e i j))) =
      symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) := by
  congr 1
  funext i
  apply Subtype.ext
  exact Equiv.prod_comp (e i) (fun j => SymmetricAlgebra.ι ℂ V (w i j))

private theorem bcArithmetic (a : ℕ) (ha : 2 ≤ a) :
    a * (a-1) + 1 = (a-1)^2 + a := by
  obtain ⟨n,rfl⟩ : ∃ n, a = n + 2 := ⟨a-2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega]
  ring

theorem bounded_core_span (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (ha : 2 ≤ a) (y : Fin a → V) : ∃ L : Fin (a * (a - 1) + 1) → V,
      symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)) ∈
        Submodule.span ℂ {z : SymPow a (SymPow b V) |
          ∃ (w : Fin a → Fin b → V) (S : Finset (Fin b)),
            z = symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) ∧
            S.card ≤ (a - 1)^2 ∧
            ∀ j : Fin b, j ∉ S →
              ∃ t : Fin (a * (a - 1) + 1), ∀ i : Fin a, w i j = L t} := by
  classical
  let D := a * (a-1) + 1
  let L : Fin D → V := bcPalette y
  let Y := Submodule.span ℂ (Set.range y)
  let m (w : Fin a → Fin b → V) := symMonomial a (SymPow b V) (fun i => symMonomial b V (w i))
  let good (R : Finset (Fin b)) (w : Fin a → Fin b → V) :=
    ∀ j, j ∉ R → ∃ t, ∀ i, w i j = L t
  let Q : Submodule ℂ (SymPow a (SymPow b V)) := Submodule.span ℂ
    {z | ∃ w R, z = m w ∧ R.card ≤ (a-1)^2 ∧ good R w}
  have hLY (t : Fin D) : L t ∈ Y := by
    apply Submodule.sum_mem
    intro i _
    exact Y.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have main (R : Finset (Fin b)) :
      ∀ w, (∀ i j, w i j ∈ Y) → good R w → m w ∈ Q := by
    induction R using Finset.strongInductionOn with
    | _ R ih =>
      by_cases hsmall : R.card ≤ (a-1)^2
      · exact fun w _ hw => Submodule.subset_span ⟨w, R, rfl, hsmall, hw⟩
      let score (w : Fin a → Fin b → V) := ∑ i, (bcRepr L R w i).card
      have bound (w : Fin a → Fin b → V) : score w ≤ a * D := calc
        _ ≤ ∑ _i : Fin a, D := Finset.sum_le_sum fun i _ => by
          simpa using Finset.card_le_univ (bcRepr L R w i)
        _ = _ := by simp
      have aux (n : ℕ) : ∀ w, a * D - score w = n →
          (∀ i j, w i j ∈ Y) → good R w → m w ∈ Q := by
        induction n using Nat.strong_induction_on with
        | h n rec =>
          intro w hn hw hg
          rcases bcCommonOrMiss D rfl (bcRepr L R w) with ⟨t, ht⟩ | ⟨i, hi⟩
          · have hh (i : Fin a) := (bcRepr_mem ..).mp (ht i)
            choose p hp he using hh
            let i₀ : Fin a := ⟨0, by omega⟩
            let j₀ := p i₀
            have hj₀ : j₀ ∈ R := hp _
            let e (i : Fin a) := Equiv.swap j₀ (p i)
            change symMonomial a _ _ ∈ Q
            rw [← bcPermute w e]
            apply ih (R.erase j₀) (Finset.erase_ssubset hj₀) (fun i j => w i (e i j))
              (fun i j => hw _ _)
            intro j hj
            by_cases hj' : j = j₀
            · subst j
              exact ⟨t, fun i => by simpa [e] using he i⟩
            · have hjR : j ∉ R := fun h => hj (Finset.mem_erase.mpr ⟨hj',h⟩)
              obtain ⟨t', ht'⟩ := hg j hjR
              refine ⟨t', fun i => ?_⟩
              have hjp : j ≠ p i := fun h => hjR (h ▸ hp i)
              simpa [e, Equiv.swap_apply_of_ne_of_ne hj' hjp] using ht' i
          · let T := Finset.univ \ bcRepr L R w i
            have hT : a ≤ T.card := hi
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin] at hi
            have hd : D = (a-1)^2 + a := bcArithmetic a ha
            have hr : (bcRepr L R w i).card < R.card := by omega
            obtain ⟨j,hj,hkeep⟩ := bcRoom L R w i hr
            refine bcChange_span Q w i j (L '' (T : Set (Fin D)))
              ((bcPalette_span y T hT) (hw i j)) ?_
            rintro _ ⟨t,ht,rfl⟩
            let w' := bcChange w i j (L t)
            have inc (r : Fin a) : bcRepr L R w r ⊆ bcRepr L R w' r := by
              by_cases hri : r = i
              · subst r; exact hkeep _
              · simp [w', bcChange, bcRepr, Function.update_of_ne hri]
            have hnew : t ∈ bcRepr L R w' i :=
              (bcRepr_mem ..).mpr ⟨j,hj,by simp [w',bcChange]⟩
            have hlt : score w < score w' := by
              apply Finset.sum_lt_sum (fun r _ => Finset.card_le_card (inc r))
              refine ⟨i,Finset.mem_univ _,Finset.card_lt_card ?_⟩
              exact (Finset.ssubset_iff_of_subset (inc i)).mpr
                ⟨t,hnew,(Finset.mem_sdiff.mp ht).2⟩
            apply rec (a * D - score w') (by have := bound w'; omega) w' rfl
            · intro r k
              by_cases hr' : r = i
              · subst r
                by_cases hk : k = j
                · subst k; simpa [w',bcChange] using hLY t
                · simpa [w',bcChange,Function.update_of_ne hk] using hw i k
              · simpa [w',bcChange,Function.update_of_ne hr'] using hw r k
            · intro k hk
              obtain ⟨t',ht'⟩ := hg k hk
              have hkj : k ≠ j := fun h => hk (h ▸ hj)
              refine ⟨t',fun r => ?_⟩
              by_cases hr' : r = i
              · subst r; simpa [w',bcChange,Function.update_of_ne hkj] using ht' i
              · simpa [w',bcChange,Function.update_of_ne hr'] using ht' r
      exact fun w => aux _ w rfl
  refine ⟨L, main Finset.univ (fun i _ => y i) (fun i _ => ?_) (by simp [good])⟩
  exact Submodule.subset_span (Set.mem_range_self i)

#check Set.injOn_insert
#check Submodule.span_mul_span
#check Submodule.mul_le
#check Finset.prod_induction
#check Fintype.card_le_of_injective
#check Function.Embedding.nonempty_of_card_le
#check Finset.prod_bij
#check Equiv.ofFiberEquiv



end Problem
