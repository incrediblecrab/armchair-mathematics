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

private abbrev scFun (ι : Type) (a : ℕ) := (ι → Fin a) → ℂ

private noncomputable def scJ {ι : Type} {a : ℕ} (T : Finset ι) : scFun ι a := by
  classical
  exact fun c => if Set.InjOn c (T : Set ι) then 1 else 0

private noncomputable def scM {ι : Type} {a : ℕ} (k : ι) (T : Finset ι) : scFun ι a :=
  fun c => ∑ j ∈ T, if c j = c k then (1 : ℂ) else 0

private inductive scPack {ι : Type} [DecidableEq ι] {a : ℕ} :
    Finset ι → scFun ι a → Prop
  | nil : scPack ∅ 1
  | block {B T : Finset ι} {g : scFun ι a} :
      scPack B g → Disjoint B T → scPack (B ∪ T) (g * scJ T)

private def scSpan {ι : Type} [DecidableEq ι] (a : ℕ) (B : Finset ι) :
    Submodule ℂ (scFun ι a) := Submodule.span ℂ {g | scPack B g}

private theorem scGen {ι : Type} [DecidableEq ι] {a : ℕ} {B : Finset ι} {f : scFun ι a}
    (h : scPack B f) : f ∈ scSpan a B := Submodule.subset_span h

private theorem scJoin {ι : Type} [DecidableEq ι] {a : ℕ} {B T : Finset ι} {f g : scFun ι a}
    (hf : scPack B f) (hg : scPack T g) (hd : Disjoint B T) : scPack (B ∪ T) (f*g) := by
  induction hg generalizing B with
  | nil => simpa using hf
  | @block E T g _ hET ih =>
    obtain ⟨hBE,hBT⟩ := Finset.disjoint_union_right.mp hd
    simpa [Finset.union_assoc, mul_assoc] using
      (scPack.block (ih hf hBE) (Finset.disjoint_union_left.mpr ⟨hBT,hET⟩))

private theorem scSpanJoin {ι : Type} [DecidableEq ι] {a : ℕ} {B T : Finset ι} {f g : scFun ι a}
    (hf : f ∈ scSpan a B) (hg : g ∈ scSpan a T) (hd : Disjoint B T) :
    f*g ∈ scSpan a (B ∪ T) := by
  suffices hh : scSpan a B * scSpan a T ≤ scSpan a (B ∪ T) from hh (Submodule.mul_mem_mul hf hg)
  unfold scSpan
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,g,hg,rfl⟩
  exact scGen (scJoin hf hg hd)

private theorem scSingle {ι : Type} {a : ℕ} (k : ι) : scJ ({k} : Finset ι) = (1 : scFun ι a) := by
  classical
  funext c
  simp [scJ]

private theorem scPad {ι : Type} [DecidableEq ι] {a : ℕ} {B : Finset ι} {g : scFun ι a}
    (hg : scPack B g) {k : ι} (hk : k ∉ B) : scPack (insert k B) g := by
  have hd : Disjoint B {k} := by simpa using hk
  simpa [scSingle] using scPack.block hg hd

private theorem scBlockGen {ι : Type} [DecidableEq ι] {a : ℕ} (B : Finset ι) :
    scPack B (scJ (a := a) B) := by
  simpa using (scPack.block (scPack.nil (ι := ι) (a := a)) (Finset.empty_disjoint B))

private theorem scMatchBlock {ι : Type} [DecidableEq ι] {a : ℕ} (T : Finset ι) (k : ι)
    (hk : k ∉ T) : scJ T * scM (a := a) k T = scJ T - scJ (insert k T) := by
  classical
  funext c
  change scJ T c * scM k T c = scJ T c - scJ (insert k T) c
  by_cases hi : Set.InjOn c (T : Set ι)
  · by_cases hm : c k ∈ c '' (T : Set ι)
    · have hM : scM k T c = 1 := by
        obtain ⟨t,ht,he⟩ := hm
        unfold scM
        rw [Finset.sum_eq_single t]
        · simp [he]
        · intro j hj hne
          exact if_neg (fun hj' => hne (hi hj ht (hj'.trans he.symm)))
        · exact fun h => (h ht).elim
      simp [hM, scJ, Set.injOn_insert hk, hi, hm]
    · have hM : scM k T c = 0 := Finset.sum_eq_zero fun j hj =>
        if_neg (fun he => hm ⟨j,hj,he⟩)
      simp [hM, scJ, Set.injOn_insert hk, hi, hm]
  · simp [scJ, Set.injOn_insert hk, hi]

private theorem scGenMatch {ι : Type} [DecidableEq ι] {a : ℕ} {B : Finset ι} {f : scFun ι a}
    (hf : scPack B f) (k : ι) (hk : k ∉ B) : f * scM k B ∈ scSpan a (insert k B) := by
  classical
  induction hf with
  | nil =>
    have hz : scM (a := a) k (∅ : Finset ι) = 0 := by ext c; simp [scM]
    simp [hz]
  | @block B T g hg hd ih =>
    have hkB : k ∉ B := fun h => hk (Finset.mem_union_left _ h)
    have hkT : k ∉ T := fun h => hk (Finset.mem_union_right _ h)
    have hd₁ : Disjoint (insert k B) T := Finset.disjoint_left.mpr (by
      intro j hj hjT
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hkT hjT
      · exact Finset.disjoint_left.mp hd hj hjT)
    have hd₂ : Disjoint B (insert k T) := Finset.disjoint_left.mpr (by
      intro j hj hjT
      rcases Finset.mem_insert.mp hjT with rfl | hjT
      · exact hkB hj
      · exact Finset.disjoint_left.mp hd hj hjT)
    have h₁ : (g * scM k B) * scJ T ∈ scSpan a (insert k (B ∪ T)) := by
      simpa only [Finset.insert_union] using
        scSpanJoin (ih hkB) (scGen (scBlockGen T)) hd₁
    have h₂ := scGen (scPad (scPack.block hg hd) hk)
    have h₃ : g * scJ (insert k T) ∈ scSpan a (insert k (B ∪ T)) := by
      simpa only [Finset.union_insert] using scGen (scPack.block hg hd₂)
    have he : scM (a := a) k (B ∪ T) = scM k B + scM k T := by
      funext c
      exact Finset.sum_union hd
    rw [he, mul_add, mul_assoc g (scJ T) (scM k T), scMatchBlock T k hkT, mul_sub]
    rw [show g * scJ T * scM k B = (g * scM k B) * scJ T by ring]
    exact (scSpan a _).add_mem h₁ ((scSpan a _).sub_mem h₂ h₃)

private theorem scSpanMatch {ι : Type} [DecidableEq ι] {a : ℕ} {B : Finset ι} {f : scFun ι a}
    (hf : f ∈ scSpan a B) (k : ι) (hk : k ∉ B) : f * scM k B ∈ scSpan a (insert k B) := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact scGenMatch hg k hk
  | zero => simp
  | add g h _ _ ig ih => rw [add_mul]; exact Submodule.add_mem _ ig ih
  | smul r g _ ig => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ig

private noncomputable def scMono {ι : Type} {a : ℕ} (B : Finset ι) : scFun ι a := by
  classical
  exact fun c => if ∀ i ∈ B, ∀ j ∈ B, c i = c j then 1 else 0

private theorem scMonoSpan {ι : Type} [DecidableEq ι] {a : ℕ} (B : Finset ι) :
    scMono B ∈ scSpan a B := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have h : scMono (a := a) (∅ : Finset ι) = 1 := by funext c; simp [scMono]
    rw [h]; exact scGen scPack.nil
  | @insert k B hk ih =>
    rcases B.eq_empty_or_nonempty with rfl | hB
    · have h : scMono (a := a) ({k} : Finset ι) = scJ {k} := by funext c; simp [scMono,scJ]
      simpa [h] using (scGen (scBlockGen (a := a) ({k} : Finset ι)))
    have he : scMono (insert k B) = (B.card : ℂ)⁻¹ • (scMono (a := a) B * scM k B) := by
      funext c
      let mono (S : Finset ι) := ∀ i ∈ S, ∀ j ∈ S, c i = c j
      change (if mono (insert k B) then (1 : ℂ) else 0) =
        (B.card : ℂ)⁻¹ * ((if mono B then 1 else 0) * scM k B c)
      by_cases h : mono B
      · obtain ⟨t,ht⟩ := hB
        by_cases he : c t = c k
        · have hh (i : ι) (hi : i ∈ insert k B) : c i = c k := by
            rcases Finset.mem_insert.mp hi with rfl | hi
            · rfl
            · exact (h i hi t ht).trans he
          have hm : mono (insert k B) := fun i hi j hj => (hh i hi).trans (hh j hj).symm
          have hM : scM k B c = (B.card : ℂ) := by
            unfold scM
            calc
              _ = ∑ _j ∈ B, (1 : ℂ) := Finset.sum_congr rfl fun j hj =>
                if_pos ((h j hj t ht).trans he)
              _ = _ := by simp
          have hn : (B.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr ⟨t,ht⟩
          simp [h,hm,hM,hn]
        · have hm : ¬ mono (insert k B) :=
            fun hh => he (hh t (Finset.mem_insert_of_mem ht) k (Finset.mem_insert_self ..))
          have hM : scM k B c = 0 := Finset.sum_eq_zero fun j hj =>
            if_neg (fun eq => he ((h t ht j hj).trans eq))
          simp [h,hm,hM]
      · have hm : ¬ mono (insert k B) := fun hh => h fun i hi j hj =>
          hh i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
        simp [h,hm]
    rw [he]
    exact Submodule.smul_mem _ _ (scSpanMatch ih k hk)



end Problem
