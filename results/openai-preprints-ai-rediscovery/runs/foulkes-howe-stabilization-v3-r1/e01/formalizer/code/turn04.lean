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
private theorem canSpan (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Submodule.span ℂ (Set.range (symMonomial n V)) = ⊤ := by
  let Q := Submodule.span ℂ (Set.range (symMonomial n V))
  have h : symPowSubmodule n V ≤ Q.map (symPowSubmodule n V).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact ⟨symMonomial n V v, Submodule.subset_span ⟨v, rfl⟩, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨z, hz, he⟩ := h x.property
  exact (Subtype.ext he : z = x) ▸ hz

private noncomputable def canMonoML (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymPow n V) :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ V)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ V)).codRestrict (symPowSubmodule n V)
      (fun v => (symMonomial n V v).property))

private theorem canExt {n : ℕ} {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] (f g : SymPow n V →ₗ[ℂ] E)
    (h : ∀ v, f (symMonomial n V v) = g (symMonomial n V v)) : f = g := by
  have H : Submodule.span ℂ (Set.range (symMonomial n V)) ≤ LinearMap.eqLocus f g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact h v
  rw [canSpan] at H
  exact LinearMap.ext fun x => H (Submodule.mem_top : x ∈ ⊤)

theorem canonical_unique {a b : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)}
    (hf : IsCanonicalMap a b V f) (hg : IsCanonicalMap a b V g) : f = g := by
  apply canExt
  let M := canMonoML b (SymPow a V)
  have he : f.compMultilinearMap M = g.compMultilinearMap M := by
    apply MultilinearMap.ext_of_span_eq_top (g := fun ⦃_ : Fin b⦄ => symMonomial a V)
      (fun _ => canSpan a V)
    intro v
    exact (hf v).trans (hg v).symm
  exact fun v => DFunLike.congr_fun he v

private abbrev CA (V : Type*) [AddCommGroup V] [Module ℂ V] := SymmetricAlgebra ℂ V
private abbrev CT (a : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  PiTensorProduct ℂ (fun _ : Fin a => CA V)

private noncomputable def killConst (V : Type*) [AddCommGroup V] [Module ℂ V] :
    CA V →ₗ[ℂ] CA V :=
  LinearMap.id - (SymmetricAlgebra.lift (0 : V →ₗ[ℂ] CA V)).toLinearMap

private theorem kill_one (V : Type*) [AddCommGroup V] [Module ℂ V] :
    killConst V 1 = 0 := by simp [killConst]

private theorem kill_gen {V : Type*} [AddCommGroup V] [Module ℂ V] (x : V) :
    killConst V (SymmetricAlgebra.ι ℂ V x) = SymmetricAlgebra.ι ℂ V x := by
  simp [killConst, SymmetricAlgebra.lift_ι_apply]

private noncomputable def rowDiag (a : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    CA V →ₐ[ℂ] CT a V :=
  SymmetricAlgebra.lift (∑ i : Fin a,
    (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin a => CA V) i).toLinearMap.comp
      (SymmetricAlgebra.ι ℂ V))

private noncomputable def rowFun {a : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : Fin a → V) (f : Fin a → Fin a) : Fin a → CA V :=
  ∏ j : Fin a, (MonoidHom.mulSingle (fun _ : Fin a => CA V) (f j))
    (SymmetricAlgebra.ι ℂ V (v j))

private theorem diag_mono {a : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : Fin a → V) :
    rowDiag a V (symMonomialRaw a V v) =
      ∑ f : Fin a → Fin a, PiTensorProduct.tprod ℂ (rowFun v f) := by
  classical
  simp only [rowDiag, symMonomialRaw, map_prod, SymmetricAlgebra.lift_ι_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    PiTensorProduct.singleAlgHom_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro f _
  exact (PiTensorProduct.tprod_prod (R := ℂ) Finset.univ _).symm

private noncomputable def permInvBij (a : ℕ) :
    Equiv.Perm (Fin a) ≃ {f : Fin a → Fin a // Function.Bijective f} where
  toFun σ := ⟨σ.symm, σ.symm.bijective⟩
  invFun f := (Equiv.ofBijective f.val f.property).symm
  left_inv σ := by
    have h : Equiv.ofBijective (⇑σ.symm) σ.symm.bijective = σ.symm := by ext; rfl
    change (Equiv.ofBijective (⇑σ.symm) σ.symm.bijective).symm = σ
    rw [h]
    rfl
  right_inv f := by apply Subtype.ext; rfl

private theorem row_perm {a : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : Fin a → V) (σ : Equiv.Perm (Fin a)) (i : Fin a) :
    rowFun v σ.symm i = SymmetricAlgebra.ι ℂ V (v (σ i)) := by
  classical
  have H (j : Fin a) : i = σ.symm j ↔ σ i = j := by
    constructor <;> intro h
    · rw [h, σ.apply_symm_apply]
    · rw [← h, σ.symm_apply_apply]
  simp [rowFun, Finset.prod_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_apply, H,
    Finset.prod_ite_eq]

private noncomputable def rowMap (a : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    SymPow a V →ₗ[ℂ] CT a V :=
  (PiTensorProduct.map (fun _ : Fin a => killConst V)).comp
    ((rowDiag a V).toLinearMap.comp (symPowSubmodule a V).subtype)

private theorem rowMap_mono {a : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : Fin a → V) :
    rowMap a V (symMonomial a V v) =
      ∑ σ : Equiv.Perm (Fin a),
        PiTensorProduct.tprod ℂ (fun i => SymmetricAlgebra.ι ℂ V (v (σ i))) := by
  classical
  change PiTensorProduct.map (fun _ : Fin a => killConst V)
    (rowDiag a V (symMonomialRaw a V v)) = _
  rw [diag_mono, map_sum]
  let t := fun f : Fin a → Fin a => PiTensorProduct.map (fun _ : Fin a => killConst V)
    (PiTensorProduct.tprod ℂ (rowFun v f))
  change (∑ f, t f) = _
  have hn (f : Fin a → Fin a) (h : ¬Function.Bijective f) : t f = 0 := by
    have hns : ¬Function.Surjective f :=
      fun hs => h ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    change ¬∀ i, ∃ j, f j = i at hns
    push_neg at hns
    obtain ⟨i, hi⟩ := hns
    have h1 : rowFun v f i = 1 := by
      simp [rowFun, Finset.prod_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_apply,
        fun j => Ne.symm (hi j)]
    dsimp only [t]
    rw [PiTensorProduct.map_tprod]
    apply (PiTensorProduct.tprod ℂ).map_coord_zero i
    exact h1.symm ▸ kill_one V
  have hz : (∑ f : {f : Fin a → Fin a // ¬Function.Bijective f}, t f.val) = 0 :=
    Finset.sum_eq_zero fun f _ => hn f.val f.property
  rw [← Fintype.sum_subtype_add_sum_subtype (fun f : Fin a → Fin a => Function.Bijective f) t,
    hz, add_zero]
  symm
  apply Fintype.sum_equiv (permInvBij a)
  intro σ
  change _ = PiTensorProduct.map _ (PiTensorProduct.tprod ℂ (rowFun v σ.symm))
  rw [PiTensorProduct.map_tprod]
  apply congrArg (fun w : Fin a → CA V => PiTensorProduct.tprod ℂ w)
  funext i
  simp [row_perm, kill_gen]

private theorem outer_mono {a b : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : Fin b → Fin a → V) :
    SymmetricAlgebra.lift (rowMap a V)
      (symMonomialRaw b (SymPow a V) (fun j => symMonomial a V (v j))) =
    ∑ σ : Fin b → Equiv.Perm (Fin a),
      PiTensorProduct.tprod ℂ (fun i => symMonomialRaw b V (fun j => v j ((σ j) i))) := by
  classical
  simp only [symMonomialRaw, map_prod, SymmetricAlgebra.lift_ι_apply, rowMap_mono]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← PiTensorProduct.tprod_prod]
  apply congrArg (fun w : Fin a → CA V => PiTensorProduct.tprod ℂ w)
  funext i
  simp only [Finset.prod_apply]

theorem canonical_existsUnique (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    ∃! μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ := by
  classical
  obtain ⟨p, hp⟩ := LinearMap.exists_extend (p := symPowSubmodule b V)
    (LinearMap.id : SymPow b V →ₗ[ℂ] SymPow b V)
  have hmono (x : Fin b → V) : p (symMonomialRaw b V x) = symMonomial b V x :=
    DFunLike.congr_fun hp (symMonomial b V x)
  let L : CT a V →ₗ[ℂ] SymPow a (SymPow b V) :=
    PiTensorProduct.lift ((canMonoML a (SymPow b V)).compLinearMap (fun _ => p))
  let μ := ((a.factorial : ℂ) ^ b)⁻¹ • (L.comp
    ((SymmetricAlgebra.lift (rowMap a V)).toLinearMap.comp (symPowSubmodule b (SymPow a V)).subtype))
  have hμ : IsCanonicalMap a b V μ := by
    intro v
    change ((a.factorial : ℂ) ^ b)⁻¹ •
      L (SymmetricAlgebra.lift (rowMap a V)
        (symMonomialRaw b (SymPow a V) (fun j => symMonomial a V (v j)))) = _
    rw [outer_mono, map_sum]
    unfold canonicalFormula
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    dsimp only [L]
    rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply]
    simp only [hmono]
    rfl
  exact ⟨μ, hμ, fun ν hν => canonical_unique hν hμ⟩

-- from e01/library/l01
open scoped Pointwise
noncomputable section

private theorem column_power_span {A I : Type*} [CommSemiring A] [Algebra ℂ A]
    (c : I → A) (d : ℕ) :
    (Submodule.span ℂ (Set.range c)) ^ d =
      Submodule.span ℂ (Set.range (fun C : Fin d → I => ∏ h, c (C h))) := by
  classical
  rw [Submodule.span_pow]
  congr 1
  ext x
  rw [Set.mem_pow]
  constructor
  · rintro ⟨f, rfl⟩
    choose g hg using fun i => (f i).property
    refine ⟨g, ?_⟩
    simp_rw [hg]
    simp [List.prod_ofFn]
  · rintro ⟨g, rfl⟩
    exact ⟨fun i => ⟨c (g i), Set.mem_range_self (g i)⟩, by simp [List.prod_ofFn]⟩

private abbrev ORing (a d : ℕ) := MvPolynomial (Fin a × Fin d) ℂ
private def oX {a d : ℕ} (i : Fin a) (j : Fin d) : ORing a d :=
  MvPolynomial.X (i,j)
private def oAtom {a d : ℕ} (i : Fin a) : Option (Fin d) → ORing a d
  | none => 1
  | some j => oX i j
private def oTerm {a d : ℕ} (c : Fin a → Option (Fin d)) (σ : Equiv.Perm (Fin a)) :
    ORing a d := ∏ i, oAtom (σ i) (c i)
private def oCol {a d : ℕ} (c : Fin a → Option (Fin d)) : ORing a d :=
  ∑ σ, oTerm c σ
private def oM (a d : ℕ) : Submodule ℂ (ORing a d) :=
  Submodule.span ℂ (Set.range oCol)
private theorem col_in {a d} (c : Fin a → Option (Fin d)) : oCol c ∈ oM a d :=
  Submodule.subset_span (Set.mem_range_self c)
private theorem col_none (a d : ℕ) :
    oCol (fun _ : Fin a => (none : Option (Fin d))) = (a.factorial : ℂ) • (1 : ORing a d) := by
  simp [oCol, oTerm, oAtom, Fintype.card_perm, Nat.cast_smul_eq_nsmul]
private theorem unit_in (a d : ℕ) : (1 : ORing a d) ∈ oM a d := by
  have h := col_in (d := d) (fun _ : Fin a => none)
  rw [col_none] at h
  simpa [smul_smul, Nat.factorial_ne_zero] using (oM a d).smul_mem (a.factorial : ℂ)⁻¹ h

private def oD {a d} (j : Fin d) : Derivation ℂ (ORing a d) (ORing a d) :=
  MvPolynomial.mkDerivation ℂ (fun p : Fin a × Fin d => oX p.1 p.2 * oX p.1 j)
private def oP (a : ℕ) {d} (j : Fin d) : ORing a d := ∑ i, oX i j

private theorem oDprod {A ι : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (s : Finset ι) (f g : ι → A)
    (hg : ∀ i, D (f i) = f i * g i) :
    D (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.map_one_eq_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, D.leibniz, ih, hg]
    simp only [smul_eq_mul]
    ring

private theorem term_fill {a d} (c : Fin a → Option (Fin d)) (σ : Equiv.Perm (Fin a))
    (i : Fin a) (j : Fin d) (hi : c i = none) :
    oTerm (Function.update c i (some j)) σ = oTerm c σ * oX (σ i) j := by
  classical
  have he : (fun k => oAtom (σ k) (Function.update c i (some j) k)) =
      Function.update (fun k => oAtom (σ k) (c k)) i (oX (σ i) j) := by
    funext k
    by_cases h : k = i
    · subst k; simp [oAtom]
    · simp [Function.update_of_ne h]
  unfold oTerm
  rw [he, Finset.prod_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
    Finset.prod_erase _ (by simp [hi, oAtom])]
  exact mul_comm _ _

private def oFill {a d} (c : Fin a → Option (Fin d)) (i : Fin a) (j : Fin d) : ORing a d :=
  if c i = none then oCol (Function.update c i (some j)) else 0

private theorem col_recur {a d} (c : Fin a → Option (Fin d)) (j : Fin d) :
    oCol c * oP a j = oD (a := a) j (oCol c) + ∑ i, oFill c i j := by
  classical
  let D := oD (a := a) j
  have step (σ : Equiv.Perm (Fin a)) :
      oTerm c σ * oP a j = D (oTerm c σ) +
        ∑ i, if c i = none then oTerm (Function.update c i (some j)) σ else 0 := by
    let g (i : Fin a) : ORing a d := if c i = none then 0 else oX (σ i) j
    have hg (i : Fin a) : D (oAtom (σ i) (c i)) = oAtom (σ i) (c i) * g i := by
      cases h : c i with
      | none => simp [h, g, oAtom, D.map_one_eq_zero]
      | some k => simp [h, g, oAtom, D, oD, oX, MvPolynomial.mkDerivation_X]
    have hd := oDprod D Finset.univ _ _ hg
    change D (oTerm c σ) = oTerm c σ * ∑ i, g i at hd
    rw [hd, oP, ← Equiv.sum_comp σ (fun i => oX i j), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : c i = none <;> simp [g, hi, term_fill]
  unfold oCol
  rw [Finset.sum_mul, map_sum]
  simp_rw [step]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : c i = none <;> simp [oFill, hi, oCol]

private theorem fills_in {a d} (c : Fin a → Option (Fin d)) (j : Fin d) :
    (∑ i, oFill c i j) ∈ oM a d := by
  apply Submodule.sum_mem
  intro i _
  by_cases hi : c i = none
  · simpa [oFill, hi] using col_in (Function.update c i (some j))
  · simp [oFill, hi]

private theorem oD_smul {a d} (j : Fin d) (z : ℂ) (v : ORing a d) :
    oD j (z • v) = z • oD j v := (oD j).toLinearMap.map_smul z v

private theorem p_in {a d} (j : Fin d) : oP a j ∈ oM a d := by
  let c : Fin a → Option (Fin d) := fun _ => none
  have h := col_recur c j
  have he : oCol c = (a.factorial : ℂ) • (1 : ORing a d) := col_none a d
  rw [he, smul_mul_assoc, one_mul, oD_smul, Derivation.map_one_eq_zero, smul_zero, zero_add] at h
  have hm := fills_in c j
  rw [← h] at hm
  simpa [smul_smul, Nat.factorial_ne_zero] using (oM a d).smul_mem (a.factorial : ℂ)⁻¹ hm

private theorem D_col_in {a d} (c : Fin a → Option (Fin d)) (j : Fin d) :
    oD j (oCol c) ∈ oM a d * oM a d := by
  rw [eq_sub_of_add_eq (col_recur c j).symm]
  apply Submodule.sub_mem
  · exact Submodule.mul_mem_mul (col_in c) (p_in j)
  · simpa using Submodule.mul_mem_mul (fills_in c j) (unit_in a d)

private theorem D_pow_in {a d} (j : Fin d) (n : ℕ) {x : ORing a d}
    (hx : x ∈ oM a d ^ n) : oD j x ∈ oM a d ^ (n+1) := by
  let M := oM a d
  change x ∈ M ^ n at hx
  change oD j x ∈ M ^ (n+1)
  have hc : M ≤ (M*M).comap (oD j).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    exact D_col_in c j
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    obtain ⟨z,rfl⟩ := Submodule.mem_one.mp hx
    rw [Algebra.algebraMap_eq_smul_one, oD_smul, Derivation.map_one_eq_zero, smul_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun v => oD j v ∈ M ^ (n+1+1)) hx ?_ ?_
    · intro y hy z hz
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      apply Submodule.add_mem
      · have hdz : oD j z ∈ M * M := hc hz
        simpa only [pow_succ, mul_assoc] using Submodule.mul_mem_mul hy hdz
      · rw [mul_comm, pow_succ]
        exact Submodule.mul_mem_mul (ih hy) hz
    · intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz

private def oRow {a d} (i : Fin a) : List (Fin d) → ORing a d
  | [] => 1
  | j :: l => oX i j * oRow i l

private theorem row_append {a d} (i : Fin a) (l t : List (Fin d)) :
    oRow i (l++t) = oRow i l * oRow i t := by
  induction l with
  | nil => simp [oRow]
  | cons j l ih => simp [oRow, ih, mul_assoc]

private theorem D_row {a d} (j : Fin d) (i : Fin a) (l : List (Fin d)) :
    oD j (oRow i l) = (l.length : ORing a d) * (oX i j * oRow i l) := by
  induction l with
  | nil => simp [oRow, Derivation.map_one_eq_zero]
  | cons k l ih =>
    have h : oD j (oX i k) = oX i k * oX i j := MvPolynomial.mkDerivation_X ℂ _ _
    simp only [oRow, Derivation.leibniz, smul_eq_mul, ih, h, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    ring

private theorem trace_in {a d} (l : List (Fin d)) :
    (∑ i : Fin a, oRow i l) ∈ oM a d ^ l.length := by
  induction l with
  | nil =>
    simp only [List.length_nil, pow_zero, oRow]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.one_le.mp le_rfl
  | cons j l ih =>
    by_cases h : l = []
    · subst l
      simpa [oRow, oP] using (p_in (a := a) j)
    · have hlen : (l.length : ℂ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.mpr h).ne'
      have hd := D_pow_in j _ ih
      have he : oD j (∑ i : Fin a, oRow i l) = (l.length : ℂ) • ∑ i : Fin a, oRow i (j::l) := by
        rw [map_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [D_row, oRow, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      rw [he] at hd
      simpa [smul_smul, hlen] using (oM a d ^ (l.length+1)).smul_mem (l.length : ℂ)⁻¹ hd

private def oPart {a d} (σ : Equiv.Perm (Fin a)) (t : Finset (Fin a))
    (L : Fin a → List (Fin d)) : ORing a d := ∏ i ∈ t, oRow (σ i) (L i)

private theorem parts_in {a d} (t : Finset (Fin a)) (L : Fin a → List (Fin d)) :
    (∑ σ : Equiv.Perm (Fin a), oPart σ t L) ∈ oM a d ^ (∑ i ∈ t, (L i).length) := by
  classical
  induction t using Finset.induction_on generalizing L with
  | empty =>
    simp only [Finset.sum_empty, pow_zero, oPart, Finset.prod_empty]
    apply Submodule.sum_mem
    intro _ _
    exact Submodule.one_le.mp le_rfl
  | @insert x t hx ih =>
    let extra (k : Fin a) := ∑ σ : Equiv.Perm (Fin a), oPart σ t L * oRow (σ k) (L x)
    let N := (∑ i ∈ t, (L i).length) + (L x).length
    let M := oM a d ^ N
    have total : (∑ k, extra k) ∈ M := by
      have he : (∑ k, extra k) =
          (∑ σ : Equiv.Perm (Fin a), oPart σ t L) * ∑ k, oRow k (L x) := by
        unfold extra
        rw [Finset.sum_comm, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro σ _
        rw [← Finset.mul_sum, Equiv.sum_comp σ (fun k => oRow k (L x))]
      rw [he]
      simpa [M, N, pow_add] using Submodule.mul_mem_mul (ih L) (trace_in (a := a) (L x))
    have used (k : Fin a) (hk : k ∈ t) : extra k ∈ M := by
      let F (i : Fin a) := L i ++ (if i = k then L x else [])
      have hf (i : Fin a) : (F i).length =
          (L i).length + (if i = k then (L x).length else 0) := by
        by_cases h : i = k <;> simp [F, h]
      have hN : (∑ i ∈ t, (F i).length) = N := by
        simp [hf, Finset.sum_add_distrib, hk, N]
      have he (σ : Equiv.Perm (Fin a)) : oPart σ t F = oPart σ t L * oRow (σ k) (L x) := by
        have hrow (i : Fin a) : oRow (σ i) (F i) =
            oRow (σ i) (L i) * (if i = k then oRow (σ i) (L x) else 1) := by
          by_cases h : i = k <;> simp [F, h, row_append]
        simp only [oPart, hrow, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single_of_mem k hk]
        · simp
        · intro b _ hb
          simp [hb]
      have hm := ih F
      simp_rw [he] at hm
      rw [hN] at hm
      exact hm
    have fresh (k : Fin a) (hk : k ∉ t) : extra k = extra x := by
      apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x k))
      intro σ
      have hp : oPart (σ * Equiv.swap x k) t L = oPart σ t L := by
        apply Finset.prod_congr rfl
        intro i hi
        have h₁ : i ≠ x := fun e => hx (e ▸ hi)
        have h₂ : i ≠ k := fun e => hk (e ▸ hi)
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      change _ = oPart (σ * Equiv.swap x k) t L * oRow ((σ * Equiv.swap x k) x) (L x)
      rw [hp, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hu := M.sum_mem used
    have hcompl : (∑ k ∈ Finset.univ \ t, extra k) ∈ M := by
      have eq := Finset.sum_sdiff (f := extra) (Finset.subset_univ t)
      rw [← eq] at total
      exact (M.add_mem_iff_left hu).mp total
    have ecompl : (∑ k ∈ Finset.univ \ t, extra k) =
        (((Finset.univ \ t).card : ℕ) : ℂ) • extra x := by
      rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro k hk
      exact fresh k (Finset.mem_sdiff.mp hk).2
    have hn : ((((Finset.univ \ t).card : ℕ) : ℂ)) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩⟩).ne'
    rw [ecompl] at hcompl
    have hfinal : extra x ∈ M := by
      simpa [smul_smul, hn] using M.smul_mem ((((Finset.univ \ t).card : ℕ) : ℂ))⁻¹ hcompl
    simpa [extra, oPart, M, N, Finset.prod_insert hx, Finset.sum_insert hx, mul_comm, Nat.add_comm]
      using hfinal

private theorem row_for_set {a d : ℕ} (s : Finset (Fin d)) :
    ∃ l : List (Fin d), l.length = s.card ∧ ∀ z : Fin a, oRow z l = ∏ j ∈ s, oX z j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, fun z => by simp [oRow]⟩
  | @insert j s hj ih =>
    obtain ⟨l, hl, hr⟩ := ih
    exact ⟨j :: l, by simp [hl, hj], fun z => by simp [hj, hr, oRow]⟩

theorem orbit_sum_mem_column_span (a d : ℕ) (r : Fin d → Fin a) :
    let R := MvPolynomial (Fin a × Fin d) ℂ
    let col : (Fin a → Option (Fin d)) → R := fun c =>
      ∑ σ : Equiv.Perm (Fin a), ∏ i : Fin a,
        match c i with
        | none => (1 : R)
        | some j => MvPolynomial.X (σ i, j)
    (∑ σ : Equiv.Perm (Fin a), ∏ j : Fin d, (MvPolynomial.X (σ (r j), j) : R)) ∈
      Submodule.span ℂ (Set.range (fun C : Fin d → Fin a → Option (Fin d) =>
        ∏ h : Fin d, col (C h))) := by
  classical
  let s (i : Fin a) := Finset.univ.filter (fun j : Fin d => r j = i)
  choose L hlen hrow using fun i : Fin a => row_for_set (a := a) (s i)
  have hcard : (∑ i, (L i).length) = d := by
    simp_rw [hlen]
    simpa [s] using Finset.sum_fiberwise (Finset.univ : Finset (Fin d)) r (fun _ => (1 : ℕ))
  have he (σ : Equiv.Perm (Fin a)) : oPart σ Finset.univ L = ∏ j, oX (σ (r j)) j := by
    unfold oPart
    simp_rw [hrow]
    calc
      _ = ∏ i, ∏ j ∈ s i, oX (σ (r j)) j := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      _ = _ := Finset.prod_fiberwise Finset.univ r (fun j => oX (σ (r j)) j)
  have hm := parts_in (Finset.univ : Finset (Fin a)) L
  simp_rw [he] at hm
  rw [hcard, oM, column_power_span] at hm
  exact hm

end

-- from e01/library/l02
private noncomputable def padSlot (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E]
    (v : Fin n → E) (i : Fin n) : E →ₗ[ℂ] SymPow n E := by
  classical
  let c := ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, SymmetricAlgebra.ι ℂ E (v j)
  have he (y : E) :
      (symMonomial n E (Function.update v i y)).val = SymmetricAlgebra.ι ℂ E y * c := by
    change (∏ j, SymmetricAlgebra.ι ℂ E (Function.update v i y j)) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  exact {
    toFun := fun y => symMonomial n E (Function.update v i y)
    map_add' := by intro x y; apply Subtype.ext; simp [he, add_mul]
    map_smul' := by intro r x; apply Subtype.ext; simp [he]
  }

@[simp] private theorem padSlot_apply (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E]
    (v : Fin n → E) (i : Fin n) (y : E) :
    padSlot n E v i y = symMonomial n E (Function.update v i y) := rfl

private theorem pad_one_replacement {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (U : Submodule ℂ F) (L : E →ₗ[ℂ] F)
    (s : Set E) {v : E} (hv : v ∈ Submodule.span ℂ s) (hbad : L v ∉ U) :
    ∃ w ∈ s, L w ∉ U := by
  by_contra! h
  have hle : Submodule.span ℂ s ≤ U.comap L :=
    Submodule.span_le.mpr (fun w hw => h w hw)
  exact hbad (hle hv)

private theorem padMon_span (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] :
    Submodule.span ℂ (Set.range (symMonomial n E)) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (symMonomial n E))
  have h : symPowSubmodule n E ≤ S.map (symPowSubmodule n E).subtype := by
    apply Submodule.span_le.mpr
    rintro z ⟨v, rfl⟩
    exact ⟨symMonomial n E v, Submodule.subset_span ⟨v, rfl⟩, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := h x.property
  exact (Subtype.ext he : y = x) ▸ hy

private noncomputable def padArray {a b : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (x : Fin a → Fin b → V) : SymPow a (SymPow b V) :=
  symMonomial a (SymPow b V) (fun i => symMonomial b V (x i))

private theorem pad_bad_array {a b : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : Submodule ℂ (SymPow a (SymPow b V))) (hn : U ≠ ⊤) :
    ∃ x : Fin a → Fin b → V, padArray x ∉ U := by
  classical
  have hout : ∃ v : Fin a → SymPow b V, symMonomial a (SymPow b V) v ∉ U := by
    by_contra! h
    apply hn
    apply top_unique
    rw [← padMon_span a (SymPow b V)]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact h v
  obtain ⟨v, hv⟩ := hout
  have aux (s : Finset (Fin a)) : ∃ z : Fin a → SymPow b V,
      symMonomial a (SymPow b V) z ∉ U ∧ ∀ i ∈ s, ∃ t, symMonomial b V t = z i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨z, hz, hs⟩ := ih
      have hm : z i ∈ Submodule.span ℂ (Set.range (symMonomial b V)) := by
        rw [padMon_span]; trivial
      obtain ⟨w, ⟨t, rfl⟩, hw⟩ := pad_one_replacement U (padSlot a _ z i)
        (Set.range (symMonomial b V)) hm (by simpa using hz)
      refine ⟨Function.update z i (symMonomial b V t), hw, ?_⟩
      intro j hj
      by_cases hji : j = i
      · subst j; exact ⟨t, by simp⟩
      · simpa [Function.update_of_ne hji] using hs j ((Finset.mem_insert.mp hj).resolve_left hji)
  obtain ⟨z, hz, hs⟩ := aux Finset.univ
  choose x hx using fun i => hs i (Finset.mem_univ i)
  exact ⟨x, by simpa only [padArray, hx] using hz⟩

private def padEll (a D : ℕ) (t : Fin D) (j : Fin a) : ℂ := (t.val : ℂ) ^ j.val

private theorem pad_curve_span {a D : ℕ} (ha : 0 < a) (s : Finset (Fin D))
    (hs : a ≤ s.card) : Submodule.span ℂ (padEll a D '' (s : Set (Fin D))) = ⊤ := by
  classical
  let : NeZero a := ⟨Nat.ne_of_gt ha⟩
  obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq hs
  let e : Fin a ≃ ↥T := Fintype.equivOfCardEq (by simpa using hTc.symm)
  let f : Fin a → ℂ := fun i => ((e i).val.val : ℂ)
  have hf : Function.Injective f := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    apply Fin.ext
    change ((e i).val.val : ℂ) = ((e j).val.val : ℂ) at hij
    exact_mod_cast hij
  have hdet : (Matrix.vandermonde f).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun h => (ne_of_gt (Finset.mem_Ioi.mp hj)) (hf h))
  have htop := (Matrix.linearIndependent_rows_of_det_ne_zero hdet
    ).span_eq_top_of_card_eq_finrank (by simp)
  apply top_unique
  rw [← htop]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨(e i).val, hTs (e i).property, rfl⟩

private theorem pad_color_row {a b D : ℕ} [NeZero D]
    {E : Type*} [AddCommGroup E] [Module ℂ E] (ell : Fin D → E)
    (hcurve : ∀ s : Finset (Fin D), a ≤ s.card → Submodule.span ℂ (ell '' (s : Set _)) = ⊤)
    (v : Fin b → E) (W : Submodule ℂ (SymPow b E)) (hv : symMonomial b E v ∉ W)
    (T : Finset (Fin b)) (hT : a + T.card ≤ D + 1) :
    ∃ (z : Fin b → E) (f : Fin b → Fin D), symMonomial b E z ∉ W ∧
      (∀ j, j ∉ T → z j = v j) ∧ (∀ j ∈ T, z j = ell (f j)) ∧
      Set.InjOn f (T : Set (Fin b)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨v, fun _ => 0, hv, by simp, by simp, by simp⟩
  | @insert j s hj ih =>
    simp only [Finset.card_insert_of_notMem hj] at hT
    obtain ⟨z, f, hz, ho, he, hi⟩ := ih (by omega)
    have hcard : a ≤ (s.image f)ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injOn hi]
      omega
    have hm : z j ∈ Submodule.span ℂ (ell '' (↑(s.image f)ᶜ : Set (Fin D))) := by
      rw [hcurve _ hcard]; trivial
    obtain ⟨_, ⟨t, ht, rfl⟩, hw⟩ := pad_one_replacement W (padSlot b E z j) _ hm
      (by simpa using hz)
    have htn : t ∉ s.image f := Finset.mem_compl.mp ht
    refine ⟨Function.update z j (ell t), Function.update f j t, hw, ?_, ?_, ?_⟩
    · intro k hk
      have hkj : k ≠ j := fun h => hk (h ▸ Finset.mem_insert_self _ _)
      rw [Function.update_of_ne hkj]
      exact ho k (fun h => hk (Finset.mem_insert_of_mem h))
    · intro k hk
      by_cases hkj : k = j
      · subst k; simp
      · simpa [Function.update_of_ne hkj] using he k ((Finset.mem_insert.mp hk).resolve_left hkj)
    · intro k hk l hl hkl
      by_cases hkj : k = j
      · subst k
        by_cases hlj : l = j
        · exact hlj.symm
        · have hh : t = f l := by simpa [Function.update_of_ne hlj] using hkl
          exact (htn (Finset.mem_image.mpr
            ⟨l, (Finset.mem_insert.mp hl).resolve_left hlj, hh.symm⟩)).elim
      · by_cases hlj : l = j
        · subst l
          have hh : f k = t := by simpa [Function.update_of_ne hkj] using hkl
          exact (htn (Finset.mem_image.mpr
            ⟨k, (Finset.mem_insert.mp hk).resolve_left hkj, hh⟩)).elim
        · exact hi ((Finset.mem_insert.mp hk).resolve_left hkj)
            ((Finset.mem_insert.mp hl).resolve_left hlj)
            (by simpa [Function.update_of_ne hkj, Function.update_of_ne hlj] using hkl)

private theorem padArray_update {a b : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (x : Fin a → Fin b → E) (i : Fin a) (r : Fin b → E) :
    padArray (Function.update x i r) =
      padSlot a _ (fun k => symMonomial b E (x k)) i (symMonomial b E r) := by
  classical
  simp only [padArray, padSlot_apply]
  congr 1
  funext k
  by_cases hk : k = i
  · subst k; simp
  · simp [Function.update_of_ne hk]

private theorem pad_color_rows {a b D : ℕ} [NeZero D]
    {E : Type*} [AddCommGroup E] [Module ℂ E] (ell : Fin D → E)
    (hcurve : ∀ s : Finset (Fin D), a ≤ s.card → Submodule.span ℂ (ell '' (s : Set _)) = ⊤)
    (x : Fin a → Fin b → E) (U : Submodule ℂ (SymPow a (SymPow b E))) (hx : padArray x ∉ U)
    (T : Finset (Fin b)) (hT : a + T.card ≤ D + 1) :
    ∃ (y : Fin a → Fin b → E) (f : Fin a → Fin b → Fin D), padArray y ∉ U ∧
      (∀ i j, j ∉ T → y i j = x i j) ∧ (∀ i j, j ∈ T → y i j = ell (f i j)) ∧
      ∀ i, Set.InjOn (f i) (T : Set (Fin b)) := by
  classical
  have aux (A : Finset (Fin a)) : ∃ y : Fin a → Fin b → E, padArray y ∉ U ∧
      (∀ i j, j ∉ T → y i j = x i j) ∧ ∀ i ∈ A, ∃ f : Fin b → Fin D,
        (∀ j ∈ T, y i j = ell (f j)) ∧ Set.InjOn f (T : Set (Fin b)) := by
    induction A using Finset.induction_on with
    | empty => exact ⟨x, hx, by simp, by simp⟩
    | @insert i A hi ih =>
      obtain ⟨y, hy, ho, hf⟩ := ih
      let L := padSlot a _ (fun k => symMonomial b E (y k)) i
      have hw : symMonomial b E (y i) ∉ U.comap L := by
        change L (symMonomial b E (y i)) ∉ U
        simpa [L, padArray] using hy
      obtain ⟨z, f, hz, hzo, hze, hzi⟩ :=
        pad_color_row ell hcurve (y i) (U.comap L) hw T hT
      refine ⟨Function.update y i z, ?_, ?_, ?_⟩
      · rw [padArray_update]; exact hz
      · intro k j hj
        by_cases hk : k = i
        · subst k; simpa using (hzo j hj).trans (ho i j hj)
        · simpa [Function.update_of_ne hk] using ho k j hj
      · intro k hk
        by_cases hki : k = i
        · subst k; exact ⟨f, by simpa using hze, hzi⟩
        · simpa [Function.update_of_ne hki] using hf k ((Finset.mem_insert.mp hk).resolve_left hki)
  obtain ⟨y, hy, ho, hf⟩ := aux Finset.univ
  choose f he hi using fun i => hf i (Finset.mem_univ i)
  exact ⟨y, f, hy, ho, he, hi⟩

private theorem pad_common {a b : ℕ} (ha : 0 < a) (T : Finset (Fin b))
    (hT : T.card = a^2 - (a-1)) (f : Fin a → Fin b → Fin (a^2))
    (hf : ∀ i, Set.InjOn (f i) (T : Set (Fin b))) :
    ∃ t, ∀ i, ∃ j ∈ T, f i j = t := by
  classical
  let C (i : Fin a) := (T.image (f i))ᶜ
  have hc (i : Fin a) : (C i).card ≤ a-1 := by
    dsimp [C]
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injOn (hf i), hT]
    omega
  have hlt : (Finset.univ.biUnion C).card < a^2 := calc
    _ ≤ ∑ i : Fin a, (C i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin a, (a-1) := Finset.sum_le_sum (fun i _ => hc i)
    _ = a*(a-1) := by simp
    _ < a*a := Nat.mul_lt_mul_of_pos_left (by omega) ha
    _ = a^2 := by ring
  obtain ⟨t, ht⟩ : ∃ t, t ∉ Finset.univ.biUnion C := by
    by_contra! hall
    rw [Finset.eq_univ_of_forall hall] at hlt
    simp at hlt
  refine ⟨t, fun i => Finset.mem_image.mp ?_⟩
  by_contra hn
  exact ht (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_compl.mpr hn⟩)

private theorem pad_row_perm {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (e : Equiv.Perm (Fin n)) (v : Fin n → E) :
    symMonomial n E (fun j => v (e j)) = symMonomial n E v := by
  apply Subtype.ext
  exact Equiv.prod_comp e (fun j => SymmetricAlgebra.ι ℂ E (v j))

private theorem pad_step {a b : ℕ} (ha : 2 ≤ a) (J : Finset (Fin b)) (hJ : a^2 < J.card)
    (x : Fin a → Fin b → Fin a → ℂ) (c : Fin b → Fin (a^2))
    (U : Submodule ℂ (SymPow a (SymPow b (Fin a → ℂ)))) (hx : padArray x ∉ U)
    (hc : ∀ i j, j ∉ J → x i j = padEll a (a^2) (c j)) :
    ∃ (K : Finset (Fin b)) (y : Fin a → Fin b → Fin a → ℂ) (g : Fin b → Fin (a^2)),
      K.card < J.card ∧ padArray y ∉ U ∧ ∀ i j, j ∉ K → y i j = padEll a (a^2) (g j) := by
  classical
  have ha0 : 0 < a := by omega
  let : NeZero (a^2) := ⟨by positivity⟩
  have haa : a ≤ a^2 := by simpa [sq] using Nat.le_mul_of_pos_right a ha0
  obtain ⟨T, hTJ, hT⟩ := Finset.exists_subset_card_eq (show a^2 - (a-1) ≤ J.card by omega)
  obtain ⟨y, f, hy, ho, he, hi⟩ := pad_color_rows (padEll a (a^2)) (pad_curve_span ha0)
    x U hx T (by omega)
  obtain ⟨t, ht⟩ := pad_common ha0 T hT f hi
  choose q hqT hq using ht
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let z := fun i j => y i (Equiv.swap p (q i) j)
  have hz : padArray z = padArray y := by
    unfold padArray
    congr 1
    funext i
    exact pad_row_perm (Equiv.swap p (q i)) (y i)
  refine ⟨J.erase p, z, Function.update c p t, Finset.card_erase_lt_of_mem (hTJ hp),
    hz ▸ hy, ?_⟩
  intro i j hj
  by_cases hjp : j = p
  · subst j
    simpa [z, hq] using he i (q i) (hqT i)
  · have hn : j ∉ J := fun h => hj (Finset.mem_erase.mpr ⟨hjp, h⟩)
    have hnjq : j ≠ q i := by rintro rfl; exact hn (hTJ (hqT i))
    simpa [z, Equiv.swap_apply_of_ne_of_ne hjp hnjq, Function.update_of_ne hjp] using
      (ho i j (fun h => hn (hTJ h))).trans (hc i j hn)

private def padGood (a b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Set (SymPow a (SymPow b V)) :=
  {z | ∃ (x : Fin a → Fin b → V) (J S : Finset (Fin b)) (w : V),
      Disjoint J S ∧ (a - 1) * J.card ≤ S.card ∧
      (∀ j : Fin b, j ∉ J → ∀ i i' : Fin a, x i j = x i' j) ∧
      (∀ j ∈ S, ∀ i : Fin a, x i j = w) ∧ z = padArray x}

private theorem pad_finish {a b : ℕ} (ha : 2 ≤ a) (hb : a ^ 6 + 6 ≤ b)
    (J : Finset (Fin b)) (hJ : J.card ≤ a^2)
    (x : Fin a → Fin b → Fin a → ℂ) (c : Fin b → Fin (a^2))
    (hc : ∀ i j, j ∉ J → x i j = padEll a (a^2) (c j)) :
    padArray x ∈ padGood a b (Fin a → ℂ) := by
  classical
  have ha0 : 0 < a := by omega
  let : NeZero (a^2) := ⟨by positivity⟩
  have h1 : a^2*((a-1)*J.card) ≤ a^5 := calc
    _ ≤ a^2*(a*a^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) hJ)
    _ = _ := by ring
  have h2 : a^2 ≤ a^5 := Nat.pow_le_pow_right ha0 (by decide)
  have h3 : a^5 + a^5 ≤ a^6 := calc
    _ = a^5*2 := by omega
    _ ≤ a^5*a := Nat.mul_le_mul_left _ ha
    _ = _ := by ring
  have hnc : (Finset.univ : Finset (Fin (a^2))).card * ((a-1)*J.card) ≤ Jᶜ.card := by
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨t, _, ht⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (f := c)
    (fun j (_ : j ∈ Jᶜ) => Finset.mem_univ _) Finset.univ_nonempty hnc
  refine ⟨x, J, Jᶜ.filter (fun j => c j = t), padEll a (a^2) t, ?_, ht, ?_, ?_, rfl⟩
  · exact Finset.disjoint_left.mpr (fun j hj h => Finset.mem_compl.mp (Finset.mem_filter.mp h).1 hj)
  · exact fun j hj i i' => (hc i j hj).trans (hc i' j hj).symm
  · intro j hj i
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hj
    rw [hc i j (Finset.mem_compl.mp hm), he]

theorem padded_monomials_span (a b : ℕ) (ha : 2 ≤ a) (hb : a ^ 6 + 6 ≤ b) :
    let V := Fin a → ℂ
    Submodule.span ℂ {z : SymPow a (SymPow b V) |
      ∃ (x : Fin a → Fin b → V) (J S : Finset (Fin b)) (w : V),
        Disjoint J S ∧ (a - 1) * J.card ≤ S.card ∧
        (∀ j : Fin b, j ∉ J → ∀ i i' : Fin a, x i j = x i' j) ∧
        (∀ j ∈ S, ∀ i : Fin a, x i j = w) ∧
        z = symMonomial a (SymPow b V) (fun i => symMonomial b V (x i))} = ⊤ := by
  classical
  change Submodule.span ℂ (padGood a b (Fin a → ℂ)) = ⊤
  by_contra hn
  let U := Submodule.span ℂ (padGood a b (Fin a → ℂ))
  have aux (n : ℕ) : ∀ (J : Finset (Fin b)), J.card = n →
      ∀ (x : Fin a → Fin b → Fin a → ℂ) (c : Fin b → Fin (a^2)), padArray x ∉ U →
      (∀ i j, j ∉ J → x i j = padEll a (a^2) (c j)) → False := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro J hnJ x c hx hc
      by_cases hJ : J.card ≤ a^2
      · exact hx (Submodule.subset_span (pad_finish ha hb J hJ x c hc))
      · obtain ⟨K, y, g, hk, hy, hg⟩ := pad_step ha J (by omega) x c U hx hc
        exact ih K.card (by omega) K rfl y g hy hg
  obtain ⟨x, hx⟩ := pad_bad_array U hn
  have ha0 : 0 < a := by omega
  let : NeZero (a^2) := ⟨by positivity⟩
  exact aux _ Finset.univ rfl x (fun _ => 0) hx (by simp)

-- from e01/library/l03
namespace Transfer

universe v w

theorem generators (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W]
    (p : Submodule ℂ (SymPow n W)) (h : ∀ t, symMonomial n W t ∈ p) :
    ∀ z, z ∈ p := by
  have H : symPowSubmodule n W ≤ p.map (symPowSubmodule n W).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact ⟨symMonomial n W t, h t, rfl⟩
  intro z
  obtain ⟨x, hx, he⟩ := H z.property
  exact (Subtype.ext he : x = z) ▸ hx

theorem pureGenerators (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W]
    (p : Submodule ℂ (SymPow n W))
    (h : ∀ x : W, symMonomial n W (fun _ => x) ∈ p) : ∀ z, z ∈ p := by
  classical
  apply generators
  intro v
  let Q := p.map (symPowSubmodule n W).subtype
  let support (g : Fin n → Fin n) := Finset.univ.image g
  let term (g : Fin n → Fin n) := ∏ i, SymmetricAlgebra.ι ℂ W (v (g i))
  let C (s : Finset (Fin n)) := ∑ g : Fin n → Fin n with support g = s, term g
  have hall (s : Finset (Fin n)) : ∑ t ∈ s.powerset, C t ∈ Q := by
    change (∑ t ∈ s.powerset, ∑ g : Fin n → Fin n with support g = t, term g) ∈ Q
    rw [Finset.sum_fiberwise_eq_sum_filter]
    have he : symMonomialRaw n W (fun _ => ∑ j ∈ s, v j) =
        ∑ g : Fin n → Fin n with support g ∈ s.powerset, term g := by
      unfold symMonomialRaw
      simp only [map_sum]
      have hsum : ∑ j ∈ s, SymmetricAlgebra.ι ℂ W (v j) =
          ∑ j : Fin n, if j ∈ s then SymmetricAlgebra.ι ℂ W (v j) else 0 := by
        rw [← Finset.sum_filter]
        simp
      simp_rw [hsum]
      rw [Fintype.prod_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.prod_ite_zero]
      have hh : (∀ i ∈ (Finset.univ : Finset (Fin n)), g i ∈ s) ↔
          support g ∈ s.powerset := by simp [support, Finset.image_subset_iff]
      by_cases hm : support g ∈ s.powerset
      · rw [if_pos (hh.mpr hm), if_pos hm]
      · rw [if_neg (fun ht => hm (hh.mp ht)), if_neg hm]
    rw [← he]
    exact ⟨symMonomial n W (fun _ => ∑ j ∈ s, v j), h _, rfl⟩
  have hC (s : Finset (Fin n)) : C s ∈ Q := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have hs : s ∈ s.powerset := Finset.mem_powerset.mpr (by rfl)
      have hd : ∑ t ∈ s.powerset.erase s, C t ∈ Q := by
        apply Q.sum_mem
        intro t ht
        obtain ⟨hne, ht⟩ := Finset.mem_erase.mp ht
        exact ih t (lt_of_le_of_ne (Finset.mem_powerset.mp ht) hne)
      have hw := Q.sub_mem (hall s) hd
      rwa [← Finset.sum_erase_add _ _ hs, add_sub_cancel_left] at hw
  let U := (Finset.univ : Finset (Fin n → Fin n)).filter (fun g => support g = Finset.univ)
  have hc : U.card ≠ 0 := Finset.card_ne_zero.mpr ⟨id, by simp [U, support]⟩
  have hu (g : Fin n → Fin n) (hg : g ∈ U) : term g = symMonomialRaw n W v := by
    have hg' := (Finset.mem_filter.mp hg).2
    have sur : Function.Surjective g := by
      intro j
      have hj : j ∈ support g := hg' ▸ Finset.mem_univ j
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
      exact ⟨i, hi⟩
    exact (Equiv.ofBijective g (Finite.surjective_iff_bijective.mp sur)).prod_comp
      (fun i => SymmetricAlgebra.ι ℂ W (v i))
  have he : C Finset.univ = (U.card : ℂ) • symMonomialRaw n W v := by
    change ∑ g ∈ U, term g = _
    rw [Finset.sum_congr rfl hu, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hw := hC Finset.univ
  rw [he] at hw
  have hm := (Q.smul_mem_iff (show (U.card : ℂ) ≠ 0 by exact_mod_cast hc)).mp hw
  obtain ⟨x, hx, heq⟩ := hm
  exact (Subtype.ext heq : x = symMonomial n W v) ▸ hx

theorem slots (n : ℕ) {X : Type w} {W : Type u} {Z : Type v}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (g : X → W)
    (hg : ∀ q : Submodule ℂ W, (∀ x, g x ∈ q) → ∀ y, y ∈ q)
    (f : MultilinearMap ℂ (fun _ : Fin n => W) Z) (p : Submodule ℂ Z)
    (h : ∀ t : Fin n → X, f (fun i => g (t i)) ∈ p) : ∀ t, f t ∈ p := by
  classical
  have H (s : Finset (Fin n)) :
      ∀ t : Fin n → W, (∀ i, i ∉ s → t i ∈ Set.range g) → f t ∈ p := by
    induction s using Finset.induction_on with
    | empty =>
      intro t ht
      choose x hx using fun i => ht i (by simp)
      exact (funext hx : (fun i => g (x i)) = t) ▸ h x
    | @insert j s hj ih =>
      intro t ht
      have hh : t j ∈ p.comap (f.toLinearMap t j) := by
        apply hg
        intro x
        change f (Function.update t j (g x)) ∈ p
        apply ih
        intro i hi
        by_cases hij : i = j
        · subst i
          simpa using (Set.mem_range_self x : g x ∈ Set.range g)
        · rw [Function.update_of_ne hij]
          exact ht i (by simp [hij, hi])
      change f (Function.update t j (t j)) ∈ p at hh
      simpa using hh
  intro t
  exact H Finset.univ t (by simp)

noncomputable def monoML (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W] :
    MultilinearMap ℂ (fun _ : Fin n => W) (SymPow n W) :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ W)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ W))).codRestrict (symPowSubmodule n W)
      (fun t => (symMonomial n W t).property)

theorem monoML_apply (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W]
    (t : Fin n → W) : monoML n W t = symMonomial n W t := rfl

noncomputable def induced (n : ℕ) {W : Type u} {Z : Type v}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z] (f : W →ₗ[ℂ] Z) :
    SymPow n W →ₗ[ℂ] SymPow n Z := by
  let F := SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ Z).comp f)
  have H : symPowSubmodule n W ≤ (symPowSubmodule n Z).comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    change F (∏ i, SymmetricAlgebra.ι ℂ W (t i)) ∈ symPowSubmodule n Z
    simp only [F, map_prod, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
    exact (symMonomial n Z (fun i => f (t i))).property
  exact ((F.toLinearMap).domRestrict (symPowSubmodule n W)).codRestrict
    (symPowSubmodule n Z) (fun x => H x.property)

@[simp] theorem induced_mono (n : ℕ) {W : Type u} {Z : Type v}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z] (f : W →ₗ[ℂ] Z)
    (t : Fin n → W) :
    induced n f (symMonomial n W t) = symMonomial n Z (fun i => f (t i)) := by
  apply Subtype.ext
  change (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ Z).comp f))
    (∏ i, SymmetricAlgebra.ι ℂ W (t i)) = ∏ i, SymmetricAlgebra.ι ℂ Z (f (t i))
  simp

theorem natural (a b : ℕ) {W : Type u} {Z : Type v}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z] (f : W →ₗ[ℂ] Z)
    {μW : SymPow b (SymPow a W) →ₗ[ℂ] SymPow a (SymPow b W)}
    {μZ : SymPow b (SymPow a Z) →ₗ[ℂ] SymPow a (SymPow b Z)}
    (hW : IsCanonicalMap a b W μW) (hZ : IsCanonicalMap a b Z μZ)
    (x : SymPow b (SymPow a W)) :
    μZ (induced b (induced a f) x) = induced a (induced b f) (μW x) := by
  let L := μZ.comp (induced b (induced a f))
  let R := (induced a (induced b f)).comp μW
  change x ∈ L.eqLocus R
  refine generators b (SymPow a W) _ ?_ x
  intro t
  refine slots b (symMonomial a W) (generators a W) (monoML b (SymPow a W)) _ ?_ t
  intro v
  rw [LinearMap.mem_eqLocus]
  simp only [monoML_apply, L, R, LinearMap.comp_apply, induced_mono]
  rw [hW v, hZ (fun j i => f (v j i))]
  simp [canonicalFormula]

end Transfer

theorem surjective_of_surjective_on_fin (a b : ℕ)
    (μ₀ : SymPow b (SymPow a (Fin a → ℂ)) →ₗ[ℂ] SymPow a (SymPow b (Fin a → ℂ)))
    (h₀ : IsCanonicalMap a b (Fin a → ℂ) μ₀) (hs₀ : Function.Surjective μ₀)
    (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) : Function.Surjective μ := by
  classical
  intro y
  change y ∈ LinearMap.range μ
  refine Transfer.generators a (SymPow b V) _ ?_ y
  intro t
  refine Transfer.slots a (fun x : V => symMonomial b V (fun _ => x))
    (Transfer.pureGenerators b V) (Transfer.monoML a (SymPow b V)) _ ?_ t
  intro w
  let B := Pi.basisFun ℂ (Fin a)
  let f := B.constr ℂ w
  obtain ⟨z, hz⟩ := hs₀ (symMonomial a (SymPow b (Fin a → ℂ))
    (fun i => symMonomial b (Fin a → ℂ) (fun _ => B i)))
  refine ⟨Transfer.induced b (Transfer.induced a f) z, ?_⟩
  rw [Transfer.natural a b f h₀ hμ, hz]
  simp [Transfer.monoML_apply, f, Module.Basis.constr_basis]

open scoped BigOperators

namespace Decode
noncomputable section

private abbrev R (a d : ℕ) := MvPolynomial (Fin a × Fin d) ℂ
private abbrev Ex (a d : ℕ) := (Fin a × Fin d) →₀ ℕ

private def atom {a d : ℕ} (i : Fin a) : Option (Fin d) → R a d
  | none => 1
  | some l => MvPolynomial.X (i, l)

private def tick {a d : ℕ} (i : Fin a) : Option (Fin d) → Ex a d
  | none => 0
  | some l => Finsupp.single (i,l) 1

private theorem atom_eq {a d : ℕ} (i : Fin a) (l : Option (Fin d)) :
    atom i l = MvPolynomial.monomial (tick i l) 1 := by
  cases l <;> rfl

private theorem mono_prod {a d : ℕ} {I : Type*} (s : Finset I) (f : I → Ex a d) :
    (∏ i ∈ s, (MvPolynomial.monomial (f i) 1 : R a d)) =
      MvPolynomial.monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, MvPolynomial.monomial_mul]

private def exponent {a b d : ℕ} (K : Finset (Fin b))
    (c : Fin a → Fin b → Option (Fin d)) : Ex a d :=
  ∑ i, ∑ h ∈ K, tick i (c i h)

private def word {a b d : ℕ} (K : Finset (Fin b))
    (c : Fin a → Fin b → Option (Fin d)) : R a d :=
  ∏ i, ∏ h ∈ K, atom i (c i h)

private theorem word_eq {a b d : ℕ} (K : Finset (Fin b))
    (c : Fin a → Fin b → Option (Fin d)) :
    word K c = MvPolynomial.monomial (exponent K c) 1 := by
  simp only [word, atom_eq, mono_prod, exponent]

private theorem tick_apply {a d : ℕ} (i k : Fin a) (l : Option (Fin d)) (j : Fin d) :
    tick i l (k,j) = if i = k then (if l = some j then 1 else 0) else 0 := by
  classical
  cases l with
  | none => simp [tick]
  | some t =>
    by_cases h : i = k <;> by_cases ht : t = j <;> simp [tick, h, ht]

private theorem exponent_apply {a b d : ℕ} (K : Finset (Fin b))
    (c : Fin a → Fin b → Option (Fin d)) (i : Fin a) (j : Fin d) :
    exponent K c (i,j) = (K.filter (fun h => c i h = some j)).card := by
  classical
  simp only [exponent, Finsupp.finsetSum_apply, tick_apply]
  calc
    _ = ∑ k : Fin a, if k = i then
          (K.filter (fun h => c k h = some j)).card else 0 := by
            apply Finset.sum_congr rfl
            intro k _
            by_cases h : k = i <;> simp [h, Finset.sum_boole]
    _ = _ := by simp

private theorem row_decode {a b d : ℕ} {A : Type*} [CommMonoid A]
    (K : Finset (Fin b)) (c : Fin a → Fin b → Option (Fin d))
    (v : Fin d → A) (w : A) (i : Fin a) :
    w ^ (K.card - ∑ j, exponent K c (i,j)) * ∏ j, v j ^ exponent K c (i,j) =
      ∏ h ∈ K, (c i h).elim w v := by
  classical
  let N (o : Option (Fin d)) := (K.filter (fun h => c i h = o)).card
  have hn : N none + ∑ j, N (some j) = K.card := by
    simpa [N, Fintype.sum_option] using
      Finset.sum_fiberwise K (c i) (fun _ => (1 : ℕ))
  have hs : K.card - ∑ j, N (some j) = N none := by omega
  simp_rw [exponent_apply]
  change w ^ (K.card - ∑ j, N (some j)) * ∏ j, v j ^ N (some j) = _
  rw [hs]
  calc
    _ = ∏ o : Option (Fin d), (o.elim w v) ^ N o := by
      rw [Fintype.prod_option]; rfl
    _ = ∏ o : Option (Fin d), ∏ h ∈ K.filter (fun h => c i h = o), (c i h).elim w v := by
      apply Finset.prod_congr rfl
      intro o _
      change _ ^ (K.filter _).card = _
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro h hh
      rw [(Finset.mem_filter.mp hh).2]
    _ = _ := Finset.prod_fiberwise K (c i) _

variable {a b d : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]

private def fill (K : Finset (Fin b)) (v : Fin d → V) (w : V) (t : Fin b → V)
    (c : Fin a → Fin b → Option (Fin d)) (i : Fin a) (h : Fin b) : V :=
  if h ∈ K then (c i h).elim w v else t h

private def rawRow (K : Finset (Fin b)) (v : Fin d → V) (w : V) (t : Fin b → V)
    (n : Ex a d) (i : Fin a) : SymmetricAlgebra ℂ V :=
  (SymmetricAlgebra.ι ℂ V w) ^ (K.card - ∑ j, n (i,j)) *
    (∏ j, (SymmetricAlgebra.ι ℂ V (v j)) ^ n (i,j)) *
    ∏ h ∈ Kᶜ, SymmetricAlgebra.ι ℂ V (t h)

private theorem rawRow_exp (K : Finset (Fin b)) (v : Fin d → V) (w : V) (t : Fin b → V)
    (c : Fin a → Fin b → Option (Fin d)) (i : Fin a) :
    rawRow K v w t (exponent K c) i = symMonomialRaw b V (fill K v w t c i) := by
  classical
  unfold rawRow symMonomialRaw
  rw [row_decode K c (fun j => SymmetricAlgebra.ι ℂ V (v j)) (SymmetricAlgebra.ι ℂ V w) i,
    ← Finset.prod_mul_prod_compl K (fun h => SymmetricAlgebra.ι ℂ V (fill K v w t c i h))]
  congr 1
  · apply Finset.prod_congr rfl
    intro h hh
    cases he : c i h <;> simp [fill, hh, he]
  · apply Finset.prod_congr rfl
    intro h hh
    simp [fill, Finset.mem_compl.mp hh]

private def pack (b : ℕ) (z : SymmetricAlgebra ℂ V) : SymPow b V := by
  classical
  exact if h : z ∈ symPowSubmodule b V then ⟨z,h⟩ else 0

private theorem pack_mono (y : Fin b → V) :
    pack b (symMonomialRaw b V y) = symMonomial b V y := by
  unfold pack
  split
  · rfl
  · rename_i h
    exact (h (symMonomial b V y).property).elim

private def polyLin {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (f : Ex a d → Z) :
    R a d →ₗ[ℂ] Z :=
  (MvPolynomial.basisMonomials (Fin a × Fin d) ℂ).constr ℂ f

private theorem polyLin_mono {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (f : Ex a d → Z) (n : Ex a d) :
    polyLin f (MvPolynomial.monomial n 1) = f n := by
  let B := MvPolynomial.basisMonomials (Fin a × Fin d) ℂ
  have h : B n = MvPolynomial.monomial n 1 := rfl
  rw [← h]
  change B.constr ℂ f (B n) = f n
  simp

private def decode (K : Finset (Fin b)) (v : Fin d → V) (w : V) (t : Fin b → V) :
    R a d →ₗ[ℂ] SymPow a (SymPow b V) :=
  polyLin (fun n => symMonomial a (SymPow b V) (fun i => pack b (rawRow K v w t n i)))

private theorem decode_word (K : Finset (Fin b)) (v : Fin d → V) (w : V) (t : Fin b → V)
    (c : Fin a → Fin b → Option (Fin d)) :
    decode K v w t (word K c) =
      symMonomial a (SymPow b V) (fun i => symMonomial b V (fill K v w t c i)) := by
  rw [word_eq, decode, polyLin_mono]
  simp only [rawRow_exp, pack_mono]

private def col (g : Fin a → Option (Fin d)) : R a d :=
  ∑ σ : Equiv.Perm (Fin a), ∏ i, atom (σ i) (g i)

private def flipPerm (a : ℕ) : Equiv.Perm (Equiv.Perm (Fin a)) where
  toFun σ := σ.symm
  invFun σ := σ.symm
  left_inv _ := rfl
  right_inv _ := rfl

private theorem col_alt (g : Fin a → Option (Fin d)) :
    col g = ∑ σ : Equiv.Perm (Fin a), ∏ i, atom i (g (σ i)) := by
  apply Fintype.sum_equiv (flipPerm a)
  intro σ
  change (∏ i, atom (σ i) (g i)) = ∏ i, atom i (g (σ.symm i))
  simpa using Equiv.prod_comp σ (fun i => atom i (g (σ.symm i)))

private theorem prod_col (K : Finset (Fin b)) (g : Fin b → Fin a → Option (Fin d))
    (hg : ∀ h, h ∉ K → ∀ i, g h i = none) :
    (∏ h, col (g h)) = ∑ σ : Fin b → Equiv.Perm (Fin a),
      word K (fun i h => g h (σ h i)) := by
  classical
  simp_rw [col_alt]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  symm
  apply Finset.prod_subset (Finset.subset_univ K)
  intro h _ hnot
  simp [hg h hnot, atom]

private theorem full_range (K : Finset (Fin b)) (v : Fin d → V) (w : V) (t : Fin b → V)
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) (hμ : IsCanonicalMap a b V μ)
    (g : Fin b → Fin a → Option (Fin d)) (hg : ∀ h, h ∉ K → ∀ i, g h i = none) :
    decode K v w t (∏ h, col (g h)) ∈ LinearMap.range μ := by
  classical
  let y (h : Fin b) (i : Fin a) := if h ∈ K then (g h i).elim w v else t h
  have hn : ((a.factorial : ℂ) ^ b) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero a)
  refine ⟨((a.factorial : ℂ) ^ b) •
    symMonomial b (SymPow a V) (fun h => symMonomial a V (y h)), ?_⟩
  rw [map_smul, hμ y, prod_col K g hg, map_sum]
  simp only [canonicalFormula, smul_smul, mul_inv_cancel₀ hn, one_smul, decode_word] <;> rfl

private theorem active_range (K : Finset (Fin b)) (e : Fin d ≃ ↥K)
    (v : Fin d → V) (w : V) (t : Fin b → V)
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) (hμ : IsCanonicalMap a b V μ)
    (C : Fin d → Fin a → Option (Fin d)) :
    decode K v w t (∏ j, col (C j)) ∈ LinearMap.range μ := by
  classical
  let g (h : Fin b) : Fin a → Option (Fin d) :=
    if hh : h ∈ K then C (e.symm ⟨h,hh⟩) else fun _ => none
  have hg (h : Fin b) (hh : h ∉ K) (i : Fin a) : g h i = none := by simp [g, hh]
  have hK : (∏ h ∈ K, col (g h)) = ∏ j, col (C j) := calc
    _ = ∏ h : ↥K, col (g h.val) := Finset.prod_subtype K (fun _ => Iff.rfl) _
    _ = _ := by
      rw [← Equiv.prod_comp e (fun h : ↥K => col (g h.val))]
      simp [g]
  let q : ℂ := (a.factorial : ℂ) ^ Kᶜ.card
  have hq : q ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero a)
  have hrest : (∏ h ∈ Kᶜ, col (g h)) = algebraMap ℂ (R a d) q := by
    calc
      _ = ∏ _h ∈ Kᶜ, (a.factorial : R a d) := by
        apply Finset.prod_congr rfl
        intro h hh
        simp [col, hg h (Finset.mem_compl.mp hh), atom, Fintype.card_perm]
      _ = _ := by simp [q]
  have hprod : (∏ h, col (g h)) = q • (∏ j, col (C j)) := by
    rw [← Finset.prod_mul_prod_compl K, hK, hrest, Algebra.smul_def, mul_comm]
  have H := full_range K v w t μ hμ g hg
  rw [hprod, map_smul] at H
  exact ((LinearMap.range μ).smul_mem_iff hq).mp H

private def orbitCode (J : Finset (Fin b)) (e : Fin d ≃ Fin a × ↥J)
    (σ : Equiv.Perm (Fin a)) (i : Fin a) (h : Fin b) : Option (Fin d) :=
  if hh : h ∈ J then some (e.symm (σ.symm i, ⟨h,hh⟩)) else none

private theorem orbit_word (J K : Finset (Fin b)) (hJK : J ⊆ K)
    (e : Fin d ≃ Fin a × ↥J) (σ : Equiv.Perm (Fin a)) :
    (∏ l : Fin d, (MvPolynomial.X (σ (e l).1,l) : R a d)) =
      word K (orbitCode J e σ) := by
  classical
  calc
    _ = ∏ p : Fin a × ↥J, (MvPolynomial.X (σ p.1, e.symm p) : R a d) := by
      simpa only [Equiv.symm_apply_apply] using
        Equiv.prod_comp e (fun p => (MvPolynomial.X (σ p.1,e.symm p) : R a d))
    _ = ∏ k : Fin a, ∏ h : ↥J, (MvPolynomial.X (σ k,e.symm (k,h)) : R a d) :=
      Fintype.prod_prod_type _
    _ = ∏ i : Fin a, ∏ h : ↥J, (MvPolynomial.X (i,e.symm (σ.symm i,h)) : R a d) := by
      simpa only [Equiv.symm_apply_apply] using Equiv.prod_comp σ
        (fun i => ∏ h : ↥J, (MvPolynomial.X (i,e.symm (σ.symm i,h)) : R a d))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      calc
        _ = ∏ h : ↥J, atom i (orbitCode J e σ i h.val) := by simp [orbitCode, atom]
        _ = ∏ h ∈ J, atom i (orbitCode J e σ i h) := by
          symm
          exact Finset.prod_subtype J (fun _ => Iff.rfl)
            (fun h : Fin b => atom i (orbitCode J e σ i h))
        _ = _ := by
          apply Finset.prod_subset hJK
          intro h _ hnot
          simp [orbitCode, hnot, atom]

private theorem orbit_target (x : Fin a → Fin b → V) (J K : Finset (Fin b))
    (hJK : J ⊆ K) (e : Fin d ≃ Fin a × ↥J) (w : V) (t : Fin b → V)
    (hw : ∀ i h, h ∈ K → h ∉ J → x i h = w)
    (ht : ∀ i h, h ∉ K → x i h = t h) (σ : Equiv.Perm (Fin a)) :
    decode K (fun l => x (e l).1 (e l).2.val) w t
        (∏ l : Fin d, (MvPolynomial.X (σ (e l).1,l) : R a d)) =
      symMonomial a (SymPow b V) (fun i => symMonomial b V (x i)) := by
  classical
  rw [orbit_word J K hJK e σ, decode_word]
  have hf (i : Fin a) : fill K (fun l => x (e l).1 (e l).2.val) w t (orbitCode J e σ) i =
      x (σ.symm i) := by
    funext h
    by_cases hj : h ∈ J
    · simp [fill, hJK hj, orbitCode, hj]
    · by_cases hk : h ∈ K
      · simp [fill, hk, orbitCode, hj, hw _ _ hk hj]
      · simp [fill, hk, ht _ _ hk]
  simp_rw [hf]
  apply Subtype.ext
  exact Equiv.prod_comp σ.symm
    (fun i => SymmetricAlgebra.ι ℂ (SymPow b V) (symMonomial b V (x i)))

theorem padded_mem_range (ha : 2 ≤ a)
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) (hμ : IsCanonicalMap a b V μ)
    (x : Fin a → Fin b → V) (J S : Finset (Fin b)) (w : V)
    (hJS : Disjoint J S) (hcard : (a - 1) * J.card ≤ S.card)
    (hc : ∀ j : Fin b, j ∉ J → ∀ i i' : Fin a, x i j = x i' j)
    (hw : ∀ j ∈ S, ∀ i : Fin a, x i j = w) :
    symMonomial a (SymPow b V) (fun i => symMonomial b V (x i)) ∈ LinearMap.range μ := by
  classical
  obtain ⟨S', hs'S, hs'⟩ := Finset.exists_subset_card_eq hcard
  have hdis : Disjoint J S' := hJS.mono_right hs'S
  let K := J ∪ S'
  let d := a * J.card
  have hK : K.card = d := by
    change (J ∪ S').card = a * J.card
    rw [Finset.card_union_of_disjoint hdis, hs']
    calc
      _ = ((a-1)+1)*J.card := by ring
      _ = _ := by rw [show (a-1)+1 = a by omega]
  let eK : Fin d ≃ ↥K := Fintype.equivOfCardEq (by simp [hK])
  let e : Fin d ≃ Fin a × ↥J := Fintype.equivOfCardEq (by simp [d])
  let t (j : Fin b) := x (⟨0, by omega⟩ : Fin a) j
  let v (l : Fin d) := x (e l).1 (e l).2.val
  let L : R a d →ₗ[ℂ] SymPow a (SymPow b V) := decode K v w t
  have hJK : J ⊆ K := Finset.subset_union_left
  have hp : Submodule.span ℂ (Set.range (fun C : Fin d → Fin a → Option (Fin d) =>
      ∏ j, col (C j))) ≤ (LinearMap.range μ).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨C, rfl⟩
    exact active_range K eK v w t μ hμ C
  have hm := hp (orbit_sum_mem_column_span a d (fun l => (e l).1))
  change L (∑ σ : Equiv.Perm (Fin a), ∏ l : Fin d, (MvPolynomial.X (σ (e l).1,l) : R a d)) ∈
    LinearMap.range μ at hm
  have hterm (σ : Equiv.Perm (Fin a)) :
      L (∏ l : Fin d, (MvPolynomial.X (σ (e l).1,l) : R a d)) =
        symMonomial a (SymPow b V) (fun i => symMonomial b V (x i)) := by
    apply orbit_target x J K hJK e w t
    · intro i h hk hj
      exact hw h (hs'S ((Finset.mem_union.mp hk).resolve_left hj)) i
    · intro i h hk
      exact hc h (fun hj => hk (hJK hj)) i _
  simp only [map_sum, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin] at hm
  have hn : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  apply ((LinearMap.range μ).smul_mem_iff hn).mp
  simpa only [Nat.cast_smul_eq_nsmul] using hm

end
end Decode

theorem answer_P : P.{u} := by
  refine ⟨6, ?_⟩
  intro V _ _ _ a b ha hb
  obtain ⟨μ₀, h₀, _⟩ := canonical_existsUnique a b (Fin a → ℂ)
  obtain ⟨μ, hμ, uniq⟩ := canonical_existsUnique a b V
  refine ⟨μ, hμ, surjective_of_surjective_on_fin a b μ₀ h₀ ?_ V μ hμ, uniq⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← padded_monomials_span a b ha hb]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, J, S, w, hJS, hcard, hc, hw, rfl⟩
  exact Decode.padded_mem_range ha μ₀ h₀ x J S w hJS hcard hc hw


theorem check_answer_P : P := answer_P
#print axioms check_answer_P

end Problem
