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


universe v

open scoped TensorProduct

theorem symPow_induction {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (Q : SymPow n V → Prop) (hgen : ∀ v, Q (symMonomial n V v))
    (hzero : Q 0) (hadd : ∀ x y, Q x → Q y → Q (x + y))
    (hsmul : ∀ (c : ℂ) x, Q x → Q (c • x)) : ∀ x, Q x := by
  rintro ⟨x, hx⟩
  change x ∈ Submodule.span ℂ (Set.range (symMonomialRaw n V)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact hgen v
  | zero => exact hzero
  | add x y hx hy ihx ihy => exact hadd ⟨x, hx⟩ ⟨y, hy⟩ ihx ihy
  | smul c x hx ih => exact hsmul c ⟨x, hx⟩ ih

theorem symPow_tuple_induction {m n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (Q : (Fin m → SymPow n V) → Prop)
    (hgen : ∀ v : Fin m → Fin n → V, Q (fun i => symMonomial n V (v i)))
    (hzero : ∀ x i, Q (Function.update x i 0))
    (hadd : ∀ x i y z, Q (Function.update x i y) → Q (Function.update x i z) →
      Q (Function.update x i (y + z)))
    (hsmul : ∀ x i (c : ℂ) y, Q (Function.update x i y) →
      Q (Function.update x i (c • y))) : ∀ x, Q x := by
  classical
  suffices H : ∀ (s : Finset (Fin m)) (x : Fin m → SymPow n V),
      (∀ i, i ∉ s → ∃ v, x i = symMonomial n V v) → Q x by
    exact fun x => H Finset.univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    choose v hv using fun i => hx i (by simp)
    rw [show x = (fun i => symMonomial n V (v i)) from funext hv]
    exact hgen v
  | @insert i s hi ih =>
    intro x hx
    suffices H : ∀ t, Q (Function.update x i t) by simpa using H (x i)
    apply symPow_induction _ _ (hzero x i) (hadd x i) (hsmul x i)
    intro v
    apply ih
    intro j hj
    by_cases h : j = i
    · subst j
      exact ⟨v, by simp⟩
    · simpa [Function.update_of_ne h] using hx j (by simp [h, hj])

noncomputable def symMonomialML (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymPow n V) :=
  ((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ V)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ V)).codRestrict (symPowSubmodule n V)
      (fun x => (symMonomial n V x).property)

theorem nested_ext {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    {W : Type v} [AddCommGroup W] [Module ℂ W]
    {F G : SymPow b (SymPow a V) →ₗ[ℂ] W}
    (h : ∀ x : Fin b → Fin a → V,
      F (symMonomial b (SymPow a V) (fun j => symMonomial a V (x j))) =
      G (symMonomial b (SymPow a V) (fun j => symMonomial a V (x j)))) : F = G := by
  apply LinearMap.ext
  apply symPow_induction (fun z => F z = G z)
  · let M := symMonomialML b (SymPow a V)
    change ∀ x, F (M x) = G (M x)
    apply symPow_tuple_induction
    · exact h
    · intro x i
      simp only [M.map_update_zero, map_zero]
    · intro x i y z hy hz
      simp only [M.map_update_add, map_add, hy, hz]
    · intro x i c y hy
      simp only [M.map_update_smul, map_smul, hy]
  · simp
  · intro x y hx hy
    simp [hx, hy]
  · intro c x hx
    simp [hx]

theorem canonical_unique {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    {μ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)}
    (hμ : IsCanonicalMap a b V μ) (hν : IsCanonicalMap a b V ν) : μ = ν :=
  nested_ext fun x => (hμ x).trans (hν x).symm

theorem bp_row_map {a : ℕ} {V A : Type u} [AddCommGroup V] [Module ℂ V]
    [CommRing A] [Algebra ℂ A] (φ : Fin a → V →ₗ[ℂ] A) :
    ∃ L : SymPow a V →ₗ[ℂ] A, ∀ x : Fin a → V,
      L (symMonomial a V x) = ∑ σ : Equiv.Perm (Fin a), ∏ i, φ i (x (σ i)) := by
  classical
  let img (f : Fin a → Fin a) := Finset.univ.image f
  let val (x : Fin a → V) (f : Fin a → Fin a) := ∏ j, φ (f j) (x j)
  let fiber (s : Finset (Fin a)) (x : Fin a → V) :=
    ∑ f : Fin a → Fin a with img f = s, val x f
  let base (s : Finset (Fin a)) : SymPow a V →ₗ[ℂ] A :=
    (SymmetricAlgebra.lift (∑ i ∈ s, φ i)).toLinearMap.comp (symPowSubmodule a V).subtype
  have total (s : Finset (Fin a)) (x : Fin a → V) :
      ∑ t ∈ s.powerset, fiber t x = base s (symMonomial a V x) := by
    let T := Fintype.piFinset (fun _ : Fin a => s)
    have hT (f : Fin a → Fin a) : f ∈ T ↔ img f ⊆ s := by
      simp [T, img, Fintype.mem_piFinset, Finset.image_subset_iff]
    have hf (t : Finset (Fin a)) (ht : t ∈ s.powerset) :
        fiber t x = ∑ f ∈ T with img f = t, val x f := by
      unfold fiber
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT]
      exact ⟨fun he => ⟨he ▸ Finset.mem_powerset.mp ht, he⟩, And.right⟩
    calc
      _ = ∑ t ∈ s.powerset, ∑ f ∈ T with img f = t, val x f := Finset.sum_congr rfl hf
      _ = ∑ f ∈ T, val x f := Finset.sum_fiberwise_of_maps_to
        (fun f hf => Finset.mem_powerset.mpr ((hT f).mp hf)) (val x)
      _ = _ := by
        change _ = (SymmetricAlgebra.lift (∑ i ∈ s, φ i)) (∏ j, SymmetricAlgebra.ι ℂ V (x j))
        simp only [map_prod, SymmetricAlgebra.lift_ι_apply, LinearMap.sum_apply]
        exact (Finset.prod_univ_sum (fun _ : Fin a => s) (fun j i => φ i (x j))).symm
  have part (s : Finset (Fin a)) :
      ∃ L : SymPow a V →ₗ[ℂ] A, ∀ x, L (symMonomial a V x) = fiber s x := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      let F (t : Finset (Fin a)) : SymPow a V →ₗ[ℂ] A :=
        if ht : t ⊂ s then (ih t ht).choose else 0
      refine ⟨base s - ∑ t ∈ s.powerset.erase s, F t, ?_⟩
      intro x
      have hh : ∑ t ∈ s.powerset.erase s, F t (symMonomial a V x) =
          ∑ t ∈ s.powerset.erase s, fiber t x := by
        apply Finset.sum_congr rfl
        intro t ht
        obtain ⟨hne, ht⟩ := Finset.mem_erase.mp ht
        have hlt : t ⊂ s := lt_of_le_of_ne (Finset.mem_powerset.mp ht) hne
        simpa only [F, dif_pos hlt] using (ih t hlt).choose_spec x
      simp only [LinearMap.sub_apply, LinearMap.sum_apply, hh, ← total]
      rw [← Finset.sum_erase_add s.powerset (fun t => fiber t x) (show s ∈ s.powerset by simp)]
      abel
  obtain ⟨L, hL⟩ := part Finset.univ
  refine ⟨L, fun x => ?_⟩
  rw [hL]
  symm
  unfold fiber
  apply Finset.sum_bij (fun (σ : Equiv.Perm (Fin a)) _ => (σ.symm : Fin a → Fin a))
  · intro σ _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Finset.eq_univ_of_forall (fun i => ?_)⟩
    exact Finset.mem_image.mpr ⟨σ i, Finset.mem_univ _, σ.symm_apply_apply i⟩
  · intro σ _ τ _ h
    have e : σ.symm = τ.symm := DFunLike.ext' h
    simpa using congrArg (fun π : Equiv.Perm (Fin a) => π.symm) e
  · intro f hf
    have himg := (Finset.mem_filter.mp hf).2
    have hsurj : Function.Surjective f := by
      intro i
      have hi : i ∈ img f := by rw [himg]; simp
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact ⟨j, hj⟩
    let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
    exact ⟨e.symm, Finset.mem_univ _, rfl⟩
  · intro σ _
    change (∏ i, φ i (x (σ i))) = ∏ j, φ (σ.symm j) (x j)
    simpa only [Equiv.symm_apply_apply] using
      (Equiv.prod_comp σ (fun j => φ (σ.symm j) (x j)))

theorem bp_canonical_from_decoder {a b : ℕ} {V A : Type u} [AddCommGroup V] [Module ℂ V]
    [CommRing A] [Algebra ℂ A] (φ : Fin a → V →ₗ[ℂ] A)
    (D : A →ₗ[ℂ] SymPow a (SymPow b V))
    (hD : ∀ x : Fin a → Fin b → V, D (∏ i, ∏ j, φ i (x i j)) =
      symMonomial a (SymPow b V) (fun i => symMonomial b V (x i))) :
    ∃ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ := by
  classical
  obtain ⟨L, hL⟩ := bp_row_map φ
  let G := SymmetricAlgebra.lift L
  let H := D.comp (G.toLinearMap.comp (symPowSubmodule b (SymPow a V)).subtype)
  refine ⟨((a.factorial : ℂ) ^ b)⁻¹ • H, ?_⟩
  intro x
  change ((a.factorial : ℂ) ^ b)⁻¹ •
    D (G (∏ j, SymmetricAlgebra.ι ℂ _ (symMonomial a V (x j)))) = _
  unfold canonicalFormula
  congr 1
  simp only [G, map_prod, SymmetricAlgebra.lift_ι_apply, hL, Fintype.prod_sum, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_comm]
  exact hD (fun i j => x j (σ j i))

theorem bp_product_decoder (B C : Type u) [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C]
    (p : B →ₗ[ℂ] C) (n : ℕ) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra ℂ A) (g : Fin n → B →ₐ[ℂ] A)
      (D : A →ₗ[ℂ] C), ∀ x : Fin n → B, D (∏ i, g i (x i)) = ∏ i, p (x i) := by
  classical
  induction n with
  | zero =>
    exact ⟨C, inferInstance, inferInstance, Fin.elim0, LinearMap.id, by simp⟩
  | succ n ih =>
    obtain ⟨A, iA, iAlg, g, D, hD⟩ := ih
    let l : B →ₐ[ℂ] B ⊗[ℂ] A := Algebra.TensorProduct.includeLeft
    let r : A →ₐ[ℂ] B ⊗[ℂ] A := Algebra.TensorProduct.includeRight
    refine ⟨B ⊗[ℂ] A, inferInstance, inferInstance, Fin.cons l (fun i => r.comp (g i)),
      (LinearMap.mul' ℂ C).comp (TensorProduct.map p D), ?_⟩
    intro x
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => p (x i))]
    simp only [Fin.cons_zero, Fin.cons_succ, AlgHom.comp_apply, ← map_prod]
    change (LinearMap.mul' ℂ C) ((TensorProduct.map p D) ((x 0 ⊗ₜ[ℂ] (1 : A)) *
      ((1 : B) ⊗ₜ[ℂ] (∏ i, g i (x i.succ))))) = _
    simp [Algebra.TensorProduct.tmul_mul_tmul, hD]

theorem bp_retraction {E : Type u} [AddCommGroup E] [Module ℂ E] (s : Submodule ℂ E) :
    ∃ p : E →ₗ[ℂ] s, ∀ x : s, p x = x := by
  obtain ⟨q, hq⟩ := s.exists_isCompl
  exact ⟨s.projectionOnto q hq, fun x => Submodule.linearProjOfIsCompl_apply_left hq x⟩

theorem bp_canonical_exists (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    ∃ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ := by
  classical
  obtain ⟨p, hp⟩ := bp_retraction (symPowSubmodule b V)
  obtain ⟨q, hq⟩ := bp_retraction (symPowSubmodule a (SymPow b V))
  let I := SymmetricAlgebra.ι ℂ (SymPow b V)
  obtain ⟨A, iA, iAlg, g, D, hD⟩ := bp_product_decoder _ _ (I.comp p) a
  apply bp_canonical_from_decoder (fun i => (g i).toLinearMap.comp (SymmetricAlgebra.ι ℂ V))
    (q.comp D)
  intro x
  change q (D (∏ i, ∏ j, g i (SymmetricAlgebra.ι ℂ V (x i j)))) = _
  simp only [← map_prod]
  rw [hD]
  change q (∏ i, I (p (symMonomialRaw b V (x i)))) = _
  have hx (i : Fin a) : p (symMonomialRaw b V (x i)) = symMonomial b V (x i) :=
    hp (symMonomial b V (x i))
  simp only [hx]
  exact hq (symMonomial a (SymPow b V) (fun i => symMonomial b V (x i)))

theorem canonical_existsUnique (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    ∃! μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ := by
  obtain ⟨μ, hμ⟩ := bp_canonical_exists a b V
  exact ⟨μ, hμ, fun _ hν => canonical_unique hν hμ⟩

section Map

variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

noncomputable def rawMap (f : V →ₗ[ℂ] W) :
    SymmetricAlgebra ℂ V →ₐ[ℂ] SymmetricAlgebra ℂ W :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ W).comp f)

theorem rawMap_gen (n : ℕ) (f : V →ₗ[ℂ] W) (x : Fin n → V) :
    rawMap f (symMonomialRaw n V x) = symMonomialRaw n W (fun i => f (x i)) := by
  simp [rawMap, symMonomialRaw, SymmetricAlgebra.lift_ι_apply]

noncomputable def symPowMap (n : ℕ) (f : V →ₗ[ℂ] W) : SymPow n V →ₗ[ℂ] SymPow n W :=
  ((rawMap f).toLinearMap.comp (symPowSubmodule n V).subtype).codRestrict _ (by
    apply symPow_induction (fun x => rawMap f x.val ∈ symPowSubmodule n W)
    · intro x
      change rawMap f (symMonomialRaw n V x) ∈ _
      rw [rawMap_gen]
      exact (symMonomial n W _).property
    · change rawMap f 0 ∈ _
      simp
    · intro x y hx hy
      change rawMap f (x.val + y.val) ∈ _
      exact (map_add (rawMap f) _ _).symm ▸ (symPowSubmodule n W).add_mem hx hy
    · intro c x hx
      change rawMap f (c • x.val) ∈ _
      rw [map_smul]
      exact (symPowSubmodule n W).smul_mem c hx)

theorem symPowMap_gen (n : ℕ) (f : V →ₗ[ℂ] W) (x : Fin n → V) :
    symPowMap n f (symMonomial n V x) = symMonomial n W (fun i => f (x i)) :=
  Subtype.ext (rawMap_gen n f x)

theorem canonical_natural {a b : ℕ} (f : V →ₗ[ℂ] W)
    {μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)}
    {ν : SymPow b (SymPow a W) →ₗ[ℂ] SymPow a (SymPow b W)}
    (hμ : IsCanonicalMap a b V μ) (hν : IsCanonicalMap a b W ν) :
    (symPowMap a (symPowMap b f)).comp μ = ν.comp (symPowMap b (symPowMap a f)) := by
  apply nested_ext
  intro x
  simp only [LinearMap.comp_apply, hμ x, symPowMap_gen]
  rw [hν (fun j i => f (x j i))]
  simp only [canonicalFormula, map_smul, map_sum, symPowMap_gen]

end Map

theorem pure_powers_generate_monomial {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (p : Submodule ℂ (SymPow n V))
    (h : ∀ w : V, symMonomial n V (fun _ => w) ∈ p)
    (x : Fin n → V) : symMonomial n V x ∈ p := by
  classical
  let img (f : Fin n → Fin n) := Finset.univ.image f
  let val (f : Fin n → Fin n) := symMonomial n V (fun i => x (f i))
  let fiber (s : Finset (Fin n)) := ∑ f : Fin n → Fin n with img f = s, val f
  have total (s : Finset (Fin n)) :
      ∑ t ∈ s.powerset, fiber t = symMonomial n V (fun _ => ∑ j ∈ s, x j) := by
    let T := Fintype.piFinset (fun _ : Fin n => s)
    have hT (f : Fin n → Fin n) : f ∈ T ↔ img f ⊆ s := by
      simp [T, img, Fintype.mem_piFinset, Finset.image_subset_iff]
    have hf (t : Finset (Fin n)) (ht : t ∈ s.powerset) :
        fiber t = ∑ f ∈ T with img f = t, val f := by
      unfold fiber
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT]
      exact ⟨fun he => ⟨he ▸ Finset.mem_powerset.mp ht, he⟩, And.right⟩
    calc
      _ = ∑ t ∈ s.powerset, ∑ f ∈ T with img f = t, val f :=
        Finset.sum_congr rfl hf
      _ = ∑ f ∈ T, val f := Finset.sum_fiberwise_of_maps_to
        (fun f hf => Finset.mem_powerset.mpr ((hT f).mp hf)) val
      _ = _ := by
        apply Subtype.ext
        simp only [Submodule.coe_sum]
        change (∑ f ∈ T, ∏ i : Fin n, SymmetricAlgebra.ι ℂ V (x (f i))) =
          ∏ _i : Fin n, SymmetricAlgebra.ι ℂ V (∑ j ∈ s, x j)
        simp only [map_sum]
        exact (Finset.prod_univ_sum (fun _ : Fin n => s)
          (fun _ j => SymmetricAlgebra.ι ℂ V (x j))).symm
  have hpart (s : Finset (Fin n)) : fiber s ∈ p := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have hsum : (∑ t ∈ s.powerset, fiber t) ∈ p := by rw [total]; exact h _
      have hrest : (∑ t ∈ s.powerset.erase s, fiber t) ∈ p := by
        apply p.sum_mem
        intro t ht
        obtain ⟨hne, ht⟩ := Finset.mem_erase.mp ht
        exact ih t (lt_of_le_of_ne (Finset.mem_powerset.mp ht) hne)
      rw [← Finset.sum_erase_add s.powerset fiber (show s ∈ s.powerset by simp)] at hsum
      simpa only [add_sub_cancel_left] using p.sub_mem hsum hrest
  let U := Finset.univ.filter (fun f : Fin n → Fin n => img f = Finset.univ)
  have heq (f : Fin n → Fin n) (hf : f ∈ U) : val f = symMonomial n V x := by
    have himg : img f = Finset.univ := (Finset.mem_filter.mp hf).2
    have hsurj : Function.Surjective f := by
      intro i
      have hi : i ∈ img f := by rw [himg]; simp
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact ⟨j, hj⟩
    let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
    apply Subtype.ext
    exact e.prod_comp (fun j => SymmetricAlgebra.ι ℂ V (x j))
  have hid : (id : Fin n → Fin n) ∈ U := by simp [U, img]
  have hc : (U.card : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr ⟨id, hid⟩))
  have hall := hpart Finset.univ
  change (∑ f ∈ U, val f) ∈ p at hall
  rw [Finset.sum_congr rfl heq, Finset.sum_const] at hall
  have hscalar : (U.card : ℂ) • symMonomial n V x ∈ p := by
    simpa only [Nat.cast_smul_eq_nsmul] using hall
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using p.smul_mem (U.card : ℂ)⁻¹ hscalar

theorem pure_products_generate {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (p : Submodule ℂ (SymPow a (SymPow b V)))
    (h : ∀ w : Fin a → V, symMonomial a (SymPow b V)
      (fun i => symMonomial b V (fun _ => w i)) ∈ p) :
    ∀ y, y ∈ p := by
  classical
  apply symPow_induction _ _ p.zero_mem (fun _ _ => p.add_mem) (fun c _ => p.smul_mem c)
  let M := symMonomialML a (SymPow b V)
  change ∀ x, M x ∈ p
  suffices H : ∀ (s : Finset (Fin a)) (x : Fin a → SymPow b V),
      (∀ i, i ∉ s → ∃ w : V, x i = symMonomial b V (fun _ => w)) → M x ∈ p by
    exact fun x => H Finset.univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    choose w hw using fun i => hx i (by simp)
    rw [show x = (fun i => symMonomial b V (fun _ => w i)) from funext hw]
    exact h w
  | @insert i s hi ih =>
    intro x hx
    let q := p.comap (M.toLinearMap x i)
    have hgen : ∀ w : V, symMonomial b V (fun _ => w) ∈ q := by
      intro w
      change M (Function.update x i (symMonomial b V (fun _ => w))) ∈ p
      apply ih
      intro j hj
      by_cases hji : j = i
      · subst j
        exact ⟨w, by simp⟩
      · simpa [Function.update_of_ne hji] using hx j (by simp [hji, hj])
    have hq : ∀ z, z ∈ q := symPow_induction _ (pure_powers_generate_monomial q hgen)
      q.zero_mem (fun _ _ => q.add_mem) (fun c _ => q.smul_mem c)
    have hxq := hq (x i)
    change M (Function.update x i (x i)) ∈ p at hxq
    simpa using hxq

noncomputable def coordinateProduct (a b : ℕ) : SymPow a (SymPow b (Fin a → ℂ)) :=
  symMonomial a (SymPow b (Fin a → ℂ)) (fun i =>
    symMonomial b (Fin a → ℂ) (fun _ => Pi.basisFun ℂ (Fin a) i))

theorem surjective_of_coordinate_preimage {a b : ℕ}
    (μ₀ : SymPow b (SymPow a (Fin a → ℂ)) →ₗ[ℂ] SymPow a (SymPow b (Fin a → ℂ)))
    (h₀ : IsCanonicalMap a b (Fin a → ℂ) μ₀)
    (hpre : coordinateProduct a b ∈ LinearMap.range μ₀)
    (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) : Function.Surjective μ := by
  classical
  intro y
  change y ∈ LinearMap.range μ
  refine pure_products_generate (LinearMap.range μ) ?_ y
  intro w
  let f : (Fin a → ℂ) →ₗ[ℂ] V := (Pi.basisFun ℂ (Fin a)).constr ℂ w
  obtain ⟨z, hz⟩ := hpre
  refine ⟨symPowMap b (symPowMap a f) z, ?_⟩
  have he := DFunLike.congr_fun (canonical_natural f h₀ hμ) z
  simpa only [LinearMap.comp_apply, hz, coordinateProduct, symPowMap_gen, f,
    Module.Basis.constr_basis] using he.symm

theorem surjective_of_surjective_on_fin (a b : ℕ)
    (μ₀ : SymPow b (SymPow a (Fin a → ℂ)) →ₗ[ℂ] SymPow a (SymPow b (Fin a → ℂ)))
    (h₀ : IsCanonicalMap a b (Fin a → ℂ) μ₀) (hs₀ : Function.Surjective μ₀)
    (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) : Function.Surjective μ :=
  surjective_of_coordinate_preimage μ₀ h₀ (hs₀ _) V μ hμ

theorem formula_span_eq_range {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) :
    Submodule.span ℂ (Set.range (canonicalFormula a b V)) = LinearMap.range μ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hμ x⟩
  · let S := Submodule.span ℂ (Set.range (canonicalFormula a b V))
    rintro _ ⟨y, rfl⟩
    refine symPow_induction (fun z => μ z ∈ S) ?_ ?_ ?_ ?_ y
    · let M := symMonomialML b (SymPow a V)
      change ∀ x, μ (M x) ∈ S
      apply symPow_tuple_induction
      · intro x
        change μ (symMonomial b (SymPow a V) (fun j => symMonomial a V (x j))) ∈ S
        rw [hμ x]
        exact Submodule.subset_span (Set.mem_range_self x)
      · intro x i
        simpa only [M.map_update_zero, map_zero] using S.zero_mem
      · intro x i y z hy hz
        simpa only [M.map_update_add, map_add] using S.add_mem hy hz
      · intro x i c y hy
        simpa only [M.map_update_smul, map_smul] using S.smul_mem c hy
    · simpa only [map_zero] using S.zero_mem
    · intro x y hx hy
      simpa only [map_add] using S.add_mem hx hy
    · intro c x hx
      simpa only [map_smul] using S.smul_mem c hx

def CoordinateTest : Prop :=
  ∃ k : ℕ, ∀ a b : ℕ, 2 ≤ a → a ^ k + k ≤ b →
    coordinateProduct a b ∈ Submodule.span ℂ (Set.range (canonicalFormula a b (Fin a → ℂ)))

theorem P_of_coordinate_span : CoordinateTest → P.{u} := by
  rintro ⟨k, hk⟩
  refine ⟨k, ?_⟩
  intro V instA instM instF a b ha hb
  obtain ⟨μ₀, h₀⟩ := bp_canonical_exists a b (Fin a → ℂ)
  obtain ⟨μ, hμ, huniq⟩ := canonical_existsUnique a b V
  have hpre := hk a b ha hb
  rw [formula_span_eq_range μ₀ h₀] at hpre
  exact ⟨μ, hμ, surjective_of_coordinate_preimage μ₀ h₀ hpre V μ hμ, huniq⟩

def paddedSet (a b : ℕ) : Set (SymPow a (SymPow b (Fin a → ℂ))) :=
  {z | ∃ (x : Fin a → Fin b → (Fin a → ℂ)) (J S : Finset (Fin b)) (w : Fin a → ℂ),
    Disjoint J S ∧ (a - 1) * J.card ≤ S.card ∧
    (∀ j : Fin b, j ∉ J → ∀ i i' : Fin a, x i j = x i' j) ∧
    (∀ j ∈ S, ∀ i : Fin a, x i j = w) ∧
    z = symMonomial a (SymPow b (Fin a → ℂ)) (fun i => symMonomial b (Fin a → ℂ) (x i))}

theorem answer_P_of_padding
    (hspan : ∀ a b : ℕ, 2 ≤ a → a ^ 6 + 6 ≤ b →
      Submodule.span ℂ (paddedSet a b) = ⊤)
    (hmem : ∀ (a b : ℕ), 2 ≤ a → a ^ 6 + 6 ≤ b →
      ∀ μ : SymPow b (SymPow a (Fin a → ℂ)) →ₗ[ℂ] SymPow a (SymPow b (Fin a → ℂ)),
        IsCanonicalMap a b (Fin a → ℂ) μ → paddedSet a b ⊆ LinearMap.range μ) : P.{u} := by
  apply P_of_coordinate_span
  refine ⟨6, ?_⟩
  intro a b ha hb
  obtain ⟨μ, hμ⟩ := bp_canonical_exists a b (Fin a → ℂ)
  rw [formula_span_eq_range μ hμ]
  have H := Submodule.span_le.mpr (hmem a b ha hb μ hμ)
  rw [hspan a b ha hb] at H
  exact H Submodule.mem_top

theorem P_iff_coordinate_span : P.{u} ↔ CoordinateTest := by
  refine ⟨?_, P_of_coordinate_span⟩
  rintro ⟨k, hk⟩
  refine ⟨k, ?_⟩
  intro a b ha hb
  let E := Fin a → ℂ
  let Z := ULift.{u} E
  let up : E →ₗ[ℂ] Z :=
    { toFun := ULift.up, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let down : Z →ₗ[ℂ] E :=
    { toFun := ULift.down, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  letI : FiniteDimensional ℂ Z := Module.Finite.of_surjective up (fun z => ⟨z.down, rfl⟩)
  obtain ⟨G, hG, hs, _⟩ := hk Z a b ha hb
  obtain ⟨μ₀, h₀⟩ := bp_canonical_exists a b (Fin a → ℂ)
  rw [formula_span_eq_range μ₀ h₀]
  let y := symMonomial a (SymPow b Z) (fun i =>
    symMonomial b Z (fun _ => up (Pi.basisFun ℂ (Fin a) i)))
  obtain ⟨z, hz⟩ := hs y
  refine ⟨symPowMap b (symPowMap a down) z, ?_⟩
  have he := DFunLike.congr_fun (canonical_natural down hG h₀) z
  simpa only [LinearMap.comp_apply, hz, y, symPowMap_gen, coordinateProduct] using he.symm



end Problem
