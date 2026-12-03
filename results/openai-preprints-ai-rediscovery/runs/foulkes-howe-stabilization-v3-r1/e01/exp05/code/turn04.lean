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



end Problem
