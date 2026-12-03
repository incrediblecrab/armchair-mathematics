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


private noncomputable def bcLabels {b D : ℕ} {V : Type u}
    (R : Finset (Fin b)) (L : Fin D → V) (v : Fin b → V) : Finset (Fin D) := by
  classical
  exact Finset.univ.filter (fun t => ∃ j ∈ R, v j = L t)

private theorem bcMemLabels {b D : ℕ} {V : Type u} {R : Finset (Fin b)}
    {L : Fin D → V} {v : Fin b → V} {t : Fin D} :
    t ∈ bcLabels R L v ↔ ∃ j ∈ R, v j = L t := by
  classical
  simp [bcLabels]

private theorem bcSpare {b D : ℕ} {V : Type u} (R : Finset (Fin b))
    (L : Fin D → V) (v : Fin b → V) (h : (bcLabels R L v).card < R.card) :
    ∃ j ∈ R, ∀ t ∈ bcLabels R L v, ∃ k ∈ R, k ≠ j ∧ v k = L t := by
  classical
  let A := bcLabels R L v
  have hrep (t : ↥A) : ∃ j ∈ R, v j = L t.val := bcMemLabels.mp t.property
  choose f hf hv using hrep
  let F := Finset.univ.image f
  have hc : F.card < R.card := calc
    _ ≤ (Finset.univ : Finset ↥A).card := Finset.card_image_le
    _ = A.card := by simp
    _ < _ := h
  have hn : ¬ R ⊆ F := fun hs => (Nat.not_le_of_lt hc) (Finset.card_le_card hs)
  obtain ⟨j, hj, hjF⟩ := Finset.not_subset.mp hn
  refine ⟨j, hj, ?_⟩
  intro t ht
  let t' : ↥A := ⟨t, ht⟩
  have hne : f t' ≠ j := fun he => hjF (Finset.mem_image.mpr ⟨t', Finset.mem_univ _, he⟩)
  exact ⟨f t', hf _, hne, hv _⟩

private theorem bcBest {X : Type*} (Q : X → Prop) (s : X → ℕ) {n : ℕ}
    (hb : ∀ x, s x ≤ n) {x₀ : X} (hx₀ : Q x₀) :
    ∃ x, Q x ∧ ∀ z, Q z → s z ≤ s x := by
  classical
  let A := (Finset.range (n+1)).filter (fun m => ∃ x, Q x ∧ s x = m)
  have hm (x) (hx : Q x) : s x ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb x)), x, hx, rfl⟩
  obtain ⟨m, hmA, hmax⟩ := Finset.exists_max_image A id ⟨_, hm _ hx₀⟩
  obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp hmA).2
  exact ⟨x, hx, fun z hz => by rw [he]; exact hmax _ (hm z hz)⟩

private theorem bcRich {a b D : ℕ} {V : Type u} (R : Finset (Fin b)) (L : Fin D → V)
    (Q : (Fin a → Fin b → V) → Prop) (w₀ : Fin a → Fin b → V) (h₀ : Q w₀)
    (hstep : ∀ w, Q w → ∀ i j, j ∈ R → ∀ A : Finset (Fin D), a ≤ A.card →
      ∃ t ∈ A, Q (Function.update w i (Function.update (w i) j (L t))))
    (hcard : D < R.card + a) :
    ∃ w, Q w ∧ ∀ i, (bcLabels R L (w i))ᶜ.card ≤ a - 1 := by
  classical
  let score (w : Fin a → Fin b → V) := ∑ i, (bcLabels R L (w i)).card
  have hb (w) : score w ≤ a * D := calc
    _ ≤ ∑ _ : Fin a, D := Finset.sum_le_sum fun i _ => by
      simpa using (Finset.card_le_univ (bcLabels R L (w i)))
    _ = _ := by simp
  obtain ⟨w, hw, hmax⟩ := bcBest Q score hb h₀
  refine ⟨w, hw, ?_⟩
  intro i
  let A := bcLabels R L (w i)
  change Aᶜ.card ≤ a - 1
  by_contra! h
  have ha : a ≤ Aᶜ.card := by omega
  have hh : A.card < R.card := by
    have hc := Finset.card_compl A
    have hu := Finset.card_le_univ A
    simp only [Fintype.card_fin] at hc hu
    have := i.isLt
    omega
  obtain ⟨j, hj, hkeep⟩ := bcSpare R L (w i) hh
  obtain ⟨t, ht, hw'⟩ := hstep w hw i j hj Aᶜ ha
  let v' := Function.update (w i) j (L t)
  let w' := Function.update w i v'
  have hsub : A ⊆ bcLabels R L v' := by
    intro q hq
    obtain ⟨k, hk, hkj, he⟩ := hkeep q hq
    exact bcMemLabels.mpr ⟨k, hk, by simpa [v', Function.update_of_ne hkj] using he⟩
  have hnew : t ∈ bcLabels R L v' := bcMemLabels.mpr ⟨j, hj, by simp [v']⟩
  have hlt : A.card < (bcLabels R L v').card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he =>
      (Finset.mem_compl.mp ht) (he ▸ hnew)⟩
  have hi : (bcLabels R L (w i)).card < (bcLabels R L (w' i)).card := by
    simpa [w', A] using hlt
  have hall (k) : (bcLabels R L (w k)).card ≤ (bcLabels R L (w' k)).card := by
    by_cases hki : k = i
    · subst k
      exact hi.le
    · simp [w', Function.update_of_ne hki]
  have hs : score w < score w' :=
    Finset.sum_lt_sum (fun k _ => hall k) ⟨i, Finset.mem_univ _, hi⟩
  exact (not_lt_of_ge (hmax w' hw')) hs

#check Finset.strongInductionOn
#check Finset.erase_ssubset
#check Equiv.swap_apply_left
#check Equiv.swap_apply_of_ne_of_ne
#check Finset.nonempty_of_ne_empty
#check Finset.card_pos
#check Function.update_eq_self



end Problem
