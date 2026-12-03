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


private abbrev padArray {a b : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (x : Fin a → Fin b → V) : SymPow a (SymPow b V) :=
  symMonomial a (SymPow b V) (fun i => symMonomial b V (x i))

private def padEll (a D : ℕ) (t : Fin D) (j : Fin a) : ℂ := (t.val : ℂ) ^ j.val

private theorem pad_bad_array {a b : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : Submodule ℂ (SymPow a (SymPow b V))) (hn : U ≠ ⊤) :
    ∃ x : Fin a → Fin b → V, padArray x ∉ U := by sorry

private theorem pad_curve_span {a D : ℕ} (ha : 0 < a) (s : Finset (Fin D))
    (hs : a ≤ s.card) : Submodule.span ℂ (padEll a D '' (s : Set (Fin D))) = ⊤ := by sorry

private theorem pad_color_rows {a b D : ℕ} [NeZero D]
    {E : Type*} [AddCommGroup E] [Module ℂ E] (ell : Fin D → E)
    (hcurve : ∀ s : Finset (Fin D), a ≤ s.card → Submodule.span ℂ (ell '' (s : Set _)) = ⊤)
    (x : Fin a → Fin b → E) (U : Submodule ℂ (SymPow a (SymPow b E))) (hx : padArray x ∉ U)
    (T : Finset (Fin b)) (hT : a + T.card ≤ D + 1) :
    ∃ (y : Fin a → Fin b → E) (f : Fin a → Fin b → Fin D), padArray y ∉ U ∧
      (∀ i j, j ∉ T → y i j = x i j) ∧ (∀ i j, j ∈ T → y i j = ell (f i j)) ∧
      ∀ i, Set.InjOn (f i) (T : Set (Fin b)) := by sorry

private theorem pad_common {a b : ℕ} (ha : 0 < a) (T : Finset (Fin b))
    (hT : T.card = a^2 - (a-1)) (f : Fin a → Fin b → Fin (a^2))
    (hf : ∀ i, Set.InjOn (f i) (T : Set (Fin b))) :
    ∃ t, ∀ i, ∃ j ∈ T, f i j = t := by sorry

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
  letI : NeZero (a^2) := ⟨by positivity⟩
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
  letI : NeZero (a^2) := ⟨by positivity⟩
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
  letI : NeZero (a^2) := ⟨by positivity⟩
  exact aux _ Finset.univ rfl x (fun _ => 0) hx (by simp)



end Problem
