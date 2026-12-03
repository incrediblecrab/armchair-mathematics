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


noncomputable def distinctCol {L R : Type*} (s : Finset L) (c : L → R) : ℂ := by
  classical
  exact if Set.InjOn c (↑s : Set L) then 1 else 0

inductive ColumnExpr {L : Type*} (R : Type*) [DecidableEq L] :
    Finset L → ((L → R) → ℂ) → Prop
  | one : ColumnExpr R ∅ 1
  | col (s : Finset L) : ColumnExpr R s (distinctCol s)
  | zero (s : Finset L) : ColumnExpr R s 0
  | add {s f g} : ColumnExpr R s f → ColumnExpr R s g → ColumnExpr R s (f + g)
  | smul {s f} (z : ℂ) : ColumnExpr R s f → ColumnExpr R s (z • f)
  | mul {s t f g} : Disjoint s t → ColumnExpr R s f → ColumnExpr R t g →
      ColumnExpr R (s ∪ t) (f * g)

noncomputable def weakCol {L R I : Type*} (g : L → I) (s : Finset L) (c : L → R) : ℂ := by
  classical
  exact if ∀ p ∈ s, ∀ q ∈ s, g p = g q → c p = c q then 1 else 0

noncomputable def kernelPairs {L R : Type*} (s : Finset L) (c : L → R) :
    Finset (L × L) := by
  classical
  exact (s ×ˢ s).filter fun ij => c ij.1 = c ij.2

theorem kernelPairs_subset_iff {L R I : Type*} (s : Finset L) (g : L → I) (c : L → R) :
    kernelPairs s g ⊆ kernelPairs s c ↔ ∀ i ∈ s, ∀ j ∈ s, g i = g j → c i = c j := by
  classical
  constructor
  · intro h i hi j hj hij
    have hh : (i,j) ∈ kernelPairs s g := by simp [kernelPairs, hi, hj, hij]
    exact (Finset.mem_filter.mp (h hh)).2
  · intro h ij hij
    obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hij
    exact Finset.mem_filter.mpr ⟨hmem, h _ (Finset.mem_product.mp hmem).1 _
      (Finset.mem_product.mp hmem).2 he⟩

noncomputable def exactKernelCol {L R : Type*} (s : Finset L) (k : Finset (L × L))
    (c : L → R) : ℂ := by
  classical
  exact if k = kernelPairs s c then 1 else 0

theorem exactKernelCol_mem_of_weak {L R : Type*} [Fintype L] [Fintype R]
    (s : Finset L) (M : Submodule ℂ ((L → R) → ℂ))
    (hw : ∀ g : L → R, weakCol g s ∈ M)
    (k : Finset (L × L)) : exactKernelCol (R := R) s k ∈ M := by
  classical
  let keys := Finset.univ.image (kernelPairs (R := R) s)
  have hkey (c : L → R) : kernelPairs s c ∈ keys := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let U := s ×ˢ s
  have hbound {q : Finset (L × L)} (hq : q ∈ keys) : q.card ≤ U.card := by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have main (n : ℕ) : ∀ q ∈ keys, U.card - q.card = n → exactKernelCol (R := R) s q ∈ M := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hq hn
      obtain ⟨g, _, hg⟩ := Finset.mem_image.mp hq
      let bigger := keys.filter fun r => q < r
      let W (c : L → R) : ℂ := if q ⊆ kernelPairs s c then 1 else 0
      have hW : W ∈ M := by
        have hfun : W = weakCol (R := R) g s := by
          funext c
          by_cases h : q ⊆ kernelPairs s c
          · have h' := (kernelPairs_subset_iff s g c).mp (hg ▸ h)
            simp only [W, weakCol, if_pos h, if_pos h']
          · have h' := mt (kernelPairs_subset_iff s g c).mpr (show ¬ kernelPairs s g ⊆ kernelPairs s c by rwa [hg])
            simp only [W, weakCol, if_neg h, if_neg h']
        exact hfun ▸ hw g
      have hsum : (∑ r ∈ bigger, exactKernelCol (R := R) s r) ∈ M := by
        apply M.sum_mem
        intro r hr
        obtain ⟨hr', hlt⟩ := Finset.mem_filter.mp hr
        have hcard := Finset.card_lt_card hlt
        have hb := hbound hr'
        exact ih (U.card - r.card) (by omega) r hr' rfl
      have he : exactKernelCol (R := R) s q =
          W - ∑ r ∈ bigger, exactKernelCol (R := R) s r := by
        funext c
        have hs : (∑ r ∈ bigger, exactKernelCol (R := R) s r) c =
            if kernelPairs s c ∈ bigger then 1 else 0 := by
          simp [Finset.sum_apply, exactKernelCol]
        rw [Pi.sub_apply, hs]
        by_cases heq : q = kernelPairs s c
        · simp [W, exactKernelCol, bigger, heq]
        · by_cases hle : q ⊆ kernelPairs s c
          · have hlt : q < kernelPairs s c := lt_of_le_of_ne hle heq
            simp [W, exactKernelCol, bigger, hkey, hlt, heq, hle]
          · have hlt : ¬ q < kernelPairs s c := fun h => hle h.le
            simp [W, exactKernelCol, bigger, hlt, heq, hle]
      rw [he]
      exact M.sub_mem hW hsum
  by_cases hk : k ∈ keys
  · exact main _ k hk rfl
  · have he : exactKernelCol (R := R) s k = 0 := by
      funext c
      have hne : k ≠ kernelPairs s c := fun h => hk (h ▸ hkey c)
      simp [exactKernelCol, hne]
    rw [he]
    exact M.zero_mem

noncomputable def packingCol {L R : Type*} (s : Finset L) (p : L → L) (c : L → R) : ℂ := by
  classical
  exact if Set.InjOn (fun i => (p i, c i)) (↑s : Set L) then 1 else 0

def packingSpan {L : Type*} (R : Type*) (s : Finset L) :
    Submodule ℂ ((L → R) → ℂ) :=
  Submodule.span ℂ {f | ∃ p : L → L, (∀ i ∈ s, p i ∈ s) ∧ f = packingCol s p}

theorem packingSpan_mul {L R : Type*} [DecidableEq L] {s t : Finset L}
    (hd : Disjoint s t) {f g : (L → R) → ℂ} (hf : f ∈ packingSpan R s)
    (hg : g ∈ packingSpan R t) : f * g ∈ packingSpan R (s ∪ t) := by
  classical
  induction hf using Submodule.span_induction with
  | zero => simpa using (packingSpan R (s ∪ t)).zero_mem
  | add f₁ f₂ _ _ ih₁ ih₂ => simpa [add_mul] using (packingSpan R _).add_mem ih₁ ih₂
  | smul z f _ ih => simpa [smul_mul_assoc] using (packingSpan R _).smul_mem z ih
  | mem f hf =>
    obtain ⟨p,hp,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | zero => simpa using (packingSpan R (s ∪ t)).zero_mem
    | add g₁ g₂ _ _ ih₁ ih₂ => simpa [mul_add] using (packingSpan R _).add_mem ih₁ ih₂
    | smul z g _ ih => simpa [mul_smul_comm] using (packingSpan R _).smul_mem z ih
    | mem g hg =>
      obtain ⟨q,hq,rfl⟩ := hg
      let u (i : L) := if i ∈ s then p i else q i
      have hus (i) (hi : i ∈ s) : u i = p i := if_pos hi
      have hut (i) (hi : i ∈ t) : u i = q i :=
        if_neg fun hs => Finset.disjoint_left.mp hd hs hi
      apply Submodule.subset_span
      refine ⟨u, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with hs | ht
        · rw [hus i hs]
          exact Finset.mem_union_left _ (hp i hs)
        · rw [hut i ht]
          exact Finset.mem_union_right _ (hq i ht)
      · funext c
        have he : Set.InjOn (fun i => (u i, c i)) (↑(s ∪ t) : Set L) ↔
            Set.InjOn (fun i => (p i, c i)) (↑s : Set L) ∧
            Set.InjOn (fun i => (q i, c i)) (↑t : Set L) := by
          constructor
          · intro h
            constructor
            · intro i hi j hj hij
              apply h (Finset.mem_union_left _ hi) (Finset.mem_union_left _ hj)
              simpa only [hus i hi, hus j hj] using hij
            · intro i hi j hj hij
              apply h (Finset.mem_union_right _ hi) (Finset.mem_union_right _ hj)
              simpa only [hut i hi, hut j hj] using hij
          · rintro ⟨h₁,h₂⟩ i hi j hj hij
            have hij' : u i = u j := congrArg Prod.fst hij
            rcases Finset.mem_union.mp hi with hi | hi <;>
              rcases Finset.mem_union.mp hj with hj | hj
            · exact h₁ hi hj (by simpa only [hus i hi, hus j hj] using hij)
            · have he' : p i = q j := by simpa only [hus i hi, hut j hj] using hij'
              exact (Finset.disjoint_left.mp hd (hp i hi) (he' ▸ hq j hj)).elim
            · have he' : p j = q i := by simpa only [hut i hi, hus j hj] using hij'.symm
              exact (Finset.disjoint_left.mp hd (hp j hj) (he' ▸ hq i hi)).elim
            · exact h₂ hi hj (by simpa only [hut i hi, hut j hj] using hij)
        simp only [Pi.mul_apply, packingCol, he]
        split_ifs <;> simp_all

theorem ColumnExpr.packed {L R : Type*} [DecidableEq L] {s : Finset L} {f : (L → R) → ℂ}
    (h : ColumnExpr R s f) : f ∈ packingSpan R s := by
  classical
  induction h with
  | one =>
    apply Submodule.subset_span
    exact ⟨id, by simp, by funext c; simp [packingCol]⟩
  | col s =>
    apply Submodule.subset_span
    rcases s.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
    · exact ⟨id, by simp, by funext c; simp [distinctCol, packingCol]⟩
    · refine ⟨fun _ => j, fun _ _ => hj, ?_⟩
      funext c
      have he : Set.InjOn (fun i => (j,c i)) (↑s : Set L) ↔ Set.InjOn c (↑s : Set L) :=
        ⟨fun h i hi k hk heq => h hi hk (Prod.ext rfl heq),
         fun h i hi k hk heq => h hi hk (congrArg Prod.snd heq)⟩
      simp only [packingCol, distinctCol, he]
  | zero s => exact (packingSpan R s).zero_mem
  | add _ _ h₁ h₂ => exact (packingSpan R _).add_mem h₁ h₂
  | smul z _ ih => exact (packingSpan R _).smul_mem z ih
  | mul hd _ _ h₁ h₂ => exact packingSpan_mul hd h₁ h₂

noncomputable def colorSumLm {C A : Type*} [Fintype C] [AddCommGroup A] [Module ℂ A]
    (z : C → A) : (C → ℂ) →ₗ[ℂ] A where
  toFun f := ∑ c, f c • z c
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' t f := by simp [Finset.smul_sum, smul_smul]

theorem isolate_coloring {L R A : Type*} [Fintype L] [Fintype R] [DecidableEq L]
    [AddCommGroup A] [Module ℂ A] (N : Submodule ℂ A) (z : (L → R) → A) (d : L → R)
    (hw : ∀ g : L → R, ColumnExpr R Finset.univ (weakCol g Finset.univ))
    (hp : ∀ p : L → L, (∑ c, packingCol Finset.univ p c • z c) ∈ N)
    (hz : ∀ c, kernelPairs Finset.univ d = kernelPairs Finset.univ c → z c = z d) :
    z d ∈ N := by
  classical
  let M := N.comap (colorSumLm z)
  have hle : packingSpan R (Finset.univ : Finset L) ≤ M := by
    apply Submodule.span_le.mpr
    rintro f ⟨p,_,rfl⟩
    exact hp p
  let k := kernelPairs Finset.univ d
  have hsum : (∑ c, exactKernelCol Finset.univ k c • z c) ∈ N :=
    exactKernelCol_mem_of_weak _ M (fun g => hle (hw g).packed) k
  let t := Finset.univ.filter fun c : L → R => k = kernelPairs Finset.univ c
  have hd : d ∈ t := by simp [t, k]
  have hn : (t.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr ⟨d,hd⟩)
  have he : (∑ c, exactKernelCol Finset.univ k c • z c) = (t.card : ℂ) • z d := by
    calc
      _ = ∑ c ∈ t, z d := by
        rw [show t = _ from (rfl : t = Finset.univ.filter (fun c : L → R => k = kernelPairs Finset.univ c)),
          Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro c _
        by_cases h : k = kernelPairs Finset.univ c
        · simp [exactKernelCol, h, hz c h]
        · simp [exactKernelCol, h]
      _ = _ := by simp
  rw [he] at hsum
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using N.smul_mem (t.card : ℂ)⁻¹ hsum



end Problem
