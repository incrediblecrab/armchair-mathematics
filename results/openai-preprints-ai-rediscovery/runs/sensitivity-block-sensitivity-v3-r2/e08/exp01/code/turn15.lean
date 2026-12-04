import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

namespace MenuBudget

variable {I : Type} [DecidableEq I]

def rises (U : Finset I) (f : Finset I → Bool) (S : Finset I) : Finset I :=
  U.filter fun i => i ∉ S ∧ f (insert i S) ≠ f S

def falls (U : Finset I) (f : Finset I → Bool) (S : Finset I) : Finset I :=
  U.filter fun i => i ∈ S ∧ f (S.erase i) ≠ f S

def Cap (p q : ℕ) (U : Finset I) (f : Finset I → Bool) : Prop :=
  ∀ S ⊆ U, q * (rises U f S).card + p * (falls U f S).card ≤
    if f S then 3*p else 3*q

def singles (U : Finset I) (f : Finset I → Bool) : Finset I :=
  U.filter fun i => f {i} = true

theorem singleton_budget {U : Finset I} {f : Finset I → Bool} {p q : ℕ}
    (hq : 0 < q) (H : Cap p q U f) (hz : f ∅ = false) :
    (singles U f).card ≤ 3 := by
  have he : rises U f ∅ = singles U f := by
    ext i
    cases hv : f {i} <;> simp [rises, singles, hz, hv]
  have hc := H ∅ (Finset.empty_subset _)
  rw [he, hz] at hc
  by_contra! h
  have hh := Nat.mul_le_mul_left q (show 4 ≤ (singles U f).card by omega)
  simp at hc
  omega

theorem extension_budget {U B : Finset I} {f : Finset I → Bool} {p q : ℕ}
    (H : Cap p q U f) (hU : B ⊆ U) (ha : f B = true)
    (hd : ∀ i ∈ B, f (B.erase i) = false) :
    q * (rises U f B).card + p * B.card ≤ 3*p := by
  have he : falls U f B = B := by
    ext i
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2.1
    · intro hi
      exact Finset.mem_filter.mpr ⟨hU hi, hi, by simp [hd i hi, ha]⟩
  simpa only [he, ha, Bool.true_eq, ↓reduceIte] using H B hU

-- This form of the projection inequality works for arbitrary positive ratios.
-- J is a finset, so coincident original blocks are charged only once.
theorem projection_budget {U : Finset I} {f : Finset I → Bool} {p q : ℕ}
    (hq : 0 < q) (H : Cap p q U f) (J : Finset (Finset I))
    (hrow : ∀ B ∈ J, B ⊆ U ∧ f B = true ∧ ∀ i ∈ B, f (B.erase i) = false)
    (hobs : ∀ i ∈ U, f {i} = false → ∃ B ∈ J, i ∈ rises U f B) :
    U.card ≤ (singles U f).card + ∑ B ∈ J, (3*p - p*B.card) / q := by
  have hsub : U ⊆ singles U f ∪ J.biUnion (rises U f) := by
    intro i hi
    cases hv : f {i} with
    | true => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hv⟩)
    | false => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr (hobs i hi hv))
  have hlocal (B : Finset I) (hB : B ∈ J) :
      (rises U f B).card ≤ (3*p - p*B.card) / q := by
    obtain ⟨hU, ha, hd⟩ := hrow B hB
    have hc := extension_budget H hU ha hd
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [Nat.mul_comm]
    omega
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum hlocal)) _

theorem small_ratio_dimension {U : Finset I} {f : Finset I → Bool} {p q : ℕ}
    (hr : p < q) (H : Cap p q U f) (hz : f ∅ = false)
    (hobs : ∀ i ∈ U, f {i} = false → ∃ B : Finset I, B ⊆ U ∧
      f B = true ∧ (∀ j ∈ B, f (B.erase j) = false) ∧ i ∈ rises U f B) :
    U.card ≤ 2 * (singles U f).card := by
  let A := singles U f
  have hsub : U ⊆ A ∪ A.biUnion (fun j => rises U f {j}) := by
    intro i hi
    cases hv : f {i} with
    | true => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hv⟩)
    | false =>
      obtain ⟨B, hU, ha, hd, hib⟩ := hobs i hi hv
      have hb := extension_budget H hU ha hd
      have hp := Finset.card_pos.mpr ⟨i, hib⟩
      have hqmul := Nat.mul_le_mul_left q (show 1 ≤ (rises U f B).card by omega)
      have hlt : B.card < 2 := by
        by_contra! hn
        have hpmul := Nat.mul_le_mul_left p hn
        omega
      have hne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr
        (fun he => by simp [he, hz] at ha)
      have hpos := Finset.card_pos.mpr hne
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (show B.card = 1 by omega)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hU (Finset.mem_singleton_self j), ha⟩, hib⟩)
  have hcost (j : I) (hj : j ∈ A) : (rises U f {j}).card ≤ 1 := by
    obtain ⟨hjU, ha⟩ := Finset.mem_filter.mp hj
    have hc := extension_budget H (Finset.singleton_subset_iff.mpr hjU) ha
      (fun i hi => by obtain rfl := Finset.mem_singleton.mp hi; simpa using hz)
    simp only [Finset.card_singleton, Nat.mul_one] at hc
    by_contra! hn
    have hqmul := Nat.mul_le_mul_left q (show 2 ≤ (rises U f {j}).card by omega)
    omega
  have hun : (A.biUnion (fun j => rises U f {j})).card ≤ A.card := by
    calc
      _ ≤ ∑ j ∈ A, (rises U f {j}).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ A, 1 := Finset.sum_le_sum hcost
      _ = _ := by simp
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le A (A.biUnion (fun j => rises U f {j}))
  change U.card ≤ 2 * A.card
  omega

-- A dual cover independent of the menu: price one on accepting singleton
-- coordinates and one-half elsewhere. This also handles nonminimal rows.
theorem twice_mass {K : Type} [Fintype K] (U : Finset I) (f : Finset I → Bool)
    (hz : f ∅ = false) (B : K → Finset I) (w : K → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hb : ∀ a, B a ⊆ U ∧ f (B a) = true)
    (hl : ∀ i ∈ U, (∑ a : K, if i ∈ B a then w a else 0) ≤ 1) :
    2 * (∑ a : K, w a) ≤ U.card + ((singles U f).card : ℝ) := by
  let A := singles U f
  let L := fun (V : Finset I) (a : K) => ∑ i ∈ V, if i ∈ B a then w a else 0
  have hL (V : Finset I) (a : K) : L V a = ((V ∩ B a).card : ℝ) * w a := by
    classical
    change (∑ i ∈ V, if i ∈ B a then w a else 0) = _
    rw [← Finset.sum_filter]
    have he : V.filter (fun i => i ∈ B a) = V ∩ B a := by ext; simp
    rw [he]
    simp
  have hc (a : K) : 2 ≤ (B a).card + (A ∩ B a).card := by
    by_cases h : 2 ≤ (B a).card
    · omega
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      (show B a ≠ ∅ from fun he => by have := (hb a).2; simp [he, hz] at this))
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (B a).card = 1 by omega)
    have hjB : j ∈ B a := hj ▸ Finset.mem_singleton_self j
    have hjA : j ∈ A := Finset.mem_filter.mpr ⟨(hb a).1 hjB, hj ▸ (hb a).2⟩
    have hh := Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr ⟨hjA, hjB⟩⟩
    omega
  have hrow (a : K) : 2 * w a ≤ L U a + L A a := by
    rw [hL, hL, Finset.inter_eq_right.mpr (hb a).1, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc a) (hw a)
  have hbound (V : Finset I) (hV : V ⊆ U) : (∑ a : K, L V a) ≤ V.card := by
    change (∑ a : K, ∑ i ∈ V, if i ∈ B a then w a else 0) ≤ _
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s := V) (g := fun _ => (1 : ℝ))
      (fun i hi => hl i (hV hi))
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun a _ => hrow a)).trans (by
    rw [Finset.sum_add_distrib]
    exact add_le_add (hbound U Finset.Subset.rfl) (hbound A (Finset.filter_subset _ _)))

end MenuBudget



end Problem
