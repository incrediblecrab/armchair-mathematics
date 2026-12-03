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

noncomputable def tsStar {I : Type} [Fintype I]
    (g : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => g (flip x {i}) ≠ g x

private theorem ts_back {I : Type} [Fintype I]
    {g : (I → Bool) → Bool} {x : I → Bool} {i : I} (hi : i ∈ tsStar g x) :
    i ∈ tsStar g (flip x {i}) ∧ g (flip x {i}) = !(g x) := by
  classical
  have hn := (Finset.mem_filter.mp hi).2
  have hh : flip (flip x {i}) {i} = x := by
    funext j
    by_cases h : j = i <;> simp [flip, h]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · rw [hh]
    exact Ne.symm hn
  · cases h : g x <;> cases k : g (flip x {i}) <;> simp_all

private theorem ts_endpoint_budget {I : Type} [Fintype I]
    {g : (I → Bool) → Bool} {w : I → Bool → ℕ} {p : Bool → ℕ}
    (hrow : ∀ z, (∑ j ∈ tsStar g z, w j (z j)) ≤ p (g z))
    {x : I → Bool} {i : I} (hi : i ∈ tsStar g x) :
    w i (!(x i)) ≤ p (!(g x)) := by
  classical
  obtain ⟨hb, hv⟩ := ts_back hi
  have hl := Finset.single_le_sum
    (f := fun j => w j (flip x {i} j)) (fun j _ => Nat.zero_le _) hb
  have H := hl.trans (hrow (flip x {i}))
  simpa only [flip, Finset.mem_singleton_self, if_true, hv] using H

-- Any packing whose size is bounded by the capacities of each branch cover
-- satisfies the parent product bound. No uniformity of child weights is needed.
theorem ts_two_step_bound {I : Type} [Fintype I]
    (g : (I → Bool) → Bool) (w : I → Bool → ℕ) (p : Bool → ℕ)
    (c : I → ℕ) (t : ℕ) (x : I → Bool) (D : Finset I)
    (hrow : ∀ z, (∑ j ∈ tsStar g z, w j (z j)) ≤ p (g z))
    (hcap : ∀ j, c j ≤ w j false * w j true)
    (hne : D.Nonempty) (hD : D ⊆ tsStar g x)
    (hcover : ∀ i ∈ D, t ≤ (∑ j ∈ D, c j) +
      ∑ j ∈ (tsStar g (flip x {i})).erase i, c j) :
    t ≤ p false * p true := by
  classical
  have hcw (z : I → Bool) (j : I) : c j ≤ w j (z j) * w j (!(z j)) := by
    cases z j <;> simpa [Nat.mul_comm] using hcap j
  obtain ⟨i, hi, hmax⟩ := D.exists_max_image (fun j => w j (!(x j))) hne
  let y := flip x {i}
  let E := (tsStar g y).erase i
  obtain ⟨hiy, hgy⟩ := ts_back (hD hi)
  have hgyi : g y = !(g x) := hgy
  have hfirst : (∑ j ∈ D, c j) ≤ p (g x) * w i (!(x i)) := calc
    _ ≤ ∑ j ∈ D, w j (x j) * w i (!(x i)) :=
      Finset.sum_le_sum fun j hj =>
        (hcw x j).trans (Nat.mul_le_mul_left _ (hmax j hj))
    _ = (∑ j ∈ D, w j (x j)) * w i (!(x i)) := (Finset.sum_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.sum_le_sum_of_subset_of_nonneg hD
      (fun _ _ _ => Nat.zero_le _)).trans (hrow x))
  have hsecond : (∑ j ∈ E, c j) ≤ p (g x) * ∑ j ∈ E, w j (y j) := calc
    _ ≤ ∑ j ∈ E, p (g x) * w j (y j) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := ts_endpoint_budget hrow (Finset.mem_of_mem_erase hj)
      change w j (!(y j)) ≤ p (!(g y)) at h
      rw [hgyi, Bool.not_not] at h
      simpa only [Nat.mul_comm] using (hcw y j).trans (Nat.mul_le_mul_left _ h)
    _ = _ := (Finset.mul_sum ..).symm
  have hy : w i (!(x i)) + (∑ j ∈ E, w j (y j)) ≤ p (g y) := by
    have he := Finset.sum_erase_add (tsStar g y) (fun j => w j (y j)) hiy
    calc
      _ = (∑ j ∈ E, w j (y j)) + w i (y i) := by simp [y, flip, Nat.add_comm]
      _ = _ := he
      _ ≤ _ := hrow y
  calc
    t ≤ _ := hcover i hi
    _ ≤ _ := Nat.add_le_add hfirst hsecond
    _ = p (g x) * (w i (!(x i)) + ∑ j ∈ E, w j (y j)) := (Nat.mul_add ..).symm
    _ ≤ p (g x) * p (g y) := Nat.mul_le_mul_left _ hy
    _ = _ := by rw [hgyi]; cases g x <;> simp [Nat.mul_comm]



end Problem
