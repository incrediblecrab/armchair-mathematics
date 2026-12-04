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

theorem sweep_charge {R I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (dir : R ↪ I) (D : Finset R)
    (hd : ∀ r ∈ D, f (flip x {dir r}) ≠ f x) :
    D.card ≤ sensitivity f := by
  classical
  have hsub : D.map dir ⊆
      Finset.univ.filter (fun i => f (flip x {i}) ≠ f x) := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd r hr⟩
  have hle : D.card ≤ sensitivityAt f x := by
    simpa [sensitivityAt] using Finset.card_le_card hsub
  exact hle.trans (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x))

theorem sweep_reaches_layer {R I : Type} [Fintype R] [Fintype I]
    (f : (I → Bool) → Bool) (pt : Finset R → (I → Bool)) (dir : R ↪ I)
    (step : ∀ S r, r ∉ S → pt (insert r S) = flip (pt S) {dir r})
    {k h : ℕ} (hk : sensitivity f ≤ k) (hh : h + k ≤ Fintype.card R) :
    ∃ S : Finset R, S.card = h ∧ f (pt S) = f (pt ∅) := by
  classical
  induction h with
  | zero => exact ⟨∅, Finset.card_empty, rfl⟩
  | succ h ih =>
    obtain ⟨S, hS, hcolor⟩ := ih (by omega)
    have hnext : ∃ r ∈ Sᶜ, f (pt (insert r S)) = f (pt S) := by
      by_contra! hno
      have hle := sweep_charge f (pt S) dir Sᶜ (by
        intro r hr
        rw [← step S r (Finset.mem_compl.mp hr)]
        exact hno r hr)
      rw [Finset.card_compl, hS] at hle
      omega
    obtain ⟨r, hr, he⟩ := hnext
    exact ⟨insert r S, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hr), hS],
      he.trans hcolor⟩

theorem sweep_mixed_interval {R I : Type} [Fintype R] [Fintype I]
    (f : (I → Bool) → Bool) (pt : Finset R → (I → Bool)) (dir : R ↪ I)
    (step : ∀ S r, r ∉ S → pt (insert r S) = flip (pt S) {dir r})
    {k h : ℕ} (hk : sensitivity f ≤ k)
    (hlo : k ≤ h) (hhi : h + k ≤ Fintype.card R)
    (hopp : f (pt ∅) ≠ f (pt Finset.univ)) :
    ∃ A B : Finset R, A.card = h ∧ B.card = h ∧ f (pt A) ≠ f (pt B) := by
  classical
  obtain ⟨A, hA, ha⟩ := sweep_reaches_layer f pt dir step hk hhi
  let rev := fun S : Finset R => pt Sᶜ
  have hsrev (S : Finset R) (r : R) (hr : r ∉ S) :
      rev (insert r S) = flip (rev S) {dir r} := by
    have hr' : r ∉ (insert r S)ᶜ := by simp
    have hu : insert r (insert r S)ᶜ = Sᶜ := by
      ext t
      by_cases ht : t = r <;> simp [ht, hr]
    have he := step _ r hr'
    rw [hu] at he
    change pt (insert r S)ᶜ = flip (pt Sᶜ) {dir r}
    rw [he]
    funext i
    by_cases hi : i = dir r <;> simp [flip, hi]
  obtain ⟨T, hT, ht⟩ := sweep_reaches_layer f rev dir hsrev
    (h := Fintype.card R - h) hk (by omega)
  refine ⟨A, Tᶜ, hA, ?_, ?_⟩
  · rw [Finset.card_compl, hT]
    omega
  · change f (pt Tᶜ) = f (pt (∅ : Finset R)ᶜ) at ht
    simpa [ha, ht] using hopp



end Problem
