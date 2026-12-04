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

theorem sw_image_jump_budget {R I A : Type} [Fintype I] [DecidableEq A]
    (f : (I → Bool) → Bool) (x : I → Bool) (dir : R ↪ I)
    (D : Finset R) (F : R → A) (p : A → Prop) [DecidablePred p]
    (hs : ∀ r ∈ D, p (F r) → f (flip x {dir r}) ≠ f x) :
    (∑ T ∈ D.image F, if p T then (1 : ℝ) else 0) ≤ sensitivity f := by
  classical
  let E := D.filter (fun r => p (F r))
  have hsub : (D.image F).filter p ⊆ E.image F := by
    intro a ha
    obtain ⟨ha, hp⟩ := Finset.mem_filter.mp ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hp⟩, rfl⟩
  have hdir : E.map dir ⊆
      Finset.univ.filter (fun i => f (flip x {i}) ≠ f x) := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs r hr hp⟩
  have hcard : ((D.image F).filter p).card ≤ sensitivity f := calc
    _ ≤ (E.image F).card := Finset.card_le_card hsub
    _ ≤ E.card := Finset.card_image_le
    _ ≤ sensitivityAt f x := by simpa [sensitivityAt] using Finset.card_le_card hdir
    _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)
  rw [Finset.sum_boole]
  exact_mod_cast hcard

theorem sw_cube_incidence_budgets {R I : Type} [Fintype R] [Fintype I]
    (f : (I → Bool) → Bool) (pt : Finset R → (I → Bool)) (dir : R ↪ I)
    (step : ∀ S r, r ∉ S → pt (insert r S) = flip (pt S) {dir r})
    (S : Finset R) :
    (∑ T ∈ Sᶜ.image (fun r => insert r S),
      if f (pt S) ≠ f (pt T) then (1 : ℝ) else 0) ≤ sensitivity f ∧
    (∑ T ∈ S.image (fun r => S.erase r),
      if f (pt T) ≠ f (pt S) then (1 : ℝ) else 0) ≤ sensitivity f := by
  classical
  constructor
  · apply sw_image_jump_budget f (pt S) dir Sᶜ (fun r => insert r S)
      (fun T => f (pt S) ≠ f (pt T))
    intro r hr hd
    rw [← step S r (Finset.mem_compl.mp hr)]
    exact Ne.symm hd
  · apply sw_image_jump_budget f (pt S) dir S (fun r => S.erase r)
      (fun T => f (pt T) ≠ f (pt S))
    intro r hr hd
    have he := step (S.erase r) r (by simp)
    rw [Finset.insert_erase hr] at he
    have hback : flip (pt S) {dir r} = pt (S.erase r) := by
      rw [he]
      funext i
      by_cases hi : i = dir r <;> simp [flip, hi]
    rwa [hback]

theorem sw_profile_net {d k : ℕ} (v : ℕ → ℝ)
    (hopp : (v 0 = 0 ∧ v d = 1) ∨ (v 0 = 1 ∧ v d = 0))
    (hs : ∀ h < d, |v (h+1) - v h| * ↑(max (d-h) (h+1)) ≤ k)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ h ≤ d, |v h - t| ≤ (k : ℝ) / (d+1) := by
  let tag (i : ℕ) : Bool := decide (v i ≤ t)
  have hends : tag 0 ≠ tag d := by
    rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp [tag, ha, hb, ht0.le, not_le.mpr ht1]
  by_contra! hfar
  have hedge (i : ℕ) (hi : i < d) : tag i = tag (i+1) := by
    have hm : d+1 ≤ 2 * max (d-i) (i+1) := by
      have := Nat.le_max_left (d-i) (i+1)
      have := Nat.le_max_right (d-i) (i+1)
      omega
    have hm' : (d:ℝ)+1 ≤ 2 * ↑(max (d-i) (i+1)) := by exact_mod_cast hm
    have hstep : |v (i+1) - v i| ≤ 2 * ((k:ℝ)/(d+1)) := calc
      _ ≤ (2 * (k:ℝ))/(d+1) := by
        apply (le_div_iff₀ (by positivity : 0 < (d:ℝ)+1)).mpr
        have hprod := mul_le_mul_of_nonneg_left hm' (abs_nonneg (v (i+1) - v i))
        nlinarith only [hprod, hs i hi]
      _ = _ := by ring
    obtain ⟨hminus, hplus⟩ := abs_le.mp hstep
    have hA := hfar i hi.le
    have hB := hfar (i+1) hi
    by_cases ha : v i ≤ t <;> by_cases hb : v (i+1) ≤ t
    · simp [tag, ha, hb]
    · rw [abs_of_nonpos (sub_nonpos.mpr ha)] at hA
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hb))] at hB
      exfalso
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ha))] at hA
      rw [abs_of_nonpos (sub_nonpos.mpr hb)] at hB
      exfalso
      linarith
    · simp [tag, ha, hb]
  have hconst (j : ℕ) (hj : j ≤ d) : tag 0 = tag j := by
    induction j with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (hedge i hj)
  exact hends (hconst d le_rfl)



end Problem
