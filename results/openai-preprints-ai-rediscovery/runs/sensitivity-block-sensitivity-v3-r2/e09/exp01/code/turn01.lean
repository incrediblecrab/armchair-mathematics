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

-- from e08/library/l00
namespace MixedCharge

theorem mixed_dimension (h m D G : ℤ)
    (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hp : 2*m ≤ D+6*h) (hg : h*m ≤ G+3*h)
    (hc : m*(2*D+G) ≤ 3*m^2 + 8*D + 3*G) : m+2*h ≤ 18 := by
  by_contra! hbig
  have hm : 15 ≤ m := by omega
  have h₁ := mul_nonneg (show 0 ≤ 2*m-8 by omega) (show 0 ≤ D+6*h-2*m by omega)
  have h₂ := mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ G+3*h-h*m by omega)
  interval_cases h
  · nlinarith only [hc, h₁, h₂, mul_pos (show 0 < m by omega) (show 0 < m-16 by omega)]
  · nlinarith only [hc, h₁, h₂, mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-17 by omega)]
  · nlinarith only [hc, h₁, h₂, sq_nonneg (m-15), hm]

end MixedCharge

namespace Rect

noncomputable def bits {I : Type} (S : Finset I) : I → Bool :=
  fun i => decide (i ∈ S)

def Row {I : Type} (f : (I → Bool) → Bool) (B : Finset I) : Prop :=
  B.Nonempty ∧ ∀ S ⊆ B, f (bits S) = decide (S = B)

def comp {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (x : I × J → Bool) : Bool :=
  f (fun i => g (fun j => x (i,j)))

theorem row_product {I J : Type} {f : (I → Bool) → Bool}
    {g : (J → Bool) → Bool} {B : Finset I} {D : Finset J}
    (hB : Row f B) (hD : Row g D) : Row (comp f g) (B ×ˢ D) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := hB.1
    obtain ⟨j, hj⟩ := hD.1
    exact ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩⟩
  intro S hS
  let R (i : I) := D.filter (fun j => (i,j) ∈ S)
  have hr (i : I) : R i ⊆ D := Finset.filter_subset _ _
  have hx (i : I) : (fun j => bits S (i,j)) = bits (R i) := by
    funext j
    by_cases h : (i,j) ∈ S
    · have h' := (Finset.mem_product.mp (hS h)).2
      simp [bits, R, h, h']
    · simp [bits, R, h]
  let T := B.filter fun i => R i = D
  have ht : T ⊆ B := Finset.filter_subset _ _
  have hv : (fun i => g (fun j => bits S (i,j))) = bits T := by
    funext i
    rw [hx, hD.2 (R i) (hr i)]
    by_cases hi : i ∈ B
    · simp [bits,T,hi]
    · have hn : R i ≠ D := by
        intro he
        obtain ⟨j,hj⟩ := hD.1
        have hj' : j ∈ R i := he.symm ▸ hj
        exact hi (Finset.mem_product.mp (hS (Finset.mem_filter.mp hj').2)).1
      simp [bits,T,hi,hn]
  have he : T = B ↔ S = B ×ˢ D := by
    constructor
    · intro h
      apply Finset.Subset.antisymm hS
      intro p hp
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
      have hi' : p.1 ∈ T := h.symm ▸ hi
      have hd : R p.1 = D := (Finset.mem_filter.mp hi').2
      have hj' : p.2 ∈ R p.1 := hd.symm ▸ hj
      exact (Finset.mem_filter.mp hj').2
    · rintro rfl
      apply Finset.Subset.antisymm ht
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨hi, Finset.Subset.antisymm (hr i) ?_⟩
      intro j hj
      exact Finset.mem_filter.mpr ⟨hj, Finset.mem_product.mpr ⟨hi,hj⟩⟩
  unfold comp
  rw [hv, hB.2 T ht]
  simp only [he]

noncomputable def dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) := Finset.univ.filter fun i => f (flip x {i}) ≠ f x

theorem dirs_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    (dirs f x).card ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

theorem sensitivity_comp {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    sensitivity (comp f g) ≤ sensitivity f * sensitivity g := by
  classical
  apply Finset.sup_le
  intro x _
  let v (i : I) := fun j : J => x (i,j)
  let u (i : I) := g (v i)
  let A := dirs f u
  let E (i : I) := (dirs g (v i)).image (Prod.mk i)
  have hsub : dirs (comp f g) x ⊆ A.biUnion E := by
    rintro ⟨i,j⟩ hp
    have hc := (Finset.mem_filter.mp hp).2
    let w (k : I) := g (fun l : J => flip x {(i,j)} (k,l))
    have hw : w i = g (flip (v i) {j}) := by
      apply congrArg g
      funext l
      simp [flip,v]
    have haway (k : I) (hk : k ≠ i) : w k = u k := by
      apply congrArg g
      funext l
      simp [flip,v,hk]
    change f w ≠ f u at hc
    have hg : g (flip (v i) {j}) ≠ u i := by
      intro he
      apply hc
      apply congrArg f
      funext k
      by_cases hk : k = i
      · subst k
        exact hw.trans he
      · exact haway k hk
    have hw' : w = flip u {i} := by
      funext k
      by_cases hk : k = i
      · subst k
        simp only [flip, Finset.mem_singleton, if_pos rfl, hw]
        cases hu : u i <;> cases hv : g (flip (v i) {j}) <;> simp_all
      · simpa [flip,hk] using haway k hk
    have hi : i ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw' ▸ hc⟩
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩,rfl⟩⟩
  change (dirs (comp f g) x).card ≤ _
  calc
    _ ≤ (A.biUnion E).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ A, (E i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, sensitivity g := Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans (dirs_le g (v i))
    _ = A.card * sensitivity g := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (dirs_le f u)

end Rect



end Problem
