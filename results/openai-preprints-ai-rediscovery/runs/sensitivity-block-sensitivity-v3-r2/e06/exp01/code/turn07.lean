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

namespace FCMin

noncomputable section

variable {I : Type}

def delta (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) : Bool :=
  f (flip x B) != f x

def Active (f : (I → Bool) → Bool) (i : I) : Prop :=
  ∃ x, f (flip x {i}) ≠ f x

theorem twice (B : Finset I) (x : I → Bool) : flip (flip x B) B = x := by
  classical
  funext i
  by_cases hi : i ∈ B <;> simp [flip, hi]

theorem commute (A B : Finset I) (x : I → Bool) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [flip, ha, hb]

theorem insert_flip (x : I → Bool) (A : Finset I) (j : I) (hj : j ∉ A) :
    flip x (insert j A) = flip (flip x A) {j} := by
  classical
  funext i
  by_cases hi : i = j
  · subst i
    simp [flip, hj]
  · simp [flip, hi]

theorem invariant_mask (f : (I → Bool) → Bool) (A : Finset I) :
    (∀ i ∈ A, ∀ z, f (flip z {i}) = f z) → ∀ x, f (flip x A) = f x := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro _ x
    have he : flip x ∅ = x := by funext i; simp [flip]
    rw [he]
  | @insert j A hj ih =>
    intro h x
    rw [insert_flip x A j hj, h j (Finset.mem_insert_self _ _)]
    exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) x

@[simp] theorem delta_true (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) :
    delta B f x = true ↔ f (flip x B) ≠ f x := by simp [delta]

@[simp] theorem delta_own (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) :
    delta B f (flip x B) = delta B f x := by
  unfold delta
  rw [twice]
  cases f x <;> cases f (flip x B) <;> rfl

theorem delta_comm (A B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) :
    delta A (delta B f) x = delta B (delta A f) x := by
  unfold delta
  rw [commute A B x]
  cases f x <;> cases f (flip x A) <;> cases f (flip x B) <;>
    cases f (flip (flip x B) A) <;> rfl

variable [Fintype I]

def star (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

def nbr (f : (I → Bool) → Bool) (i : I) : Finset I :=
  Finset.univ.filter fun j => Active (delta {i} f) j

@[simp] theorem mem_star (f : (I → Bool) → Bool) (x : I → Bool) (i : I) :
    i ∈ star f x ↔ delta {i} f x = true := by classical simp [star]

@[simp] theorem mem_nbr (f : (I → Bool) → Bool) (i j : I) :
    j ∈ nbr f i ↔ Active (delta {i} f) j := by classical simp [nbr]

theorem nbr_swap (f : (I → Bool) → Bool) (i j : I) (h : j ∈ nbr f i) :
    i ∈ nbr f j := by
  obtain ⟨x, hx⟩ := (mem_nbr _ _ _).mp h
  have he := (delta_true {j} (delta {i} f) x).mpr hx
  rw [delta_comm] at he
  exact (mem_nbr _ _ _).mpr ⟨x, (delta_true _ _ _).mp he⟩

theorem no_self (f : (I → Bool) → Bool) (i : I) : i ∉ nbr f i := by
  simp [Active]

def Separated (f : (I → Bool) → Bool) : Prop :=
  ∀ i j, j ∈ nbr f i → ∀ x, delta {i} f x = true →
    delta {i} f (flip x {j}) = false

theorem touches (f : (I → Bool) → Bool) (hs : Separated f)
    (i j : I) (x : I → Bool) (hx : i ∈ star f x) (hj : j ∈ nbr f i) :
    j ∈ star f x ∪ star f (flip x {i}) := by
  have hi := (mem_star f x i).mp hx
  have hout := hs i j hj x hi
  have ht := (delta_true {j} (delta {i} f) x).mpr (by rw [hout, hi]; decide)
  rw [delta_comm] at ht
  have hne := (delta_true _ _ _).mp ht
  rw [Finset.mem_union, mem_star, mem_star]
  cases ha : delta {j} f x <;> cases hb : delta {j} f (flip x {i}) <;> simp_all

theorem degree_le_six (f : (I → Bool) → Bool) (hs : Separated f)
    (hcap : ∀ x, sensitivityAt f x ≤ 4) (i : I)
    (x : I → Bool) (hx : i ∈ star f x) : (nbr f i).card ≤ 6 := by
  classical
  let y := flip x {i}
  have hy : i ∈ star f y := (mem_star f y i).mpr (by
    simpa [y] using (mem_star f x i).mp hx)
  have he : nbr f i ⊆ (star f x).erase i ∪ (star f y).erase i := by
    intro j hj
    have hji : j ≠ i := fun h => no_self f i (h ▸ hj)
    rcases Finset.mem_union.mp (touches f hs i j x hx hj) with ha | hb
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hji, ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hji, hb⟩)
  have h₁ := Finset.card_le_card he
  have h₂ := Finset.card_union_le ((star f x).erase i) ((star f y).erase i)
  have h₃ := Finset.card_erase_of_mem hx
  have h₄ := Finset.card_erase_of_mem hy
  have h₅ : (star f x).card ≤ 4 := hcap x
  have h₆ : (star f y).card ≤ 4 := hcap y
  omega

theorem remote_star (f : (I → Bool) → Bool)
    (hs : Separated f) (hcap : ∀ x, sensitivityAt f x ≤ 4)
    (i : I) (T R : Finset I) (hc : T.card = 3) (ht : T ⊆ nbr f i)
    (hreach : ∀ x, ∃ B : Finset I, B ⊆ T ∧ delta {i} f (flip x B) = true)
    (hd : Disjoint R (insert i T))
    (hr : ∀ r ∈ R, ∀ q ∈ insert i T, r ∉ nbr f q)
    (x : I → Bool) : (R ∩ star f x).card ≤ 1 := by
  classical
  obtain ⟨B, hB, hz⟩ := hreach x
  let z := flip x B
  let y := flip z {i}
  let F := R ∩ star f x
  have hiz : i ∈ star f z := (mem_star _ _ _).mpr hz
  have hiy : i ∈ star f y := by simpa [y] using hiz
  have hT : T ⊆ star f z ∪ star f y := fun j hj => touches f hs i j z hiz (ht hj)
  have inv (r : I) (h : r ∈ R) (q : I) (hq : q ∈ insert i T) (v : I → Bool) :
      delta {r} f (flip v {q}) = delta {r} f v := by
    by_contra hn
    exact hr r h q hq (nbr_swap f r q ((mem_nbr _ _ _).mpr ⟨v, hn⟩))
  have hF (r : I) (h : r ∈ F) : r ∈ star f z ∧ r ∈ star f y := by
    obtain ⟨hrR, hsx⟩ := Finset.mem_inter.mp h
    have hzx : delta {r} f z = delta {r} f x :=
      invariant_mask _ B (fun q hq => inv r hrR q (Finset.mem_insert_of_mem (hB hq))) x
    have hyz : delta {r} f y = delta {r} f z :=
      inv r hrR i (Finset.mem_insert_self _ _) z
    constructor <;> rw [mem_star]
    · exact hzx.trans ((mem_star _ _ _).mp hsx)
    · exact hyz.trans (hzx.trans ((mem_star _ _ _).mp hsx))
  have hdis : Disjoint F (insert i T) := Finset.disjoint_left.mpr
    (fun r h => Finset.disjoint_left.mp hd (Finset.mem_inter.mp h).1)
  have hiF : i ∉ F := fun hm =>
    Finset.disjoint_left.mp hdis hm (Finset.mem_insert_self _ _)
  have hiT : i ∉ T := fun hm => no_self f i (ht hm)
  have hu : F ∪ insert i T ⊆ star f z ∪ star f y :=
    Finset.union_subset (fun r h => Finset.mem_union_left _ (hF r h).1)
      (Finset.insert_subset (Finset.mem_union_left _ hiz) hT)
  have hh : insert i F ⊆ star f z ∩ star f y :=
    Finset.insert_subset (Finset.mem_inter.mpr ⟨hiz, hiy⟩)
      (fun r h => Finset.mem_inter.mpr (hF r h))
  have h₁ := Finset.card_le_card hu
  have h₂ := Finset.card_le_card hh
  rw [Finset.card_union_of_disjoint hdis, Finset.card_insert_of_notMem hiT, hc] at h₁
  rw [Finset.card_insert_of_notMem hiF] at h₂
  have h₃ := Finset.card_union_add_card_inter (star f z) (star f y)
  have h₄ : (star f z).card ≤ 4 := hcap z
  have h₅ : (star f y).card ≤ 4 := hcap y
  change F.card ≤ 1
  omega

end
end FCMin



end Problem
