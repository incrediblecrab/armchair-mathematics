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

namespace FCBasis

noncomputable section

variable {I : Type}

def delta (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) : Bool :=
  f (flip x B) != f x

def Degree : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | k + 1, f => ∀ B : Finset I, Degree k (delta B f)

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

variable [Fintype I]

def supp (f : (I → Bool) → Bool) : Finset (I → Bool) :=
  Finset.univ.filter fun x => f x = true

@[simp] theorem mem_supp (f : (I → Bool) → Bool) (x : I → Bool) :
    x ∈ supp f ↔ f x = true := by classical simp [supp]

theorem active_of_diff (f : (I → Bool) → Bool) (x y : I → Bool)
    (hne : f x ≠ f y) : ∃ i, Active f i := by
  classical
  by_contra hn
  have hall (i : I) (z : I → Bool) : f (flip z {i}) = f z := by
    by_contra h
    exact hn ⟨i, z, h⟩
  let B := Finset.univ.filter fun i => x i ≠ y i
  have he : flip x B = y := by
    funext i
    simp only [flip, B, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> cases y i <;> simp
  have hh := invariant_mask f B (fun i _ => hall i) x
  rw [he] at hh
  exact hne hh.symm

theorem active_lift (f : (I → Bool) → Bool) (B : Finset I) (t : I)
    (h : Active (delta B f) t) : Active f t := by
  classical
  obtain ⟨v, hv⟩ := h
  by_contra hn
  have hall (x : I → Bool) : f (flip x {t}) = f x := by
    by_contra h
    exact hn ⟨x, h⟩
  apply hv
  unfold delta
  rw [commute {t} B v, hall (flip v B), hall v]

def shiftEquiv (B : Finset I) : (I → Bool) ≃ (I → Bool) where
  toFun x := flip x B
  invFun x := flip x B
  left_inv := twice B
  right_inv := twice B

theorem delta_bound (B : Finset I) (f : (I → Bool) → Bool) :
    (supp (delta B f)).card ≤ 2 * (supp f).card := by
  classical
  have he : supp (fun x => f (flip x B)) = (supp f).map (shiftEquiv B).toEmbedding := by
    ext x
    rw [mem_supp, Finset.mem_map]
    constructor
    · intro hx
      exact ⟨flip x B, (mem_supp _ _).mpr hx, twice B x⟩
    · rintro ⟨y, hy, he⟩
      change flip y B = x at he
      rw [← he, twice]
      exact (mem_supp _ _).mp hy
  have hin : supp (delta B f) ⊆ supp f ∪ supp (fun x => f (flip x B)) := by
    intro x hx
    have hn := (mem_supp _ _).mp hx
    change (f (flip x B) != f x) = true at hn
    simp only [Finset.mem_union, mem_supp]
    cases h₁ : f x <;> cases h₂ : f (flip x B) <;> simp_all
  have ha := Finset.card_le_card hin
  have hb := Finset.card_union_le (supp f) (supp (fun x => f (flip x B)))
  rw [he, Finset.card_map] at hb
  omega

/-- A minimum-weight degree-k function can be reached in every fiber of one
fixed k-coordinate set. All k coordinates are active. -/
theorem hitting_basis (k : ℕ) (f : (I → Bool) → Bool)
    (hd : Degree k f) (hn : ∃ x, f x = true)
    (ht : 2 ^ k * (supp f).card ≤ Fintype.card (I → Bool)) :
    ∃ T : Finset I, T.card = k ∧ (∀ t ∈ T, Active f t) ∧
      ∀ y, ∃ B : Finset I, B ⊆ T ∧ f (flip y B) = true := by
  classical
  induction k generalizing f with
  | zero =>
    obtain ⟨x, hx⟩ := hn
    refine ⟨∅, rfl, by simp, fun y => ⟨∅, Finset.Subset.rfl, ?_⟩⟩
    exact (hd _ x).trans hx
  | succ k ih =>
    have hnf : ¬ ∀ x, f x = true := by
      intro hall
      have he : supp f = Finset.univ := by ext x; simp [hall]
      rw [he, Finset.card_univ] at ht
      have hpow : 2 ≤ (2 : ℕ) ^ (k + 1) := by
        rw [pow_succ]
        have := (by positivity : 0 < (2 : ℕ) ^ k)
        omega
      have hm := Nat.mul_le_mul_right (Fintype.card (I → Bool)) hpow
      have hp : 0 < Fintype.card (I → Bool) := Fintype.card_pos
      omega
    obtain ⟨x, hx⟩ := hn
    obtain ⟨z, hz⟩ := not_forall.mp hnf
    obtain ⟨j, u, hu⟩ := active_of_diff f z x (by rwa [hx])
    let g := delta {j} f
    have hgu : g u = true := by
      change (f (flip u {j}) != f u) = true
      cases h₁ : f (flip u {j}) <;> cases h₂ : f u <;> simp_all
    have hgt : 2 ^ k * (supp g).card ≤ Fintype.card (I → Bool) := by
      calc
        _ ≤ 2 ^ k * (2 * (supp f).card) := Nat.mul_le_mul_left _ (delta_bound {j} f)
        _ = 2 ^ (k + 1) * (supp f).card := by simp only [pow_succ, Nat.mul_assoc]
        _ ≤ _ := ht
    obtain ⟨T, hc, ha, hr⟩ := ih g (hd {j}) ⟨u, hgu⟩ hgt
    have hj : j ∉ T := by
      intro h
      obtain ⟨v, hv⟩ := ha j h
      apply hv
      change (f (flip (flip v {j}) {j}) != f (flip v {j})) = (f (flip v {j}) != f v)
      rw [twice]
      cases f v <;> cases f (flip v {j}) <;> rfl
    refine ⟨insert j T, by simp [hc, hj], ?_, ?_⟩
    · intro t h
      rcases Finset.mem_insert.mp h with he | hm
      · exact he.symm ▸ (show Active f j from ⟨u, hu⟩)
      · exact active_lift f {j} t (ha t hm)
    · intro y
      obtain ⟨B, hB, hcross⟩ := hr y
      by_cases hh : f (flip y B) = true
      · exact ⟨B, hB.trans (Finset.subset_insert _ _), hh⟩
      · refine ⟨insert j B, Finset.insert_subset_insert _ hB, ?_⟩
        rw [insert_flip y B j (fun h => hj (hB h))]
        change (f (flip (flip y B) {j}) != f (flip y B)) = true at hcross
        cases h₁ : f (flip (flip y B) {j}) <;> cases h₂ : f (flip y B) <;> simp_all

end
end FCBasis



end Problem
