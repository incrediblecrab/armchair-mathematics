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

namespace FCQuart

noncomputable section

variable {I : Type}

def D (i : I) (f : (I → Bool) → Bool) (x : I → Bool) : Bool :=
  f x != f (flip x {i})

def Active (f : (I → Bool) → Bool) (i : I) : Prop := ∃ x, D i f x = true

def mix : List I → ((I → Bool) → Bool) → (I → Bool) → Bool
  | [], f => f
  | i :: L, f => mix L (D i f)

theorem twice (i : I) (x : I → Bool) : flip (flip x {i}) {i} = x := by
  classical
  funext t
  by_cases h : t = i <;> simp [flip, h]

theorem commute (i j : I) (x : I → Bool) :
    flip (flip x {i}) {j} = flip (flip x {j}) {i} := by
  classical
  funext t
  simp only [flip, Finset.mem_singleton]
  split_ifs <;> rfl

theorem swap (i j : I) (f : (I → Bool) → Bool) : D i (D j f) = D j (D i f) := by
  funext x
  simp only [D, commute i j x]
  cases f x <;> cases f (flip x {i}) <;> cases f (flip x {j}) <;>
    cases f (flip (flip x {j}) {i}) <;> rfl

theorem self_false (i : I) (f : (I → Bool) → Bool) : D i (D i f) = fun _ => false := by
  funext x
  simp only [D, twice]
  cases f x <;> cases f (flip x {i}) <;> rfl

theorem mix_false (L : List I) : mix L (fun _ => false) = fun _ => false := by
  induction L with
  | nil => rfl
  | cons i L ih => exact ih

theorem mix_nonzero (L : List I) (f : (I → Bool) → Bool)
    (h : ∃ x, mix L f x = true) : ∃ x, f x = true := by
  by_contra! hn
  have he : f = fun _ => false := by funext x; simpa using hn x
  simp [he, mix_false] at h

theorem active_lift (i j : I) (f : (I → Bool) → Bool) (h : Active (D i f) j) :
    Active f j := by
  obtain ⟨x, hx⟩ := h
  rw [swap] at hx
  exact mix_nonzero [i] (D j f) ⟨x,hx⟩

theorem mix_clique (L : List I) (f : (I → Bool) → Bool)
    (h : ∃ x, mix L f x = true) :
    L.Nodup ∧ (∀ t ∈ L, Active f t) ∧
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Active (D a f) b := by
  induction L generalizing f with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hd,ha,hc⟩ := ih (D i f) h
    have hi : i ∉ L := by
      intro hm
      obtain ⟨x,hx⟩ := ha i hm
      simp [self_false] at hx
    refine ⟨List.nodup_cons.mpr ⟨hi,hd⟩, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact mix_nonzero L (D _ f) h
      · exact active_lift _ _ _ (ha _ ht)
    · intro a ha' b hb hab
      rcases List.mem_cons.mp ha' with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact (hab rfl).elim
        · exact ha _ hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · obtain ⟨x,hx⟩ := ha a ha'
          exact ⟨x, by rwa [swap]⟩
        · have hh := hc a ha' b hb hab
          rw [swap a i f] at hh
          exact active_lift _ _ _ hh

def Degree : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | k + 1, f => ∀ i : I, Degree k (D i f)

theorem fourth_constant (f : (I → Bool) → Bool) (hf : Degree 4 f) (i j k l : I)
    (h : ∃ x, mix [i,j,k,l] f x = true) : ∀ x, mix [i,j,k,l] f x = true := by
  obtain ⟨y,hy⟩ := h
  exact fun x => (hf i j k l x y).trans hy

variable [Fintype I]

def mass (f : (I → Bool) → Bool) : ℕ := ∑ x, (f x).toNat

theorem mass_D (f : (I → Bool) → Bool) (i : I) : mass (D i f) ≤ 2 * mass f := by
  classical
  let E : (I → Bool) ≃ (I → Bool) :=
    ⟨fun x => flip x {i}, fun x => flip x {i}, twice i, twice i⟩
  have hh (x : I → Bool) : (D i f x).toNat ≤ (f x).toNat + (f (flip x {i})).toNat := by
    unfold D
    cases f x <;> cases f (flip x {i}) <;> decide
  have hs : (∑ x, (f (flip x {i})).toNat) = mass f := E.sum_comp (fun x => (f x).toNat)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hh x)
  rw [Finset.sum_add_distrib, hs] at he
  change mass (D i f) ≤ mass f + mass f at he
  omega

theorem exists_active (f : (I → Bool) → Bool) (hn : ∃ x, f x = true)
    (hm : mass f < Fintype.card (I → Bool)) : ∃ i, Active f i := by
  classical
  by_contra! h
  have hinv (i : I) (x : I → Bool) : f (flip x {i}) = f x := by
    by_contra hh
    exact h i ⟨x, by simpa [D, ne_comm] using hh⟩
  have hmask (B : Finset I) (x : I → Bool) : f (flip x B) = f x := by
    induction B using Finset.induction_on with
    | empty => exact congrArg f (by funext t; simp [flip])
    | @insert j B hj ih =>
      have he : flip x (insert j B) = flip (flip x B) {j} := by
        funext t
        by_cases ht : t = j
        · subst t
          simp [flip,hj]
        · simp [flip,ht]
      rw [he, hinv, ih]
  obtain ⟨z,hz⟩ := hn
  have hall (x : I → Bool) : f x = true := by
    let B := Finset.univ.filter fun t => z t ≠ x t
    have he : flip z B = x := by
      funext t
      simp only [B,flip,Finset.mem_filter,Finset.mem_univ,true_and]
      cases z t <;> cases x t <;> simp
    rw [← he,hmask,hz]
  simp [mass,hall] at hm

/-- A light nonzero derivative forces a quartic monomial through its coordinate.
No algebraic-degree assumption is needed to find the mixed derivative. -/
theorem light_quartet (f : (I → Bool) → Bool) (i : I) (ha : Active f i)
    (h : 4 * mass (D i f) < Fintype.card (I → Bool)) :
    ∃ j k l : I, ∃ x, mix [i,j,k,l] f x = true := by
  obtain ⟨j,hj⟩ := exists_active (D i f) ha (by omega)
  have h₂ := mass_D (D i f) j
  obtain ⟨k,hk⟩ := exists_active (D j (D i f)) hj (by omega)
  have h₃ := mass_D (D j (D i f)) k
  obtain ⟨l,hl⟩ := exists_active (D k (D j (D i f))) hk (by omega)
  exact ⟨j,k,l,hl⟩

theorem weight_lower (k : ℕ) (f : (I → Bool) → Bool) (hd : Degree k f)
    (hn : ∃ x, f x = true) : Fintype.card (I → Bool) ≤ 2 ^ k * mass f := by
  classical
  induction k generalizing f with
  | zero =>
    obtain ⟨y,hy⟩ := hn
    have hall (x : I → Bool) : f x = true := (hd x y).trans hy
    simp [mass,hall]
  | succ k ih =>
    by_contra! hh
    have hp : 1 ≤ (2 : ℕ) ^ (k+1) := by positivity
    have hmul := Nat.mul_le_mul_right (mass f) hp
    obtain ⟨i,hi⟩ := exists_active f hn (by omega)
    have hl := ih _ (hd i) hi
    have hu := Nat.mul_le_mul_left (2 ^ k) (mass_D f i)
    rw [← Nat.mul_assoc, ← pow_succ] at hu
    omega

end
end FCQuart



end Problem
