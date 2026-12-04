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

def Degree : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | k + 1, f => ∀ B : Finset I, Degree k (delta B f)

theorem twice (B : Finset I) (x : I → Bool) : flip (flip x B) B = x := by
  classical
  funext i
  by_cases hi : i ∈ B <;> simp [flip, hi]

def shiftEquiv (B : Finset I) : (I → Bool) ≃ (I → Bool) where
  toFun x := flip x B
  invFun x := flip x B
  left_inv := twice B
  right_inv := twice B

variable [Fintype I]

def supp (f : (I → Bool) → Bool) : Finset (I → Bool) :=
  Finset.univ.filter fun x => f x = true

@[simp] theorem mem_supp (f : (I → Bool) → Bool) (x : I → Bool) :
    x ∈ supp f ↔ f x = true := by
  classical
  simp [supp]

theorem card_shift (B : Finset I) (f : (I → Bool) → Bool) :
    (supp (fun x => f (flip x B))).card = (supp f).card := by
  classical
  have he : supp (fun x => f (flip x B)) = (supp f).map (shiftEquiv B).toEmbedding := by
    ext x
    rw [mem_supp, Finset.mem_map]
    constructor
    · intro hx
      exact ⟨flip x B, (mem_supp _ _).mpr hx, twice B x⟩
    · rintro ⟨y, hy, he⟩
      change flip y B = x at he
      change f (flip x B) = true
      rw [← he, twice]
      exact (mem_supp _ _).mp hy
  rw [he, Finset.card_map]

theorem delta_subset (B : Finset I) (f : (I → Bool) → Bool) :
    supp (delta B f) ⊆ supp f ∪ supp (fun x => f (flip x B)) := by
  classical
  intro x hx
  have hn := (mem_supp _ _).mp hx
  change (f (flip x B) != f x) = true at hn
  simp only [Finset.mem_union, mem_supp]
  cases h₁ : f x <;> cases h₂ : f (flip x B) <;> simp_all

theorem delta_bound (B : Finset I) (f : (I → Bool) → Bool) :
    (supp (delta B f)).card ≤ 2 * (supp f).card := by
  classical
  have ha := Finset.card_le_card (delta_subset B f)
  have hb := Finset.card_union_le (supp f) (supp (fun x => f (flip x B)))
  rw [card_shift] at hb
  omega

theorem delta_strict (B : Finset I) (f : (I → Bool) → Bool)
    (x : I → Bool) (hx : f x = true) (hy : f (flip x B) = true) :
    (supp (delta B f)).card < 2 * (supp f).card := by
  classical
  have hn : x ∉ supp (delta B f) := by simp [delta, hx, hy]
  have hm : x ∈ supp f ∪ supp (fun z => f (flip z B)) :=
    Finset.mem_union_left _ ((mem_supp _ _).mpr hx)
  have ha := Finset.card_le_card (Finset.insert_subset hm (delta_subset B f))
  have hi : (insert x (supp (delta B f))).card = (supp (delta B f)).card + 1 := by
    simp [hn]
  have hb := Finset.card_union_le (supp f) (supp (fun z => f (flip z B)))
  rw [card_shift] at hb
  omega

private theorem full_lower (k : ℕ) (f : (I → Bool) → Bool) (hf : ∀ x, f x = true) :
    Fintype.card (I → Bool) ≤ 2 ^ k * (supp f).card := by
  classical
  have he : supp f = Finset.univ := by ext x; simp [hf]
  rw [he, Finset.card_univ]
  have h₀ : 0 < (2 : ℕ) ^ k := by positivity
  have h₁ : 1 ≤ (2 : ℕ) ^ k := by omega
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (Fintype.card (I → Bool)) h₁

theorem weight_lower (k : ℕ) (f : (I → Bool) → Bool)
    (hd : Degree k f) (hn : ∃ x, f x = true) :
    Fintype.card (I → Bool) ≤ 2 ^ k * (supp f).card := by
  classical
  induction k generalizing f with
  | zero =>
    obtain ⟨x, hx⟩ := hn
    exact full_lower 0 f fun y => (hd y x).trans hx
  | succ k ih =>
    by_cases hall : ∀ x, f x = true
    · exact full_lower _ _ hall
    obtain ⟨y, hy⟩ := not_forall.mp hall
    obtain ⟨x, hx⟩ := hn
    let B := Finset.univ.filter fun i => x i ≠ y i
    have hxy : flip x B = y := by
      funext i
      simp only [flip, B, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x i <;> cases y i <;> simp
    have hfy : f y = false := by cases hh : f y <;> simp_all
    have hv : delta B f x = true := by simp [delta, hxy, hx, hfy]
    calc
      Fintype.card (I → Bool) ≤ 2 ^ k * (supp (delta B f)).card :=
        ih _ (hd B) ⟨x, hv⟩
      _ ≤ 2 ^ k * (2 * (supp f).card) := Nat.mul_le_mul_left _ (delta_bound B f)
      _ = 2 ^ (k + 1) * (supp f).card := by simp only [pow_succ, Nat.mul_assoc]

/-- Every translate of a minimum-weight support either equals it or misses it. -/
theorem tight_period_of_overlap (k : ℕ) (f : (I → Bool) → Bool)
    (hd : Degree (k + 1) f)
    (ht : 2 ^ (k + 1) * (supp f).card = Fintype.card (I → Bool))
    (B : Finset I) (x : I → Bool) (hx : f x = true) (hBx : f (flip x B) = true) :
    ∀ y, f (flip y B) = f y := by
  intro y
  by_contra hn
  have hv : delta B f y = true := by
    unfold delta
    cases h₁ : f (flip y B) <;> cases h₂ : f y <;> simp_all
  have hl := weight_lower k (delta B f) (hd B) ⟨y, hv⟩
  have hs := delta_strict B f x hx hBx
  have hm := Nat.mul_lt_mul_of_pos_left hs (by positivity : 0 < (2 : ℕ) ^ k)
  have he : 2 ^ k * (2 * (supp f).card) = 2 ^ (k + 1) * (supp f).card := by
    simp only [pow_succ, Nat.mul_assoc]
  rw [he, ht] at hm
  exact (not_lt_of_ge hl) hm

end
end FCMin



end Problem
