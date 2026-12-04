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

namespace MenuThreeAll

variable {I : Type} [DecidableEq I] [Fintype I]

def up (f : Finset I → Bool) (S : Finset I) :=
  Finset.univ.filter fun i => i ∉ S ∧ f (insert i S) ≠ f S

def dn (f : Finset I → Bool) (S : Finset I) :=
  S.filter fun i => f (S.erase i) ≠ f S

def Cap (f : Finset I → Bool) : Prop :=
  ∀ S, (up f S).card + 3 * (dn f S).card ≤ if f S then 9 else 3

def top (f : Finset I → Bool) (B : Finset I) : Finset I :=
  Finset.univ.filter fun i => f (insert i B) = true

theorem mem_top (f : Finset I → Bool) (B : Finset I) (i : I) :
    i ∈ top f B ↔ f (insert i B) = true := by simp [top]

theorem self_top {f : Finset I → Bool} {B : Finset I} (h : f B = true) :
    B ⊆ top f B := fun i hi => (mem_top _ _ _).mpr (by rwa [Finset.insert_eq_of_mem hi])

-- Along an accepting edge the set of good directions does not change:
-- a rejecting upper corner cannot have two accepting deletions, and a
-- rejecting intermediate corner cannot have both an accepting deletion and rise.
theorem edge_top {f : Finset I → Bool} (H : Cap f) (S : Finset I) (j : I)
    (hS : f S = true) (hj : f (insert j S) = true) :
    top f (insert j S) = top f S := by
  ext k
  rw [mem_top, mem_top]
  by_cases hjS : j ∈ S
  · rw [Finset.insert_eq_of_mem hjS]
  by_cases hkS : k ∈ S
  · simp [Finset.insert_eq_of_mem hkS,
      Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hkS : k ∈ insert j S), hj, hS]
  by_cases hkj : k = j
  · subst k
    simp
  let X := insert k (insert j S)
  have he₁ : X.erase k = insert j S := Finset.erase_insert (by simp [hkj, hkS])
  have he₂ : X.erase j = insert k S := by
    dsimp [X]
    rw [Finset.insert_comm k j]
    exact Finset.erase_insert (by simp [Ne.symm hkj, hjS])
  constructor
  · intro hx
    cases hv : f (insert k S) with
    | true => rfl
    | false =>
      have hd : k ∈ dn f (insert k S) := by simp [dn, Finset.erase_insert hkS, hS, hv]
      have hjoin : f (insert j (insert k S)) = true := by rwa [Finset.insert_comm j k]
      have hu : j ∈ up f (insert k S) := by simp [up, Ne.symm hkj, hjS, hjoin, hv]
      have h₀ := Finset.card_pos.mpr ⟨k, hd⟩
      have h₁ := Finset.card_pos.mpr ⟨j, hu⟩
      have hc := H (insert k S)
      simp [hv] at hc
      omega
  · intro hk
    change f X = true
    cases hv : f X with
    | true => rfl
    | false =>
      have h₁ : k ∈ dn f X := Finset.mem_filter.mpr
        ⟨by simp [X], by simp [he₁, hj, hv]⟩
      have h₂ : j ∈ dn f X := Finset.mem_filter.mpr
        ⟨by simp [X], by simp [he₂, hk, hv]⟩
      have hs : ({k,j} : Finset I) ⊆ dn f X :=
        Finset.insert_subset h₁ (Finset.singleton_subset_iff.mpr h₂)
      have hh : 2 ≤ (dn f X).card := by simpa [hkj] using Finset.card_le_card hs
      have hc := H X
      simp [hv] at hc
      omega

theorem face {f : Finset I → Bool} (H : Cap f) (B S : Finset I)
    (hB : f B = true) (hBS : B ⊆ S) (hSt : S ⊆ top f B) :
    f S = true ∧ top f S = top f B := by
  suffices hh : ∀ D ⊆ top f B, f (B ∪ D) = true ∧ top f (B ∪ D) = top f B by
    simpa [Finset.union_eq_right.mpr hBS] using hh S hSt
  intro D
  induction D using Finset.induction_on with
  | empty => simp [hB]
  | @insert j D hj ih =>
    intro hsub
    obtain ⟨ha, he⟩ := ih (fun i hi => hsub (Finset.mem_insert_of_mem hi))
    have hjt : j ∈ top f (B ∪ D) := he ▸ hsub (Finset.mem_insert_self _ _)
    have hnew := (mem_top _ _ _).mp hjt
    have eq : B ∪ insert j D = insert j (B ∪ D) := by ext i; simp; tauto
    rw [eq]
    exact ⟨hnew, (edge_top H _ _ ha hnew).trans he⟩

-- If A lies below B's top and at most one bit of B lies outside A's
-- top, the two positive intervals meet or are adjacent, hence have the same top.
theorem near {f : Finset I → Bool} (H : Cap f) {A B : Finset I}
    (ha : f A = true) (hb : f B = true) (hab : A ⊆ top f B)
    (hmiss : (B \ top f A).card ≤ 1) : top f A = top f B := by
  let Y := A ∪ (B ∩ top f A)
  have hY := face H A Y ha Finset.subset_union_left
    (Finset.union_subset (self_top ha) Finset.inter_subset_right)
  have hX := face H B (A ∪ B) hb Finset.subset_union_right
    (Finset.union_subset hab (self_top hb))
  by_cases h : B \ top f A = ∅
  · have hs : B ⊆ top f A := Finset.sdiff_eq_empty_iff_subset.mp h
    have he : Y = A ∪ B := by simp [Y, Finset.inter_eq_left.mpr hs]
    exact hY.2.symm.trans (he ▸ hX.2)
  · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (B \ top f A).card = 1 by omega)
    have he : insert j Y = A ∪ B := by
      have hbit (i : I) : i ∈ B ∧ i ∉ top f A ↔ i = j := by
        simpa only [Finset.mem_sdiff, Finset.mem_singleton] using
          (show i ∈ B \ top f A ↔ i ∈ ({j} : Finset I) by rw [hj])
      ext i
      simp only [Y, Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
      specialize hbit i
      tauto
    have hstep := edge_top H Y j hY.1 (he ▸ hX.1)
    rw [he] at hstep
    exact hY.2.symm.trans (hstep.symm.trans hX.2)

theorem separated {f : Finset I → Bool} (H : Cap f) {A B : Finset I}
    (ha : f A = true) (hb : f B = true) (hne : top f A ≠ top f B) :
    2 ≤ (A \ top f B).card + (B \ top f A).card := by
  by_contra! h
  by_cases h₁ : (A \ top f B).card = 0
  · exact hne (near H ha hb (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h₁))
      (by omega))
  · have h₂ : (B \ top f A).card = 0 := by omega
    exact hne (near H hb ha (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h₂))
      (by omega)).symm

-- Within one component, the complement of a maximal rejecting input on
-- its top face hits every accepting row of the component and costs ≤3.
theorem component_hit {f : Finset I → Bool} (H : Cap f) (hz : f ∅ = false)
    (U : Finset I) : ∃ C : Finset I, C.card ≤ 3 ∧
      ∀ B, f B = true → top f B = U → (B ∩ C).Nonempty := by
  let Z := U.powerset.filter fun S => f S = false
  have h0 : (∅ : Finset I) ∈ Z := by simp [Z, hz]
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨_, h0⟩
  obtain ⟨hpow, hS⟩ := Finset.mem_filter.mp hSZ
  have hs := Finset.mem_powerset.mp hpow
  refine ⟨U \ S, ?_, ?_⟩
  · have hsub : U \ S ⊆ up f S := by
      intro i hi
      obtain ⟨hiU, hiS⟩ := Finset.mem_sdiff.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS, ?_⟩
      intro he
      have hm := hmax (insert i S) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs), he.trans hS⟩)
      simp [hiS] at hm
    have hc := H S
    simp [hS] at hc
    exact (Finset.card_le_card hsub).trans (by omega)
  · intro B hB ht
    by_contra hn
    have hBS : B ⊆ S := by
      intro i hi
      by_contra hiS
      exact hn ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_sdiff.mpr
        ⟨ht ▸ self_top hB hi, hiS⟩⟩⟩
    have hh := (face H B S hB hBS (ht ▸ hs)).1
    simp [hS] at hh

-- A symmetric fractional covering criterion: the two directed cover
-- incidences average to at least one, not necessarily one in each direction.
theorem symmetric_price {K : Type} [Fintype K] (B C : K → Finset I) (w : K → ℝ)
    (hw : ∀ a, 0 ≤ w a) (c : ℕ) (hc : ∀ a, (C a).card ≤ c)
    (hp : ∀ a b, 2 ≤ (B b ∩ C a).card + (B a ∩ C b).card)
    (hl : ∀ i, (∑ a : K, if i ∈ B a then w a else 0) ≤ 1) :
    ∑ a : K, w a ≤ c := by
  let V := fun a b : K => ((B b ∩ C a).card : ℝ) * w b
  have hrow (a : K) : ∑ b, V a b ≤ c := by
    have he (b : K) : V a b = ∑ i ∈ C a, if i ∈ B b then w b else 0 := by
      rw [← Finset.sum_filter]
      have eq : (C a).filter (fun i => i ∈ B b) = B b ∩ C a := by ext; simp [and_comm]
      simp [V, eq]
    simp_rw [he]
    rw [Finset.sum_comm]
    have hh := Finset.sum_le_sum (s := C a) (g := fun _ => (1 : ℝ)) (fun i _ => hl i)
    exact hh.trans (by simpa using (show ((C a).card : ℝ) ≤ c by exact_mod_cast hc a))
  have hpair (a b : K) : 2 * w a * w b ≤ w a * V a b + w b * V b a := by
    have hh : (2 : ℝ) ≤ ((B b ∩ C a).card : ℝ) + ((B a ∩ C b).card : ℝ) := by
      exact_mod_cast hp a b
    have := mul_le_mul_of_nonneg_right hh (mul_nonneg (hw a) (hw b))
    dsimp [V]
    linarith only [this]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ => hpair a b))
  have hswap : (∑ a : K, ∑ b : K, w b * V b a) = ∑ b : K, ∑ a : K, w b * V b a :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib, hswap, ← Finset.mul_sum] at hsum
  have hlim := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    mul_le_mul_of_nonneg_left (hrow a) (hw a))
  rw [← Finset.sum_mul] at hlim
  have he : (∑ a : K, 2 * w a * (∑ b : K, w b)) =
      2 * (∑ a : K, w a) * (∑ b : K, w b) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  by_contra! h
  have hpos : 0 < ∑ a : K, w a := lt_of_le_of_lt (by positivity : 0 ≤ (c : ℝ)) h
  nlinarith only [hsum, he, hlim, mul_pos hpos (sub_pos.mpr h)]

theorem fractional_bound {K : Type} [Fintype K] {f : Finset I → Bool}
    (H : Cap f) (hz : f ∅ = false) (A : K → Finset I) (w : K → ℝ)
    (hw : ∀ a, 0 ≤ w a) (ha : ∀ a, f (A a) = true)
    (hl : ∀ i, (∑ a : K, if i ∈ A a then w a else 0) ≤ 1) :
    ∑ a : K, w a ≤ 9 := by
  classical
  have shrink (a : K) : ∃ B ⊆ A a, f B = true ∧ ∀ j ∈ B, f (B.erase j) = false := by
    let V := (A a).powerset.filter fun S => f S = true
    have hA : A a ∈ V := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ha a⟩
    obtain ⟨B, hb, hmin⟩ := V.exists_min_image Finset.card ⟨_, hA⟩
    obtain ⟨hpow, hB⟩ := Finset.mem_filter.mp hb
    have hs := Finset.mem_powerset.mp hpow
    refine ⟨B, hs, hB, ?_⟩
    intro j hj
    cases hv : f (B.erase j) with
    | false => rfl
    | true =>
      have hc := hmin (B.erase j) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hs), hv⟩)
      have he := Finset.card_erase_of_mem hj
      have hp := Finset.card_pos.mpr ⟨j, hj⟩
      omega
  choose B hsub hb hdel using shrink
  choose C hC hhit using fun a => component_hit H hz (top f (B a))
  let D := fun a => (Finset.univ : Finset I) \ top f (B a)
  have hD (a : K) : (D a).card ≤ 6 := by
    have hne : (B a).Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun he => by have h := hb a; simp [he, hz] at h)
    obtain ⟨i, hi⟩ := hne
    have hd : i ∈ dn f (B a) := Finset.mem_filter.mpr ⟨hi, by simp [hdel a i hi, hb a]⟩
    have hp := Finset.card_pos.mpr ⟨i, hd⟩
    have hs : D a ⊆ up f (B a) := by
      intro j hj
      have hn := (Finset.mem_sdiff.mp hj).2
      have hnt : f (insert j (B a)) ≠ true := fun h => hn ((mem_top _ _ _).mpr h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hn (self_top (hb a) h),
        by simpa [hb a] using hnt⟩
    have hc := H (B a)
    simp [hb a] at hc
    exact (Finset.card_le_card hs).trans (by omega)
  apply symmetric_price B (fun a => C a ∪ D a) w hw 9
  · intro a
    exact (Finset.card_union_le _ _).trans (by have := hC a; have := hD a; omega)
  · intro a b
    by_cases he : top f (B a) = top f (B b)
    · obtain ⟨i, hi⟩ := hhit a (B b) (hb b) he.symm
      obtain ⟨j, hj⟩ := hhit b (B a) (hb a) he
      obtain ⟨hiB, hiC⟩ := Finset.mem_inter.mp hi
      obtain ⟨hjB, hjC⟩ := Finset.mem_inter.mp hj
      have h₁ := Finset.card_pos.mpr (show (B b ∩ (C a ∪ D a)).Nonempty from
        ⟨i, Finset.mem_inter.mpr ⟨hiB, Finset.mem_union_left _ hiC⟩⟩)
      have h₂ := Finset.card_pos.mpr (show (B a ∩ (C b ∪ D b)).Nonempty from
        ⟨j, Finset.mem_inter.mpr ⟨hjB, Finset.mem_union_left _ hjC⟩⟩)
      omega
    · have h₀ := separated H (hb b) (hb a) (Ne.symm he)
      have hs (x y : K) : B x \ top f (B y) ⊆ B x ∩ (C y ∪ D y) := by
        intro j hj
        obtain ⟨hjB, hnt⟩ := Finset.mem_sdiff.mp hj
        exact Finset.mem_inter.mpr ⟨hjB, Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnt⟩)⟩
      exact h₀.trans (Nat.add_le_add (Finset.card_le_card (hs b a)) (Finset.card_le_card (hs a b)))
  · intro i
    refine le_trans ?_ (hl i)
    apply Finset.sum_le_sum
    intro a _
    by_cases hi : i ∈ B a
    · simp [hi, hsub a hi]
    · simp only [if_neg hi]
      split_ifs <;> first | exact hw a | exact le_rfl

end MenuThreeAll



end Problem
