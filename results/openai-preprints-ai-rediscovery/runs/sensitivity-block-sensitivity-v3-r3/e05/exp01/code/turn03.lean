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
open scoped Classical

namespace Problem.CubeSAT

theorem flip_erase {I : Type} (x : I → Bool) (B : Finset I) {i : I}
    (hi : i ∈ B) : flip (flip x B) {i} = flip x (B.erase i) := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

theorem minimal_block_size {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (B : Finset I)
    (hb : f (flip x B) ≠ f x)
    (hm : ∀ A ⊂ B, f (flip x A) = f x) : B.card ≤ sensitivity f := by
  classical
  calc
    B.card ≤ sensitivityAt f (flip x B) := by
      unfold sensitivityAt
      apply Finset.card_le_card
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [flip_erase x B hi, hm _ (Finset.erase_ssubset hi)]
      exact Ne.symm hb
    _ ≤ sensitivity f :=
      Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

end Problem.CubeSAT

-- from e01/library/l01
namespace Problem.CubeSAT

def edgeMask {w : Nat} (t : BitVec w) (h : Nat) : BitVec w :=
  let lo := BitVec.ofNat w ((2^w - 1) / (2^h + 1))
  t ^^^ (((t &&& lo) <<< h) ||| ((t >>> h) &&& lo))

def noThird {w : Nat} (one two : BitVec w) : List (BitVec w) → Prop
  | [] => True
  | e :: es => (two &&& e) = 0 ∧ noThird (one ||| e) (two ||| (one &&& e)) es

def admissible {w : Nat} (t : BitVec w) (strides : List Nat) : Prop :=
  noThird 0 0 (strides.map (edgeMask t))

theorem sat_three : ∃ t : BitVec 64,
    t.getLsbD 0 = false ∧ t.getLsbD 3 = true ∧
    t.getLsbD 12 = true ∧ t.getLsbD 48 = true ∧
    admissible t [1,2,4,8,16,32] := by
  refine ⟨0x11dd11ddbb88bb88, ?_⟩
  simp only [admissible, List.map, noThird, edgeMask]
  decide

end Problem.CubeSAT

-- from e03/library/l00
namespace Problem.SaturatedBase

open scoped BigOperators

noncomputable def countOn {I : Type} (D : Finset I) (r : Finset I → Prop) : ℕ := by
  classical
  exact (D.powerset.filter r).card

theorem sheet_budget {I J : Type} (D : Finset I) (E : Finset J)
    (p q : J → Finset I → Prop)
    (mass : ∀ k ∈ E, 2^D.card ≤ 2 * (countOn D (p k) + countOn D (q k)))
    (budget : ∀ A ⊆ D,
      (E.filter fun k => p k A).card + (E.filter fun k => q k A).card ≤ 10) :
    E.card ≤ 20 := by
  classical
  have exchange (r : J → Finset I → Prop) :
      (∑ k ∈ E, countOn D (r k)) =
        ∑ A ∈ D.powerset, (E.filter fun k => r k A).card := by
    simp only [countOn, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have lb := Finset.sum_le_sum mass
  rw [← Finset.mul_sum, Finset.sum_add_distrib, exchange p, exchange q,
    ← Finset.sum_add_distrib] at lb
  have ub := Finset.sum_le_sum (s := D.powerset)
    (fun A hA => budget A (Finset.mem_powerset.mp hA))
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_powerset] at lb ub
  by_contra! h
  have bad := Nat.mul_lt_mul_of_pos_right h (show 0 < 2 ^ D.card by positivity)
  omega

end Problem.SaturatedBase

namespace WidthAmp

noncomputable def bits {I : Type} (S : Finset I) : I → Bool :=
  fun i => decide (i ∈ S)

def MinRow {I : Type} (f : (I → Bool) → Bool) (S : Finset I) : Prop :=
  ∀ T ⊆ S, f (bits T) = decide (T = S)

def comp {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (x : I × J → Bool) : Bool := f fun i => g fun j => x (i,j)

noncomputable def slice {I J : Type} [Fintype J] (T : Finset (I × J)) (i : I) :
    Finset J := Finset.univ.filter fun j => (i,j) ∈ T

@[simp] theorem mem_slice {I J : Type} [Fintype J] (T : Finset (I × J))
    (i : I) (j : J) : j ∈ slice T i ↔ (i,j) ∈ T := by
  classical
  simp [slice]

theorem rect_min {I J : Type} [Fintype J]
    {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    {B : Finset I} {A : Finset J} (hf : MinRow f B) (hg : MinRow g A)
    (gz : g (bits ∅) = false) : MinRow (comp f g) (B.product A) := by
  classical
  intro T hT
  let D := B.filter fun i => slice T i = A
  have hD : D ⊆ B := Finset.filter_subset _ _
  have row (i : I) : (fun j => bits T (i,j)) = bits (slice T i) := by
    funext j
    simp [bits]
  have decoded : (fun i => g fun j => bits T (i,j)) = bits D := by
    funext i
    rw [row]
    by_cases hi : i ∈ B
    · have hsub : slice T i ⊆ A := by
        intro j hj
        exact (Finset.mem_product.mp (hT (by simpa using hj))).2
      rw [hg _ hsub]
      simp [bits, D, hi]
    · have he : slice T i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hi (Finset.mem_product.mp (hT (by simpa using hj))).1
      simp [he, gz, bits, D, hi]
  have iff_full : D = B ↔ T = B.product A := by
    constructor
    · intro h
      apply Finset.Subset.antisymm hT
      rintro ⟨i,j⟩ hij
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
      have him : i ∈ D := h.symm ▸ hi
      have hs := (Finset.mem_filter.mp him).2
      exact (mem_slice T i j).mp (hs.symm ▸ hj)
    · intro h
      apply Finset.Subset.antisymm hD
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨hi, ?_⟩
      ext j
      simp [h, hi]
  unfold comp
  rw [decoded, hf _ hD]
  simp [iff_full]

noncomputable def dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) := Finset.univ.filter fun i => f (flip x {i}) ≠ f x

@[simp] theorem mem_dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (i : I) : i ∈ dirs f x ↔ f (flip x {i}) ≠ f x := by
  simp [dirs]

theorem dirs_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    (dirs f x).card ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

theorem bool_neg_of_ne {u v : Bool} (h : u ≠ v) : u = !v := by
  cases u <;> cases v <;> simp_all

theorem comp_sens {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    sensitivity (comp f g) ≤ sensitivity f * sensitivity g := by
  classical
  apply Finset.sup_le
  intro x _
  let r (i : I) := fun j : J => x (i,j)
  let y (i : I) := g (r i)
  let E (i : I) := (dirs g (r i)).image (Prod.mk i)
  have sub : dirs (comp f g) x ⊆ (dirs f y).biUnion E := by
    rintro ⟨a,b⟩ h
    let t (i : I) := g fun j : J => flip x {(a,b)} (i,j)
    have hne : f t ≠ f y := (mem_dirs _ _ _).mp h
    have ha : t a = g (flip (r a) {b}) :=
      congrArg g (funext fun j => by simp [r, flip])
    have ho (i : I) (hi : i ≠ a) : t i = y i :=
      congrArg g (funext fun j => by simp [r, flip, hi])
    have hd : t a ≠ y a := by
      intro e
      apply hne
      apply congrArg f
      funext i
      by_cases hi : i = a
      · simpa [hi] using e
      · exact ho _ hi
    have he : t = flip y {a} := by
      funext i
      by_cases hi : i = a
      · subst i
        simpa [flip] using bool_neg_of_ne hd
      · simpa [flip, hi] using ho i hi
    apply Finset.mem_biUnion.mpr
    refine ⟨a, (mem_dirs _ _ _).mpr (he ▸ hne), ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨b, (mem_dirs _ _ _).mpr (ha ▸ hd), rfl⟩
  change (dirs (comp f g) x).card ≤ _
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ i ∈ dirs f y, (E i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ dirs f y, sensitivity g := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.card_image_le.trans (dirs_le g (r i))
    _ = (dirs f y).card * sensitivity g := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (dirs_le f y)

theorem word_packing {b : ℕ} {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (B : Fin b → Finset I)
    (hz : f (bits ∅) = false)
    (hne : ∀ i, (B i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hm : ∀ i, MinRow f (B i))
    (k : ℕ) :
    ∃ (J : Type) (inst : Fintype J) (g : (J → Bool) → Bool)
        (A : (Fin (k+1) → Fin b) → Finset J),
      g (bits ∅) = false ∧ @sensitivity J inst g ≤ sensitivity f ^ (k+1) ∧
      (∀ w, (A w).Nonempty) ∧ (∀ w v, w ≠ v → Disjoint (A w) (A v)) ∧
      (∀ w, MinRow g (A w)) ∧
      (∀ w, (A w).card = ∏ j, (B (w j)).card) := by
  classical
  induction k with
  | zero =>
    refine ⟨I, inferInstance, f, fun w => B (w 0), hz, by simp,
      fun w => hne _, ?_, fun w => hm _, ?_⟩
    · intro w v hw
      apply hd
      intro he
      apply hw
      funext i
      fin_cases i
      exact he
    · intro w
      simp
  | succ k ih =>
    obtain ⟨J, inst, g, A, gz, gs, an, ad, am, ac⟩ := ih
    letI : Fintype J := inst
    let R (w : Fin (k+1+1) → Fin b) := (B (w 0)).product (A (Fin.tail w))
    refine ⟨I × J, inferInstance, comp f g, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hrow (i : I) : (fun j : J => bits (∅ : Finset (I × J)) (i,j)) =
            bits (∅ : Finset J) := by ext j; simp [bits]
      unfold comp
      have hh : (fun i : I => g fun j : J => bits (∅ : Finset (I × J)) (i,j)) =
          bits (∅ : Finset I) := by
        funext i
        rw [hrow i, gz]
        simp [bits]
      rw [hh, hz]
    · calc
        _ ≤ _ := comp_sens f g
        _ ≤ sensitivity f * sensitivity f ^ (k+1) := Nat.mul_le_mul_left _ gs
        _ = _ := by rw [pow_succ (sensitivity f) (k+1), Nat.mul_comm]
    · intro w
      exact (hne _).product (an _)
    · intro w v h
      apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ hw hv
      obtain ⟨iw,jw⟩ := Finset.mem_product.mp hw
      obtain ⟨iv,jv⟩ := Finset.mem_product.mp hv
      by_cases he : w 0 = v 0
      · have ht : Fin.tail w ≠ Fin.tail v := by
          intro e
          apply h
          funext u
          exact Fin.cases he (fun t => congrFun e t) u
        exact Finset.disjoint_left.mp (ad _ _ ht) jw jv
      · exact Finset.disjoint_left.mp (hd _ _ he) iw iv
    · intro w
      exact rect_min (hm _) (am _) gz
    · intro w
      rw [Fin.prod_univ_succ (fun j => (B (w j)).card)]
      calc
        (R w).card = (B (w 0)).card * (A (Fin.tail w)).card := by
          apply Finset.card_product
        _ = _ := congrArg ((B (w 0)).card * ·) (ac (Fin.tail w))

end WidthAmp



end Problem
