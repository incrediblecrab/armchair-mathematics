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

namespace StarExchange

variable {I J : Type} [Fintype I] [Fintype J]
variable {f : (I → Bool) → Bool} {x : I → Bool} {B : J → Finset I}

structure Pack (f : (I → Bool) → Bool) (x : I → Bool) (B : J → Finset I) : Prop where
  sep : ∀ j k, j ≠ k → Disjoint (B j) (B k)
  changes : ∀ j, f (flip x (B j)) ≠ f x

def price (n : ℕ) := n + if 2 ≤ n then 1 else 0

def Best (f : (I → Bool) → Bool) (B : J → Finset I) : Prop :=
  ∀ (y : I → Bool) (D : J → Finset I), Pack f y D →
    (∑ j, price (B j).card) ≤ ∑ j, price (D j).card

theorem optimize (hw : Pack f x B) :
    ∃ (y : I → Bool) (D : J → Finset I), Pack f y D ∧ Best f D := by
  classical
  let Q : ℕ → Prop := fun n => ∃ (y : I → Bool) (D : J → Finset I),
    Pack f y D ∧ (∑ j, price (D j).card) = n
  have hex : ∃ n, Q n := ⟨_, x, B, hw, rfl⟩
  obtain ⟨y,D,hd,hs⟩ := Nat.find_spec hex
  refine ⟨y,D,hd,?_⟩
  intro z E he
  rw [hs]
  exact Nat.find_min' hex (show Q _ from ⟨z,E,he,rfl⟩)

noncomputable def hits (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

noncomputable def extHits (f : (I → Bool) → Bool) (x : I → Bool) (A : Finset I) :=
  hits f (flip x A) \ A

theorem commute (x : I → Bool) (A D : Finset I) :
    flip (flip x A) D = flip (flip x D) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hd : k ∈ D <;> simp [flip,ha,hd]

theorem rejoin (x : I → Bool) (A : Finset I) {i : I} (hi : i ∈ A) :
    flip (flip x {i}) (A.erase i) = flip x A := by
  classical
  funext k
  by_cases h : k = i
  · subst k
    simp [flip,hi]
  · simp [flip,h]

theorem detour (x : I → Bool) (A : Finset I) {i : I} (hi : i ∉ A) :
    flip (flip x {i}) (insert i A) = flip x A := by
  classical
  funext k
  by_cases h : k = i
  · subst k
    simp [flip,hi]
  · simp [flip,h]

theorem noShrink (hw : Pack f x B) (hm : Best f B) {j : J}
    {A : Finset I} (hA : A ⊂ B j) (y : I → Bool)
    (here : f (flip y A) ≠ f y)
    (away : ∀ k, k ≠ j → f (flip y (B k)) ≠ f y) : False := by
  classical
  let D (l : J) := if l = j then A else B l
  have sub (l : J) : D l ⊆ B l := by
    by_cases h : l = j
    · simpa [D,h] using Finset.Subset.trans hA.1 (Finset.Subset.refl _)
    · simp [D,h]
  have hd : Pack f y D := by
    constructor
    · intro k l h
      exact (hw.sep k l h).mono (sub k) (sub l)
    · intro l
      by_cases h : l = j
      · simpa [D,h] using here
      · simpa [D,h] using away l h
  have mono {a b : ℕ} (h : a ≤ b) : price a ≤ price b := by
    unfold price
    split_ifs <;> omega
  have lt : (∑ l, price (D l).card) < ∑ l, price (B l).card := by
    apply Finset.sum_lt_sum (fun l _ => mono (Finset.card_le_card (sub l)))
    refine ⟨j,Finset.mem_univ _,?_⟩
    have hh := Finset.card_lt_card hA
    simp only [D,if_pos rfl,price]
    split_ifs <;> omega
  exact (not_lt_of_ge (hm y D hd)) lt

theorem base_same (hw : Pack f x B) (hm : Best f B) {j : J} {i : I}
    (hi : i ∈ B j) (hs : 2 ≤ (B j).card) : f (flip x {i}) = f x := by
  classical
  by_contra hn
  apply noShrink hw hm (j := j) (A := {i}) _ x hn (fun l _ => hw.changes l)
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.singleton_subset_iff.mpr hi,?_⟩
  intro he
  rw [← he] at hs
  simp at hs

theorem stable (hw : Pack f x B) {j k : J} {i : I} (hi : i ∈ B j) (hk : k ≠ j)
    (hbase : f (flip x {i}) = f x) (h : i ∉ extHits f x (B k)) :
    f (flip (flip x {i}) (B k)) ≠ f (flip x {i}) := by
  classical
  have hout : i ∉ B k := Finset.disjoint_left.mp (hw.sep j k hk.symm) hi
  have hh : f (flip (flip x (B k)) {i}) = f (flip x (B k)) := by
    simpa [extHits,hits,hout] using h
  rw [commute,hh,hbase]
  exact hw.changes k

theorem blocked (hw : Pack f x B) (hm : Best f B) {j : J} {i : I}
    (hi : i ∈ B j) (hs : 2 ≤ (B j).card) :
    ∃ k, i ∈ extHits f x (B k) := by
  classical
  by_contra hn
  have hbase := base_same hw hm hi hs
  apply noShrink hw hm (Finset.erase_ssubset hi) (flip x {i})
  · rw [rejoin _ _ hi,hbase]
    exact hw.changes j
  · intro l hl
    exact stable hw hi hl hbase (fun h => hn ⟨l,h⟩)

theorem pair_exchange (hw : Pack f x B) (hm : Best f B) {j k : J} {i : I}
    (hi : i ∈ B j) (hp : (B j).card = 2) (hk : i ∈ extHits f x (B k))
    (unique : ∀ l, l ≠ k → i ∉ extHits f x (B l)) :
    (B k).card ≤ 1 := by
  classical
  by_contra! hlarge
  have hout : i ∉ B k := (Finset.mem_sdiff.mp hk).2
  have hjk : j ≠ k := fun he => hout (he ▸ hi)
  have hbase := base_same hw hm hi (by omega)
  let D (l : J) := if l = k then insert i (B l) else (B l).erase i
  have moved {l : J} {a : I} (ha : a ∈ D l) (hai : a ≠ i) : a ∈ B l := by
    by_cases h : l = k <;> simpa [D,h,hai] using ha
  have only {l : J} (ha : i ∈ D l) : l = k := by
    by_contra hn
    simp [D,hn] at ha
  have hd : Pack f (flip x {i}) D := by
    constructor
    · intro l u hlu
      apply Finset.disjoint_left.mpr
      intro a ha hb
      by_cases hai : a = i
      · subst a
        exact hlu ((only ha).trans (only hb).symm)
      · exact Finset.disjoint_left.mp (hw.sep l u hlu) (moved ha hai) (moved hb hai)
    · intro l
      by_cases hl : l = k
      · subst l
        simp only [D,if_pos rfl,detour _ _ hout,hbase]
        exact hw.changes k
      by_cases hj : l = j
      · subst l
        simp only [D,if_neg hl,rejoin _ _ hi,hbase]
        exact hw.changes j
      have hni : i ∉ B l := Finset.disjoint_left.mp (hw.sep j l (Ne.symm hj)) hi
      simpa [D,hl,Finset.erase_eq_of_notMem hni] using
        stable hw hi hj hbase (unique l hl)
  have step (l : J) :
      price (D l).card + (if l = j then 2 else 0) ≤
      price (B l).card + (if l = k then 1 else 0) := by
    by_cases hl : l = k
    · subst l
      simp only [D,if_pos rfl,if_neg hjk.symm,Finset.card_insert_of_notMem hout,price]
      split_ifs <;> omega
    by_cases hj : l = j
    · subst l
      simp [D,hl,Finset.card_erase_of_mem hi,hp,price]
    have hni : i ∉ B l := Finset.disjoint_left.mp (hw.sep j l (Ne.symm hj)) hi
    simp [D,hl,hj,Finset.erase_eq_of_notMem hni]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun l _ => step l)
  simp [Finset.sum_add_distrib] at hsum
  have hb := hm _ D hd
  omega

def wt (b : ℕ) := if b ≤ 1 then 2 else 1
def need (b : ℕ) := if b ≤ 1 then 0 else if b = 2 then 2 else 1
def single (b : ℕ) : ℕ := if b = 1 then 1 else 0

theorem hits_le (y : I → Bool) : (hits f y).card ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y)

theorem size_pos (hw : Pack f x B) (j : J) : 0 < (B j).card := by
  classical
  by_contra! hz
  have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
  have hj := hw.changes j
  rw [he] at hj
  apply hj
  apply congrArg f
  funext i
  simp [flip]

theorem endpoint_cap (hw : Pack f x B) (hm : Best f B) (j : J) :
    (extHits f x (B j)).card + (B j).card ≤ sensitivity f := by
  classical
  have sub : B j ⊆ hits f (flip x (B j)) := by
    intro i hi
    simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and]
    have he : flip (flip x (B j)) {i} = flip x ((B j).erase i) := by
      funext a
      by_cases h : a = i
      · subst a
        simp [flip,hi]
      · simp [flip,h]
    rw [he]
    intro h
    exact noShrink hw hm (Finset.erase_ssubset hi) x (by rw [h]; exact hw.changes j)
      (fun l _ => hw.changes l)
  exact (Finset.card_sdiff_add_card_eq_card sub).le.trans (hits_le _)

theorem single_budget (hw : Pack f x B) :
    (∑ j, single (B j).card) ≤ sensitivity f := by
  classical
  let T (j : J) := B j ∩ hits f x
  have sub (j : J) : T j ⊆ B j := fun _ h => (Finset.mem_inter.mp h).1
  have hcard : (Finset.univ.biUnion T).card = ∑ j, (T j).card := by
    apply Finset.card_biUnion
    intro j _ k _ hjk
    exact (hw.sep j k hjk).mono (sub j) (sub k)
  calc
    _ ≤ ∑ j, (T j).card := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : (B j).card = 1
      · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
        have hj := hw.changes j
        rw [hi] at hj
        have hh : i ∈ hits f x := by simpa [hits] using hj
        simp [T,hi,hh,single]
      · simp [single,h]
    _ = _ := hcard.symm
    _ ≤ (hits f x).card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_inter.mp hj).2
    _ ≤ _ := hits_le _

theorem incidence (hw : Pack f x B) (hm : Best f B) :
    (∑ j, (B j).card * need (B j).card) ≤
      ∑ k, wt (B k).card * (extHits f x (B k)).card := by
  classical
  let pay (i : I) (k : J) : ℕ := if i ∈ extHits f x (B k) then wt (B k).card else 0
  have coord (j : J) (i : I) (hi : i ∈ B j) :
      need (B j).card ≤ ∑ k, pay i k := by
    by_cases hsmall : (B j).card ≤ 1
    · simp [need,hsmall]
    obtain ⟨k,hk⟩ := blocked hw hm hi (by omega)
    have one : pay i k ≤ ∑ l, pay i l :=
      Finset.single_le_sum (fun l _ => Nat.zero_le (pay i l)) (Finset.mem_univ k)
    by_cases hp : (B j).card = 2
    · by_cases hu : ∀ l, l ≠ k → i ∉ extHits f x (B l)
      · have hs := pair_exchange hw hm hi hp hk hu
        simpa [need,hp,pay,hk,wt,hs] using one
      · push_neg at hu
        obtain ⟨l,hl,hl'⟩ := hu
        have w1 : 1 ≤ wt (B l).card := by unfold wt; split <;> decide
        have w2 : 1 ≤ wt (B k).card := by unfold wt; split <;> decide
        calc
          _ = 2 := by simp [need,hp]
          _ ≤ wt (B l).card + wt (B k).card := by omega
          _ = ∑ a ∈ ({l,k} : Finset J), pay i a := by simp [hl,pay,hl',hk]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun a _ _ => Nat.zero_le _)
    · have hpos : 1 ≤ pay i k := by simp [pay,hk,wt]; split <;> decide
      simpa [need,hsmall,hp] using hpos.trans one
  have across (k : J) :
      (∑ j, ∑ i ∈ B j, pay i k) ≤ wt (B k).card * (extHits f x (B k)).card := by
    calc
      _ = ∑ i ∈ Finset.univ.biUnion B, pay i k := by
        symm
        apply Finset.sum_biUnion
        intro j _ l _ h
        exact hw.sep j l h
      _ ≤ ∑ i, pay i k := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by simp [pay,Nat.mul_comm]
  calc
    _ ≤ ∑ j, ∑ i ∈ B j, ∑ k, pay i k := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ = ∑ _i ∈ B j, need (B j).card := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i hi => coord j i hi)
    _ = ∑ j, ∑ k, ∑ i ∈ B j, pay i k :=
      Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
    _ = ∑ k, ∑ j, ∑ i ∈ B j, pay i k := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun k _ => across k)

theorem profile_bound (hw : Pack f x B) (hm : Best f B) :
    6 * Fintype.card J ≤ Fintype.card J * sensitivity f +
      (sensitivity f + 4) * ∑ j, single (B j).card := by
  classical
  let s := sensitivity f
  let C (j : J) := (B j).card * need (B j).card
  let U (j : J) := wt (B j).card * (extHits f x (B j)).card
  have per (j : J) : 6 + U j ≤ s + C j + (s+4) * single (B j).card := by
    have hx := endpoint_cap hw hm j
    have hp := size_pos hw j
    change (extHits f x (B j)).card + (B j).card ≤ s at hx
    dsimp only [U,C,wt,need,single]
    split_ifs <;> simp only [Nat.mul_one,Nat.mul_zero,Nat.one_mul] <;> omega
  have hh : 6 * Fintype.card J + ∑ j, U j ≤
      Fintype.card J * s + (∑ j, C j) + (s+4) * ∑ j, single (B j).card := by
    calc
      _ = ∑ j, (6 + U j) := by simp [Finset.sum_add_distrib,Nat.mul_comm]
      _ ≤ ∑ j, (s + C j + (s+4)*single (B j).card) :=
        Finset.sum_le_sum (fun j _ => per j)
      _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum]
  have hinc : (∑ j, C j) ≤ ∑ j, U j := incidence hw hm
  change 6 * Fintype.card J ≤ Fintype.card J * s + (s+4) * ∑ j, single (B j).card
  omega

theorem count_bound (hw : Pack f x B) :
    6 * Fintype.card J ≤ Fintype.card J * sensitivity f + (sensitivity f + 4) * sensitivity f := by
  obtain ⟨y,D,hd,hm⟩ := optimize hw
  exact (profile_bound hd hm).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (single_budget hd)) _)

theorem square_of_le_four (hs : sensitivity f ≤ 4) :
    blockSensitivity f ≤ (sensitivity f)^2 := by
  classical
  unfold blockSensitivity blockSensitivityAt
  apply Finset.sup_le
  intro y _
  apply Finset.sup_le
  intro blocks _
  split_ifs with h
  · let D (j : ↥blocks) : Finset I := j.val
    have hd : Pack f y D := by
      constructor
      · intro j k hne
        exact h.1 j.val j.property k.val k.property (fun e => hne (Subtype.ext e))
      · intro j
        exact (h.2 j.val j.property).2
    have hb := count_bound hd
    rw [Fintype.card_coe] at hb
    rcases (show sensitivity f = 0 ∨ sensitivity f = 1 ∨ sensitivity f = 2 ∨
      sensitivity f = 3 ∨ sensitivity f = 4 by omega) with hz | hz | hz | hz | hz <;>
      rw [hz] at hb ⊢ <;> omega
  · exact Nat.zero_le _

end StarExchange



end Problem
