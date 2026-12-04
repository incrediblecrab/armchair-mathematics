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

namespace TwoSingletons

noncomputable def toggle {I : Type} (A : Finset I) (i : I) : Finset I :=
  if i ∈ A then A.erase i else insert i A

theorem toggle_insert_other {I : Type} (A : Finset I) {q i : I}
    (hne : i ≠ q) :
    toggle (insert q A) i = insert q (toggle A i) := by
  classical
  by_cases h : i ∈ A
  · simp [toggle, h, hne, Finset.erase_insert_of_ne hne.symm]
  · simp [toggle, h, hne, Finset.insert_comm]

theorem toggle_insert_self {I : Type} (A : Finset I) {i : I} (hi : i ∉ A) :
    toggle (insert i A) i = A := by
  classical
  simp [toggle,hi]

theorem closed_full {I : Type} (D : Finset I) (p : Finset I → Prop)
    (seed : ∃ A ⊆ D, p A)
    (step : ∀ A ⊆ D, p A → ∀ i ∈ D, p (toggle A i)) :
    ∀ A ⊆ D, p A := by
  classical
  have conn (A : Finset I) : A ⊆ D → (p A ↔ p ∅) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      intro h
      have ha : A ⊆ D := fun j hj => h (Finset.mem_insert_of_mem hj)
      have hd : i ∈ D := h (Finset.mem_insert_self _ _)
      refine Iff.trans ⟨?_, ?_⟩ (ih ha)
      · intro hp
        simpa [toggle, hi] using step _ h hp i hd
      · intro hp
        simpa [toggle, hi] using step _ ha hp i hd
  obtain ⟨B,hB,hp⟩ := seed
  exact fun A hA => (conn A hA).mpr ((conn B hB).mp hp)

noncomputable def countOn {I : Type} (D : Finset I) (p : Finset I → Prop) : ℕ :=
  (D.powerset.filter p).card

theorem countOn_insert {I : Type} {q : I} (D : Finset I) (hq : q ∉ D)
    (p : Finset I → Prop) :
    countOn (insert q D) p = countOn D p + countOn D (fun A => p (insert q A)) := by
  classical
  let L := D.powerset.filter p
  let H := D.powerset.filter fun A => p (insert q A)
  have noQ {A : Finset I} (ha : A ∈ D.powerset) : q ∉ A :=
    fun h => hq (Finset.mem_powerset.mp ha h)
  have he : (insert q D).powerset.filter p = L ∪ H.image (insert q) := by
    ext A
    constructor
    · intro h
      obtain ⟨hA,hp⟩ := Finset.mem_filter.mp h
      have hsub := Finset.mem_powerset.mp hA
      by_cases ha : q ∈ A
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨A.erase q, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
          Finset.insert_erase ha⟩
        · intro i hi
          exact (Finset.mem_insert.mp (hsub (Finset.mem_erase.mp hi).2)).resolve_left
            (Finset.mem_erase.mp hi).1
        · simpa only [Finset.insert_erase ha] using hp
      · apply Finset.mem_union_left
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_,hp⟩
        intro i hi
        exact (Finset.mem_insert.mp (hsub hi)).resolve_left (fun e => ha (e ▸ hi))
    · intro h
      rcases Finset.mem_union.mp h with hl | hh
      · obtain ⟨hA,hp⟩ := Finset.mem_filter.mp hl
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (fun i hi => Finset.mem_insert_of_mem (Finset.mem_powerset.mp hA hi)),hp⟩
      · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hh
        obtain ⟨hB,hp⟩ := Finset.mem_filter.mp hB
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_insert _ (Finset.mem_powerset.mp hB)),hp⟩
  have dis : Disjoint L (H.image (insert q)) := by
    refine Finset.disjoint_left.mpr fun A hA hh => ?_
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hh
    exact noQ (Finset.mem_filter.mp hA).1 (Finset.mem_insert_self _ _)
  have inj : Set.InjOn (insert q) (H : Set (Finset I)) := by
    intro A hA B hB e
    have a := noQ (Finset.mem_filter.mp hA).1
    have b := noQ (Finset.mem_filter.mp hB).1
    simpa [a,b] using congrArg (fun S : Finset I => S.erase q) e
  unfold countOn
  rw [he, Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn inj]

theorem half_density {I : Type} (D : Finset I) (p : Finset I → Prop)
    (seed : ∃ A ⊆ D, p A)
    (cap : ∀ A ⊆ D, p A → ∀ i ∈ D, ∀ j ∈ D,
      ¬p (toggle A i) → ¬p (toggle A j) → i = j) :
    2 ^ D.card ≤ 2 * countOn D p := by
  classical
  induction D using Finset.induction_on generalizing p with
  | empty =>
    have hp : p ∅ := by simpa using seed
    have hall : ∀ A ∈ (∅ : Finset I).powerset, p A := by
      intro A hA
      have e : A = ∅ := by simpa using hA
      simpa only [e] using hp
    unfold countOn
    rw [Finset.filter_true_of_mem hall, Finset.card_powerset]
    simp
  | @insert q D hq ih =>
    let high := fun A : Finset I => p (insert q A)
    have sub (A : Finset I) (hA : A ⊆ D) : A ⊆ insert q D :=
      fun i hi => Finset.mem_insert_of_mem (hA hi)
    have ne (i : I) (hi : i ∈ D) : i ≠ q := fun e => hq (e ▸ hi)
    have c0 (A : Finset I) (hA : A ⊆ D) (hp : p A) :=
      fun i (hi : i ∈ D) j (hj : j ∈ D) =>
        cap A (sub A hA) hp i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have c1 (A : Finset I) (hA : A ⊆ D) (hp : high A) (i : I) (hi : i ∈ D)
        (j : I) (hj : j ∈ D) (u : ¬high (toggle A i)) (v : ¬high (toggle A j)) : i = j := by
      apply cap (insert q A) (Finset.insert_subset_insert _ hA) hp i
        (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      · simpa only [toggle_insert_other A (ne i hi)] using u
      · simpa only [toggle_insert_other A (ne j hj)] using v
    have seeds : (∃ A ⊆ D, p A) ∨ (∃ A ⊆ D, high A) := by
      obtain ⟨B,hB,hp⟩ := seed
      by_cases hb : q ∈ B
      · right
        refine ⟨B.erase q, ?_, by simpa [high,Finset.insert_erase hb] using hp⟩
        intro i hi
        exact (Finset.mem_insert.mp (hB (Finset.mem_erase.mp hi).2)).resolve_left
          (Finset.mem_erase.mp hi).1
      · left
        refine ⟨B,?_,hp⟩
        intro i hi
        exact (Finset.mem_insert.mp (hB hi)).resolve_left (fun e => hb (e ▸ hi))
    have fullCount (r : Finset I → Prop) (h : ∀ A ⊆ D, r A) : countOn D r = 2^D.card := by
      unfold countOn
      rw [Finset.filter_true_of_mem (fun A hA => h A (Finset.mem_powerset.mp hA)),
        Finset.card_powerset]
    rw [Finset.card_insert_of_notMem hq, pow_succ, countOn_insert D hq]
    change 2 ^ D.card * 2 ≤ 2 * (countOn D p + countOn D high)
    by_cases h0 : ∃ A ⊆ D, p A
    · by_cases h1 : ∃ A ⊆ D, high A
      · have u := ih p h0 c0
        have v := ih high h1 c1
        omega
      · have full := closed_full D p h0 (by
          intro A hA hp i hi
          by_contra hb
          have nq : q ∉ A := fun h => hq (hA h)
          have miss : ¬p (toggle A q) := by
            simpa [toggle,nq,high] using (show ¬high A from fun h => h1 ⟨A,hA,h⟩)
          exact ne i hi (cap A (sub A hA) hp i (Finset.mem_insert_of_mem hi) q
            (Finset.mem_insert_self _ _) hb miss))
        rw [fullCount _ full]
        omega
    · have h1 := seeds.resolve_left h0
      have full := closed_full D high h1 (by
        intro A hA hp i hi
        by_contra hb
        have nq : q ∉ A := fun h => hq (hA h)
        have miss : ¬p (toggle (insert q A) q) := by
          simpa [toggle,nq] using (show ¬p A from fun h => h0 ⟨A,hA,h⟩)
        apply ne i hi
        apply cap (insert q A) (Finset.insert_subset_insert _ hA) hp i
          (Finset.mem_insert_of_mem hi) q (Finset.mem_insert_self _ _) _ miss
        simpa only [toggle_insert_other A (ne i hi)] using hb)
      rw [fullCount _ full]
      omega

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

structure Sheets {I : Type} (F : Finset I → Bool) (a b : I)
    (W D : Finset I) : Prop where
  sub : D ⊆ W
  top : ∀ A ⊆ D, F (insert a A) = true ∧ F (insert b A) = true
  base : ∀ A ⊆ D, F A = false
  outer : ∀ A ⊆ D, ∀ k ∈ W, F (insert k A) = false
  spoil : ∀ k ∈ W \ D, ∃ A ⊆ D,
    F (insert a (insert k A)) = false ∨ F (insert b (insert k A)) = false

theorem maximal_sheets {I : Type} (F : Finset I → Bool) (a b : I) (W : Finset I)
    (zero : F ∅ = false) (single : F {a} = true ∧ F {b} = true)
    (sat : ∀ A ⊆ W, F A = false →
      F (insert a A) = true → F (insert b A) = true →
      ∀ k ∈ W, F (insert k A) = false) :
    ∃ D, Sheets F a b W D := by
  classical
  let good := fun D : Finset I =>
    ∀ A ⊆ D, F (insert a A) = true ∧ F (insert b A) = true
  let S := W.powerset.filter good
  have empty : ∅ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    intro A hA
    have e : A = ∅ := by simpa using hA
    simpa [e] using single
  obtain ⟨D,hD,hmax⟩ := S.exists_max_image Finset.card ⟨∅,empty⟩
  have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have top : good D := (Finset.mem_filter.mp hD).2
  have base (A : Finset I) : A ⊆ D → F A = false := by
    induction A using Finset.induction_on with
    | empty => exact fun _ => zero
    | @insert k A hk ih =>
      intro h
      have hA : A ⊆ D := fun j hj => h (Finset.mem_insert_of_mem hj)
      exact sat A (hA.trans sub) (ih hA) (top A hA).1 (top A hA).2 k
        (sub (h (Finset.mem_insert_self _ _)))
  refine ⟨D, sub, top, base, ?_, ?_⟩
  · intro A hA
    exact sat A (hA.trans sub) (base A hA) (top A hA).1 (top A hA).2
  · intro k hk
    obtain ⟨hW,hn⟩ := Finset.mem_sdiff.mp hk
    by_contra! h
    have big : insert k D ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hW sub), ?_⟩
      intro A hA
      by_cases ha : k ∈ A
      · have rest : A.erase k ⊆ D := by
          intro j hj
          exact (Finset.mem_insert.mp (hA (Finset.mem_erase.mp hj).2)).resolve_left
            (Finset.mem_erase.mp hj).1
        simpa only [Finset.insert_erase ha, Bool.not_eq_false] using h (A.erase k) rest
      · apply top
        intro j hj
        exact (Finset.mem_insert.mp (hA hj)).resolve_left (fun e => ha (e ▸ hj))
    have bad := hmax _ big
    simp [hn] at bad

theorem row_cost {I : Type} {F : Finset I → Bool} {a b : I} {W D : Finset I}
    (sh : Sheets F a b W D) (B : Finset I) (hW : B ⊆ W) (hit : F B = true) :
    2 ≤ (B \ D).card := by
  classical
  have miss : ∃ k ∈ B, k ∉ D := by
    by_contra! all
    have h := sh.base B all
    simp [hit] at h
  obtain ⟨k,hk,hkD⟩ := miss
  have more : ∃ j ∈ B.erase k, j ∉ D := by
    by_contra! all
    have h := sh.outer (B.erase k) all k (hW hk)
    simp [Finset.insert_erase hk,hit] at h
  obtain ⟨j,hj,hjD⟩ := more
  exact Finset.one_lt_card.mpr ⟨j, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hj).2,hjD⟩,
    k, Finset.mem_sdiff.mpr ⟨hk,hkD⟩, (Finset.mem_erase.mp hj).1⟩

theorem rows_cost {I J : Type} {F : Finset I → Bool} {a b : I} {W D : Finset I}
    (sh : Sheets F a b W D) (s : Finset J) (B : J → Finset I)
    (hW : ∀ j ∈ s, B j ⊆ W) (hit : ∀ j ∈ s, F (B j) = true)
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j)) :
    2 * s.card ≤ (W \ D).card := by
  classical
  let R := fun j => B j \ D
  have ds : (s : Set J).PairwiseDisjoint R := by
    intro i hi j hj hij
    exact (dis i hi j hj hij).mono (Finset.sdiff_subset) (Finset.sdiff_subset)
  have incl : s.biUnion R ⊆ W \ D := by
    intro k hk
    obtain ⟨j,hj,hr⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hr
    exact Finset.mem_sdiff.mpr ⟨hW j hj hb,hn⟩
  calc
    2 * s.card = ∑ _j ∈ s, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ j ∈ s, (R j).card :=
      Finset.sum_le_sum fun j hj => row_cost sh _ (hW j hj) (hit j hj)
    _ = (s.biUnion R).card := (Finset.card_biUnion ds).symm
    _ ≤ (W \ D).card := Finset.card_le_card incl

def Caps {I : Type} (F : Finset I → Bool) : Prop :=
  ∀ A S : Finset I, (∀ i ∈ S, F (toggle A i) ≠ F A) →
    S.card ≤ if F A then 6 else 2

theorem no_three {I : Type} {F : Finset I → Bool} (cap : Caps F)
    {A : Finset I} (zero : F A = false) {i j k : I}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : F (toggle A i) ≠ F A) (hj : F (toggle A j) ≠ F A)
    (hk : F (toggle A k) ≠ F A) : False := by
  classical
  have h := cap A {i,j,k} (by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk)
  simp [zero,ij,ik,jk] at h

theorem exterior_bound {I : Type} {F : Finset I → Bool} {a b : I} {W D : Finset I}
    (cap : Caps F) (sh : Sheets F a b W D) (ha : a ∉ W) (hb : b ∉ W) :
    (W \ D).card ≤ 20 := by
  classical
  let E := W \ D
  let bad := fun (t k : I) (A : Finset I) => F (insert t (insert k A)) = false
  have dens (t : I) (ht : t ∉ W) (top : ∀ A ⊆ D, F (insert t A) = true)
      (k : I) (hk : k ∈ E) (seed : ∃ A ⊆ D, bad t k A) :
      2^D.card ≤ 2 * countOn D (bad t k) := by
    obtain ⟨hkW,hkD⟩ := Finset.mem_sdiff.mp hk
    have hkt : k ≠ t := fun e => ht (e ▸ hkW)
    apply half_density D _ seed
    intro A hA hp i hi j hj hbi hbj
    by_contra ne
    change F (insert t (insert k A)) = false at hp
    have hkA : k ∉ A := fun h => hkD (hA h)
    have dir (v : I) (hv : v ∈ D) (hn : ¬bad t k (toggle A v)) :
        F (toggle (insert t (insert k A)) v) ≠ F (insert t (insert k A)) := by
      have hvt : v ≠ t := fun e => ht (e ▸ sh.sub hv)
      have hvk : v ≠ k := fun e => hkD (e ▸ hv)
      rw [toggle_insert_other _ hvt, toggle_insert_other _ hvk, hp]
      exact hn
    apply no_three cap hp (show k ≠ i from fun e => hkD (e.symm ▸ hi))
      (show k ≠ j from fun e => hkD (e.symm ▸ hj)) ne _ (dir i hi hbi) (dir j hj hbj)
    rw [toggle_insert_other _ hkt, toggle_insert_self _ hkA, top A hA, hp]
    decide
  have fee (t : I) (ht : t ∉ W) (top : ∀ A ⊆ D, F (insert t A) = true)
      (A : Finset I) (hA : A ⊆ D) (M : Finset I)
      (hm : ∀ k ∈ M, k ∈ E ∧ bad t k A) : M.card ≤ 5 := by
    have htA : t ∉ A := fun h => ht (sh.sub (hA h))
    have htM : t ∉ M := fun h => ht (Finset.mem_sdiff.mp (hm t h).1).1
    have lim := cap (insert t A) (insert t M) (by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hu
      · rw [toggle_insert_self _ htA, sh.base A hA, top A hA]
        decide
      · obtain ⟨he,hp⟩ := hm k hu
        obtain ⟨hw,hd⟩ := Finset.mem_sdiff.mp he
        have hkt : k ≠ t := fun e => ht (e ▸ hw)
        have hkA : k ∉ A := fun h => hd (hA h)
        rw [toggle_insert_other _ hkt, top A hA]
        simpa [toggle,hkA] using (show F (insert t (insert k A)) ≠ true by
          change F (insert t (insert k A)) = false at hp
          rw [hp]; decide))
    simp [htM, top A hA] at lim
    omega
  apply sheet_budget D E (bad a) (bad b)
  · intro k hk
    obtain ⟨A,hA,hs | hs⟩ := sh.spoil k hk
    · have h := dens a ha (fun U hU => (sh.top U hU).1) k hk ⟨A,hA,hs⟩
      omega
    · have h := dens b hb (fun U hU => (sh.top U hU).2) k hk ⟨A,hA,hs⟩
      omega
  · intro A hA
    calc
      _ ≤ 5 + 5 := Nat.add_le_add
        (fee a ha (fun U hU => (sh.top U hU).1) A hA _ (fun _ hk => Finset.mem_filter.mp hk))
        (fee b hb (fun U hU => (sh.top U hU).2) A hA _ (fun _ hk => Finset.mem_filter.mp hk))
      _ = 10 := rfl

theorem caps_flip {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (cap : ∀ y, sensitivityAt f y ≤ if f y then 6 else 2) :
    Caps (fun A => f (flip x A)) := by
  classical
  intro A S directions
  apply le_trans _ (cap (flip x A))
  apply Finset.card_le_card
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have he : flip (flip x A) {i} = flip x (toggle A i) := by
    funext j
    by_cases hj : j = i
    · subst j
      by_cases h : i ∈ A <;> simp [flip,toggle,h]
    · by_cases h : i ∈ A <;> simp [flip,toggle,h,hj]
  rw [he]
  exact directions i hi

theorem ten_other_rows {I J : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (cap : ∀ y, sensitivityAt f y ≤ if f y then 6 else 2)
    (a b : I) (ab : a ≠ b) (W : Finset I) (ha : a ∉ W) (hb : b ∉ W)
    (zero : f x = false) (single : f (flip x {a}) = true ∧ f (flip x {b}) = true)
    (s : Finset J) (B : J → Finset I)
    (hW : ∀ j ∈ s, B j ⊆ W) (hit : ∀ j ∈ s, f (flip x (B j)) = true)
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j)) :
    s.card ≤ 10 := by
  classical
  let F := fun A => f (flip x A)
  have caps : Caps F := caps_flip f x cap
  have he : flip x (∅ : Finset I) = x := by
    funext i
    simp [flip]
  have z : F ∅ = false := by
    change f (flip x ∅) = false
    rwa [he]
  obtain ⟨D,sh⟩ := maximal_sheets F a b W z single (by
    intro A hA hz h1 h2 k hk
    by_cases h : k ∈ A
    · simpa [Finset.insert_eq_of_mem h] using hz
    · by_contra! hh
      have na : a ∉ A := fun hm => ha (hA hm)
      have nb : b ∉ A := fun hm => hb (hA hm)
      apply no_three caps hz ab (fun e => ha (e.symm ▸ hk)) (fun e => hb (e.symm ▸ hk))
      · simp [toggle,na,h1,hz]
      · simp [toggle,nb,h2,hz]
      · simpa [toggle,h,hz] using hh)
  have lo := rows_cost sh s B hW hit dis
  have up := exterior_bound caps sh ha hb
  omega

theorem thirteen_forces_at_most_one {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool)
    (cap : ∀ y, sensitivityAt f y ≤ if f y then 6 else 2) (zero : f x = false)
    (B : Fin 13 → Finset I) (hit : ∀ j, f (flip x (B j)) = true)
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ∀ a b : I, f (flip x {a}) = true → f (flip x {b}) = true → a = b := by
  classical
  intro a b ha hb
  by_contra ab
  have owner (k : I) : ∃ r : Fin 13, ∀ j, k ∈ B j → j = r := by
    by_cases h : ∃ j, k ∈ B j
    · obtain ⟨r,hr⟩ := h
      refine ⟨r, ?_⟩
      intro j hj
      by_contra hn
      exact Finset.disjoint_left.mp (dis j r hn) hj hr
    · exact ⟨0, fun j hj => (h ⟨j,hj⟩).elim⟩
  obtain ⟨r,hr⟩ := owner a
  obtain ⟨t,ht⟩ := owner b
  let W := (Finset.univ.erase a).erase b
  let s := (Finset.univ.erase r).erase t
  have hW : ∀ j ∈ s, B j ⊆ W := by
    intro j hj k hk
    obtain ⟨hjt,hj'⟩ := Finset.mem_erase.mp hj
    have hjr := (Finset.mem_erase.mp hj').1
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
    · intro e
      subst k
      exact hjt (ht j hk)
    · intro e
      subst k
      exact hjr (hr j hk)
  have lim := ten_other_rows f x cap a b ab W (by simp [W]) (by simp [W])
    zero ⟨ha,hb⟩ s B hW (fun j _ => hit j) (fun i _ j _ => dis i j)
  have h13 : (Finset.univ.erase r).card + 1 = 13 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_erase_add_one (Finset.mem_univ r)
  change ((Finset.univ.erase r).erase t).card ≤ 10 at lim
  by_cases h : t ∈ Finset.univ.erase r
  · have h' := Finset.card_erase_add_one h
    omega
  · have same : (Finset.univ.erase r).erase t = Finset.univ.erase r := by
      ext j
      constructor
      · exact fun hj => (Finset.mem_erase.mp hj).2
      · exact fun hj => Finset.mem_erase.mpr ⟨fun e => h (e ▸ hj),hj⟩
    rw [same] at lim
    omega

end TwoSingletons



end Problem
