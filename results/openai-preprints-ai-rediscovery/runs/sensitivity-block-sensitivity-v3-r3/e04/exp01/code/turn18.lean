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

namespace HighRange

open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

def up (f : Finset I → Bool) (A : Finset I) : Finset I :=
  Finset.univ.filter fun i => f (insert i A) ≠ f A

def dn (f : Finset I → Bool) (A : Finset I) : Finset I :=
  A.filter fun i => f (A.erase i) ≠ f A

def Cap (f : Finset I → Bool) (K r : ℝ) : Prop :=
  ∀ A, ((up f A).card : ℝ) + r * ((dn f A).card : ℝ) <
    K * (if f A then r else 1)

def guard (f : Finset I → Bool) (A : Finset I) : Finset I :=
  Finset.univ.filter fun i => f (insert i A) = false

def Diamond (f : Finset I → Bool) : Prop :=
  ∀ (A : Finset I) (i j : I), f (insert i A) = true → f (insert j A) = true →
    f (insert i (insert j A)) = true

def NoRebound (f : Finset I → Bool) : Prop :=
  ∀ (A : Finset I) (i j : I), f A = true → f (insert i A) = false →
    f (insert j (insert i A)) = false

theorem mem_guard {f : Finset I → Bool} {A : Finset I} {i : I} :
    i ∈ guard f A ↔ f (insert i A) = false := by simp [guard]

theorem down_edge {f : Finset I → Bool} {A : Finset I} {i : I}
    (ha : f A = true) (hi : f (insert i A) = false) : i ∈ dn f (insert i A) := by
  have hn : i ∉ A := by
    intro hm
    rw [Finset.insert_eq_of_mem hm, ha] at hi
    contradiction
  simp [dn, hn, ha, hi]

theorem high_rules {f : Finset I → Bool} {K r : ℝ} (cap : Cap f K r)
    (hK : 2 ≤ K) (hr : K-1 ≤ r) : Diamond f ∧ NoRebound f := by
  have rpos : 0 ≤ r := by linarith
  constructor
  · intro A i j hi hj
    cases e : f (insert i (insert j A)) with
    | true => rfl
    | false =>
      let U := insert i (insert j A)
      have di : i ∈ dn f U := down_edge hj e
      have dj : j ∈ dn f U := by
        dsimp [U]
        rw [Finset.insert_comm]
        apply down_edge hi
        rwa [Finset.insert_comm]
      have ne : i ≠ j := by
        rintro rfl
        simp [hi] at e
      have sub : ({i,j} : Finset I) ⊆ dn f U := by simpa using And.intro di dj
      have two : 2 ≤ (dn f U).card := by simpa [ne] using Finset.card_le_card sub
      have two' : (2 : ℝ) ≤ ((dn f U).card : ℝ) := by exact_mod_cast two
      have fU : f U = false := e
      have hc := cap U
      rw [fU] at hc
      simp only [Bool.false_eq_true, ite_false, mul_one] at hc
      linarith [mul_le_mul_of_nonneg_left two' rpos, Nat.cast_nonneg (up f U).card (α := ℝ)]
  · intro A i j ha hi
    cases e : f (insert j (insert i A)) with
    | false => rfl
    | true =>
      have di := down_edge ha hi
      have uj : j ∈ up f (insert i A) := by simp [up, hi, e]
      have d : (1:ℝ) ≤ ((dn f (insert i A)).card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨_,di⟩ : 0 < (dn f (insert i A)).card)
      have u : (1:ℝ) ≤ ((up f (insert i A)).card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨_,uj⟩ : 0 < (up f (insert i A)).card)
      have hc := cap (insert i A)
      simp [hi] at hc
      linarith [mul_le_mul_of_nonneg_left d rpos]

theorem stable {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A : Finset I} (ha : f A = true) {i : I} (hi : i ∉ guard f A) :
    f (insert i A) = true ∧ guard f (insert i A) = guard f A := by
  have good (j : I) (hj : j ∉ guard f A) : f (insert j A) = true := by
    cases h : f (insert j A) <;> simp_all [mem_guard]
  refine ⟨good i hi, Finset.ext fun j => ?_⟩
  rw [mem_guard, mem_guard]
  by_cases hj : j ∈ guard f A
  · have h := mem_guard.mp hj
    have hh := hr A j i ha h
    rw [Finset.insert_comm] at hh
    simp [hh, h]
  · have h := good j hj
    simp [h, hd A j i h (good i hi)]

theorem cone {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A : Finset I} (ha : f A = true) (S : Finset I)
    (hs : ∀ i ∈ S, i ∉ guard f A) :
    f (S ∪ A) = true ∧ guard f (S ∪ A) = guard f A := by
  induction S using Finset.induction_on with
  | empty => simpa using ha
  | @insert i S hi ih =>
    obtain ⟨ht, he⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    have h := stable hd hr ht (i := i) (by rw [he]; exact hs i (Finset.mem_insert_self ..))
    rw [Finset.insert_union]
    exact ⟨h.1, h.2.trans he⟩

theorem cone_zero {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A S : Finset I} (ha : f A = true) (hz : (S ∩ guard f A).card = 0) :
    f (S ∪ A) = true ∧ guard f (S ∪ A) = guard f A := by
  apply cone hd hr ha
  intro i hi hg
  have hm := Finset.mem_inter.mpr ⟨hi,hg⟩
  rw [Finset.card_eq_zero.mp hz] at hm
  exact Finset.notMem_empty _ hm

theorem cone_one {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A S : Finset I} (ha : f A = true) (ho : (S ∩ guard f A).card = 1) :
    f (S ∪ A) = false := by
  obtain ⟨i, he⟩ := Finset.card_eq_one.mp ho
  have hm : i ∈ S ∩ guard f A := by rw [he]; simp
  obtain ⟨hi, hg⟩ := Finset.mem_inter.mp hm
  obtain ⟨_, eqg⟩ := cone hd hr ha (S.erase i) (by
    intro j hj gj
    have memj := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hj, gj⟩
    rw [he, Finset.mem_singleton] at memj
    exact (Finset.ne_of_mem_erase hj) memj)
  rw [← eqg] at hg
  have hh := mem_guard.mp hg
  rwa [← Finset.insert_union, Finset.insert_erase hi] at hh

theorem separated {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A B : Finset I} (ha : f A = true) (hb : f B = true) (hne : guard f A ≠ guard f B) :
    2 ≤ (B ∩ guard f A).card + (A ∩ guard f B).card := by
  by_contra! h
  have cases' :
      ((B ∩ guard f A).card = 0 ∧ (A ∩ guard f B).card = 0) ∨
      ((B ∩ guard f A).card = 0 ∧ (A ∩ guard f B).card = 1) ∨
      ((B ∩ guard f A).card = 1 ∧ (A ∩ guard f B).card = 0) := by omega
  rcases cases' with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · have hx := (cone_zero hd hr ha x).2
    have hy := (cone_zero hd hr hb y).2
    rw [Finset.union_comm] at hx
    exact hne (hx.symm.trans hy)
  · have hx := (cone_zero hd hr ha x).1
    have hy := cone_one hd hr hb y
    rw [Finset.union_comm, hy] at hx
    contradiction
  · have hx := cone_one hd hr ha x
    have hy := (cone_zero hd hr hb y).1
    rw [Finset.union_comm, hy] at hx
    contradiction

variable {m : ℕ}

def cls (G : Fin m → Finset I) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j => G j = G i

theorem crowded (hm : 0 < m) (B G : Fin m → Finset I)
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (sep : ∀ i j, G i ≠ G j →
      2 ≤ (G i ∩ B j).card + (G j ∩ B i).card) :
    ∃ i, m ≤ (cls G i).card + (G i).card := by
  classical
  let c (i j : Fin m) := (G i ∩ B j).card
  let D (i : Fin m) := Finset.univ \ cls G i
  have budget (i : Fin m) : ∑ j, c i j ≤ (G i).card := by
    calc
      _ = (Finset.univ.biUnion (fun j => G i ∩ B j)).card := by
        symm
        apply Finset.card_biUnion
        intro j hj k hk ne
        exact (dis j k ne).mono Finset.inter_subset_right Finset.inter_subset_right
      _ ≤ _ := Finset.card_le_card (by
        intro x hx
        obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_inter.mp hj).1)
  have cross (i : Fin m) : 2 * (D i).card ≤ ∑ j, (c i j + c j i) := by
    calc
      _ = ∑ _j ∈ D i, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ j ∈ D i, (c i j + c j i) := by
        apply Finset.sum_le_sum
        intro j hj
        apply sep
        intro he
        exact (Finset.mem_sdiff.mp hj).2 (by simp [cls, he])
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cross i)
  simp_rw [Finset.sum_add_distrib] at upper
  have swap : (∑ i, ∑ j, c j i) = ∑ i, ∑ j, c i j := Finset.sum_comm
  rw [swap, ← Finset.mul_sum] at upper
  have bud := Finset.sum_le_sum (s := Finset.univ) (fun i _ => budget i)
  by_contra! hn
  have less (i : Fin m) : (G i).card < (D i).card := by
    have hh := hn i
    simp [D, Finset.card_sdiff_of_subset]
    omega
  have strict : (∑ i, (G i).card) < ∑ i, (D i).card :=
    Finset.sum_lt_sum (fun i _ => (less i).le)
      ⟨⟨0,hm⟩, Finset.mem_univ _, less _⟩
  omega

theorem class_bound (f : Finset I → Bool) (B G : Fin m → Finset I)
    (h0 : f ∅ = false) (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (avoid : ∀ i, Disjoint (B i) (G i))
    (hc : ∀ i X, B i ⊆ X → Disjoint X (G i) → f X = true)
    (K : ℝ) (cap : ∀ X, f X = false → ((up f X).card : ℝ) < K)
    (i : Fin m) : ((cls G i).card : ℝ) < K := by
  classical
  let cubes := Finset.univ.filter fun X : Finset I => Disjoint X (G i) ∧ f X = false
  have mem (X : Finset I) : X ∈ cubes ↔ Disjoint X (G i) ∧ f X = false := by simp [cubes]
  have ne : cubes.Nonempty := ⟨∅, (mem _).mpr (by simp [h0])⟩
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image cubes Finset.card ne
  obtain ⟨hx,fx⟩ := (mem X).mp hX
  have eqG (j : ↥(cls G i)) : G j = G i := (Finset.mem_filter.mp j.property).2
  have missing (j : ↥(cls G i)) : ∃ k ∈ B j, k ∉ X := by
    by_contra! hh
    have cf := hc j X hh (by rw [eqG j]; exact hx)
    rw [fx] at cf
    contradiction
  choose k hk out using missing
  have sens (j : ↥(cls G i)) : k j ∈ up f X := by
    have free : k j ∉ G i := by
      rw [← eqG j]
      exact Finset.disjoint_left.mp (avoid j) (hk j)
    cases e : f (insert (k j) X) with
    | true => simp [up, fx, e]
    | false =>
      have ny := (mem _).mpr (And.intro (by
        apply Finset.disjoint_left.mpr
        intro a ha ga
        rcases Finset.mem_insert.mp ha with h | h
        · exact free (h ▸ ga)
        · exact Finset.disjoint_left.mp hx h ga) e)
      have hh := hmax _ ny
      rw [Finset.card_insert_of_notMem (out j)] at hh
      omega
  let hit (j : ↥(cls G i)) : ↥(up f X) := ⟨k j, sens j⟩
  have inj : Function.Injective hit := by
    intro a b he
    have eq : k a = k b := congrArg Subtype.val he
    apply Subtype.ext
    by_contra hn
    exact Finset.disjoint_left.mp (dis a b hn) (hk a) (eq.symm ▸ hk b)
  have le : (cls G i).card ≤ (up f X).card := by
    simpa using Fintype.card_le_of_injective hit inj
  exact lt_of_le_of_lt (by exact_mod_cast le) (cap X fx)

theorem high_exclusion {f : Finset I → Bool} {K r : ℝ} (cap : Cap f K r)
    (hK : 2 ≤ K) (hr : K-1 ≤ r) (hm : 0 < m)
    (h0 : f ∅ = false) (B : Fin m → Finset I) (hon : ∀ i, f (B i) = true)
    (minimalEdge : ∀ i, (dn f (B i)).Nonempty)
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) : (m : ℝ) < K^2 := by
  classical
  obtain ⟨hd,hn⟩ := high_rules cap hK hr
  have rp : 0 ≤ r := by linarith
  let G (i : Fin m) := guard f (B i)
  obtain ⟨i,hi⟩ := crowded hm B G dis (by
    intro i j h
    simpa only [Finset.inter_comm (B j), Finset.inter_comm (B i)] using
      separated hd hn (hon i) (hon j) h)
  have cl := class_bound f B G h0 dis (by
    intro j
    apply Finset.disjoint_left.mpr
    intro a ha hg
    have bad := mem_guard.mp hg
    rw [Finset.insert_eq_of_mem ha, hon] at bad
    contradiction) (by
    intro j X sub fr
    have ht := (cone hd hn (hon j) X (Finset.disjoint_left.mp fr)).1
    rwa [Finset.union_eq_left.mpr sub] at ht) K (by
    intro X hx
    have hc := cap X
    simp [hx] at hc
    linarith [mul_nonneg rp (Nat.cast_nonneg (dn f X).card (α := ℝ))]) i
  have gi : ((G i).card : ℝ) < K*(K-1) := by
    by_cases nonem : (G i).Nonempty
    · obtain ⟨j,hj⟩ := nonem
      have bad := mem_guard.mp hj
      have hit := down_edge (hon i) bad
      have d : (1:ℝ) ≤ ((dn f (insert j (B i))).card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨_,hit⟩ : 0 < (dn f (insert j (B i))).card)
      have hc := cap (insert j (B i))
      simp [bad] at hc
      have rk : r ≤ K := by
        linarith [mul_le_mul_of_nonneg_left d rp,
          Nat.cast_nonneg (up f (insert j (B i))).card (α := ℝ)]
      have eq : G i = up f (B i) := by ext a; simp [G, guard, up, hon]
      have db : (1:ℝ) ≤ ((dn f (B i)).card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr (minimalEdge i) : 0 < (dn f (B i)).card)
      have he := cap (B i)
      simp [hon] at he
      rw [eq]
      nlinarith [mul_le_mul_of_nonneg_left db rp,
        mul_le_mul_of_nonneg_right rk (show 0 ≤ K-1 by linarith)]
    · have he := Finset.not_nonempty_iff_eq_empty.mp nonem
      rw [he]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_pos (by linarith) (by linarith)
  have hi' : (m : ℝ) ≤ ((cls G i).card : ℝ) + ((G i).card : ℝ) := by exact_mod_cast hi
  nlinarith

end HighRange



end Problem
