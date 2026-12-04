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

namespace WidthBarrier

def level (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + K * level K n

theorem level_step (K n : ℕ) : level K (n+1) = level K n + K^n := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    calc
      level K (n+1+1) = 1 + K * (level K n + K^n) := by rw [level, ih]
      _ = level K (n+1) + K^(n+1) := by rw [level, pow_succ]; ring

theorem level_mono (K : ℕ) : Monotone (level K) :=
  monotone_nat_of_le_succ fun n => by rw [level_step]; omega

theorem level_range (K n : ℕ) (hK : 2 ≤ K) :
    level K (n+1) + 1 ≤ 2 * K^n := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    calc
      level K (n+1+1) + 1 = 1 + K * level K (n+1) + 1 := rfl
      _ ≤ K * (level K (n+1) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ K * (2 * K^n) := Nat.mul_le_mul_left K ih
      _ = 2 * K^(n+1) := by rw [pow_succ]; ring

noncomputable def occupied {I J : Type} [Fintype J] (x : I × J → Bool)
    (i : I) : Finset J := Finset.univ.filter fun j => x (i,j) = true

noncomputable def value {I J : Type} [Fintype J] (K : ℕ)
    (x : I × J → Bool) (i : I) := level K (occupied x i).card

noncomputable def score {I J : Type} [Fintype I] [Fintype J] (K : ℕ)
    (x : I × J → Bool) := ∑ i, value K x i

theorem score_flip {I J : Type} [Fintype I] [Fintype J] (K : ℕ)
    (x : I × J → Bool) (i : I) (j : J) :
    score K x ≤ score K (flip x {(i,j)}) + value K x i ∧
    score K (flip x {(i,j)}) ≤ score K x + (1 + K * value K x i) := by
  classical
  let y := flip x {(i,j)}
  have outside (a : I) (ha : a ≠ i) : value K y a = value K x a := by
    have e : occupied y a = occupied x a := by
      ext z
      simp [occupied, y, flip, ha]
    simp [value, e]
  have sub : occupied y i ⊆ insert j (occupied x i) := by
    intro z hz
    by_cases h : z = j
    · simp [h]
    · simpa [occupied, y, flip, h] using hz
  have hc : (occupied y i).card ≤ (occupied x i).card + 1 :=
    (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have hy : value K y i ≤ 1 + K * value K x i := level_mono K hc
  let rest := ∑ a ∈ (Finset.univ : Finset I).erase i, value K x a
  have splitx : rest + value K x i = score K x :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have splity : rest + value K y i = score K y := by
    have er : rest = ∑ a ∈ (Finset.univ : Finset I).erase i, value K y a := by
      apply Finset.sum_congr rfl
      intro a ha
      exact (outside a (Finset.ne_of_mem_erase ha)).symm
    rw [er]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  change score K x ≤ score K y + value K x i ∧
    score K y ≤ score K x + (1 + K * value K x i)
  omega

noncomputable def planted {I J : Type} (i : I) (A : Finset J) (z : I × J) : Bool :=
  decide (z.1 = i ∧ z.2 ∈ A)

theorem planted_score {I J : Type} [Fintype I] [Fintype J]
    (K : ℕ) (i : I) (A : Finset J) :
    score K (planted i A) = level K A.card := by
  classical
  have hrow (a : I) : occupied (planted i A) a = if a = i then A else ∅ := by
    by_cases h : a = i <;> ext j <;> simp [h, occupied, planted]
  have hval (a : I) : value K (planted i A) a =
      if a = i then level K A.card else 0 := by
    by_cases h : a = i <;> simp [value, hrow, h, level]
  simp [score, hval]

def cut {I : Type} (S : (I → Bool) → ℕ) (t : ℕ) (x : I → Bool) : Bool :=
  decide (t < S x)

theorem crossing_budget (T : Finset ℕ) (u v c : ℕ)
    (hu : u ≤ v + c) (hv : v ≤ u + c) :
    (T.filter fun t => decide (t < u) ≠ decide (t < v)).card ≤ c := by
  classical
  have hs : (T.filter fun t => decide (t < u) ≠ decide (t < v)) ⊆
      Finset.Ico (min u v) (max u v) := by
    intro t ht
    have hn := (Finset.mem_filter.mp ht).2
    apply Finset.mem_Ico.mpr
    by_cases a : t < u <;> by_cases b : t < v <;> simp_all
  have hh := Finset.card_le_card hs
  rw [Nat.card_Ico] at hh
  omega

theorem filter_count {α : Type} (U : Finset α) (p : α → Prop) [DecidablePred p] :
    (U.filter p).card = ∑ i ∈ U, if p i then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem cut_budget {I : Type} [Fintype I]
    (T : Finset ℕ) (S : (I → Bool) → ℕ) (x : I → Bool) (c : I → ℕ)
    (lo : ∀ i, S x ≤ S (flip x {i}) + c i)
    (hi : ∀ i, S (flip x {i}) ≤ S x + c i) :
    (∑ t ∈ T, sensitivityAt (cut S t) x) ≤ ∑ i, c i := by
  classical
  let cross (i : I) := (T.filter fun t =>
    decide (t < S (flip x {i})) ≠ decide (t < S x)).card
  have hsum : (∑ t ∈ T, sensitivityAt (cut S t) x) = ∑ i, cross i := by
    unfold sensitivityAt cross cut
    simp only [filter_count]
    exact Finset.sum_comm
  rw [hsum]
  exact Finset.sum_le_sum fun i _ => crossing_budget T _ _ _ (hi i) (lo i)

noncomputable def table {I J : Type} [Fintype I] [Fintype J] (K W t : ℕ) :
    (I × J → Bool) → Bool := cut (fun x => min (score K x) W) t

theorem table_budget {I J : Type} [Fintype I] [Fintype J]
    (K : ℕ) (hK : 2 ≤ K) (T : Finset ℕ) (x : I × J → Bool) :
    let W := level K (Fintype.card J)
    (∑ t ∈ T, sensitivityAt (table K W t) x) ≤
      Fintype.card J * (Fintype.card I + K * (2 * W)) := by
  classical
  intro W
  have cap (i : I) : value K x i ≤ W := level_mono K (Finset.card_le_univ _)
  by_cases h : score K x ≤ 2 * W
  · let c (z : I × J) := 1 + K * value K x z.1
    have aux (i : I) : value K x i ≤ K * value K x i := by
      simpa using Nat.mul_le_mul_right (value K x i) (show 1 ≤ K by omega)
    apply (cut_budget T (fun y => min (score K y) W) x c
      (fun ⟨i,j⟩ => by
        dsimp [c]
        have := (score_flip K x i j).1
        have := aux i
        omega)
      (fun ⟨i,j⟩ => by
        dsimp [c]
        have := (score_flip K x i j).2
        omega)).trans
    have e : (∑ z : I × J, c z) = Fintype.card J * (Fintype.card I + K * score K x) := by
      rw [Fintype.sum_prod_type]
      simp only [c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [score]
    rw [e]
    gcongr
  · apply (cut_budget T (fun y => min (score K y) W) x (fun _ => 0)
      (fun ⟨i,j⟩ => by
        dsimp
        have := (score_flip K x i j).1
        have := cap i
        omega)
      (fun ⟨i,j⟩ => by dsimp; omega)).trans
    simp

theorem minimal_row_barrier (K d : ℕ) (hK : 2 ≤ K) :
    ∃ (T : Finset ℕ)
        (F : ℕ → (Fin (K^(d+1)) × Fin (d+1) → Bool) → Bool),
      T.card = K^d ∧
      (∀ t ∈ T, ∀ i (A : Finset (Fin (d+1))),
        F t (planted i A) = decide (A = Finset.univ)) ∧
      ∀ x, (∑ t ∈ T, sensitivityAt (F t) x) ≤ T.card * (5 * (d+1) * K) := by
  classical
  let W := level K (d+1)
  let T := Finset.Ico (level K d) W
  have tc : T.card = K^d := by simp [T, W, Nat.card_Ico, level_step]
  refine ⟨T, table K W, tc, ?_, ?_⟩
  · intro t ht i A
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ht
    by_cases ha : A = Finset.univ
    · subst A
      simpa [table, cut, planted_score, W] using hu
    · have hlt : A.card < d+1 := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ha)
      have hd := level_mono K (show A.card ≤ d by omega)
      have hn : ¬t < min (level K A.card) W := by omega
      simp [table, cut, planted_score, hn, ha]
  · intro x
    have h := table_budget K hK T x
    simp only [Fintype.card_fin] at h
    apply h.trans
    rw [tc, pow_succ K d]
    have hr := level_range K d hK
    have hb : 2 * level K (d+1) ≤ 4 * K^d := by omega
    calc
      _ ≤ (d+1) * (K^d * K + K * (4 * K^d)) := by gcongr
      _ = _ := by ring

end WidthBarrier



end Problem
