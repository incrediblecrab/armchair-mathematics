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

namespace WidthStages

def cut {I : Type} (score : (I → Bool) → ℕ) (t : ℕ) (x : I → Bool) : Bool :=
  decide (t < score x)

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

theorem cut_sensitivity_budget {I : Type} [Fintype I]
    (T : Finset ℕ) (score : (I → Bool) → ℕ) (x : I → Bool) (c : I → ℕ)
    (lo : ∀ i, score x ≤ score (flip x {i}) + c i)
    (hi : ∀ i, score (flip x {i}) ≤ score x + c i) :
    (∑ t ∈ T, sensitivityAt (cut score t) x) ≤ ∑ i, c i := by
  classical
  let cross (i : I) := (T.filter fun t =>
    decide (t < score (flip x {i})) ≠ decide (t < score x)).card
  have hsum : (∑ t ∈ T, sensitivityAt (cut score t) x) = ∑ i, cross i := by
    unfold sensitivityAt cross cut
    simp only [filter_count]
    exact Finset.sum_comm
  rw [hsum]
  apply Finset.sum_le_sum
  intro i _
  exact crossing_budget T _ _ _ (hi i) (lo i)

theorem clipped_row_budget {I J : Type} [Fintype I] [Fintype J]
    (T : Finset ℕ) (S : (I × J → Bool) → ℕ) (x : I × J → Bool)
    (v : I → ℕ) (W K : ℕ)
    (hs : ∑ i, v i = S x)
    (loss : ∀ i j, S x ≤ S (flip x {(i,j)}) + v i)
    (gain : ∀ i j, S (flip x {(i,j)}) ≤ S x + (1 + K * v i))
    (cap : ∀ i, v i ≤ W) (hk : 1 ≤ K) :
    (∑ t ∈ T, sensitivityAt (cut (fun y => min (S y) W) t) x) ≤
      Fintype.card J * (Fintype.card I + K * (2 * W)) := by
  classical
  by_cases h : S x ≤ 2 * W
  · let c (z : I × J) := 1 + K * v z.1
    have hle (i : I) : v i ≤ K * v i := by
      simpa using Nat.mul_le_mul_right (v i) hk
    have a := cut_sensitivity_budget T (fun y => min (S y) W) x c
      (fun ⟨i,j⟩ => by
        dsimp [c]
        have := loss i j
        have := hle i
        omega)
      (fun ⟨i,j⟩ => by
        dsimp [c]
        have := gain i j
        omega)
    apply a.trans
    have e : (∑ z : I × J, c z) = Fintype.card J * (Fintype.card I + K * S x) := by
      rw [Fintype.sum_prod_type]
      simp only [c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
      simp
    rw [e]
    gcongr
  · have a := cut_sensitivity_budget T (fun y => min (S y) W) x (fun _ => 0)
      (fun ⟨i,j⟩ => by
        have := loss i j
        have := cap i
        dsimp
        omega)
      (fun ⟨i,j⟩ => by dsimp; omega)
    simpa using a.trans (show (∑ _z : I × J, (0 : ℕ)) ≤
      Fintype.card J * (Fintype.card I + K * (2 * W)) by simp)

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

theorem level_range (K n : ℕ) (hK : 2 ≤ K) : level K (n+1) ≤ 2 * K^n - 1 := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    have hp : 0 < K^n := pow_pos (by omega) _
    have hi : level K (n+1) + 1 ≤ 2 * K^n := by omega
    have hh := Nat.mul_le_mul_left K hi
    rw [level, pow_succ]
    have hp' : 0 < K^n * K := by positivity
    rw [Nat.mul_add] at hh
    nlinarith

end WidthStages



end Problem
