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

open Filter in
example {b q H e : ℕ} (h : ∀ k : ℕ, b^(k+1) ≤ H * q^(k+1) * (k+2)^e) :
    b ≤ q := by
  by_contra! hqb
  have hb : 0 < b := by omega
  by_cases hq : q = 0
  · have := h 0
    simp [hq] at this
    omega
  have hqr : (1 : ℝ) < (b : ℝ) / q := by
    apply (lt_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hq)).mpr
    simpa using (show (q : ℝ) < b by exact_mod_cast hqb)
  have conv :
      Tendsto (fun n : ℕ => (n : ℝ)^e / ((b : ℝ) / q)^n) atTop (nhds 0) := by
    exact?
  have hp : (0 : ℝ) < (b : ℝ) / q := by linarith
  have cpos : (0 : ℝ) < ((b : ℝ) / q)^2 := sq_pos_of_pos hp
  have bound := conv.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / (((H : ℝ) + 1) * (((b : ℝ) / q)^2)) by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp bound
  let k := N
  have hv := hN (k+2) (by dsimp [k]; omega)
  have hh : (b : ℝ)^(k+1) ≤ H * (q : ℝ)^(k+1) * ((k : ℝ)+2)^e := by
    exact_mod_cast h k
  have qrpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hh' : ((b : ℝ)/q)^(k+1) ≤ H * ((k : ℝ)+2)^e := by
    rw [div_pow, div_le_iff₀ (pow_pos qrpos _)]
    linarith
  have hv' : ((k : ℝ)+2)^e * (((H : ℝ)+1) * (((b : ℝ)/q)^2)) <
      ((b : ℝ)/q)^(k+2) := by
    simp only [Set.mem_Iio, Nat.cast_add, Nat.cast_ofNat] at hv
    have := (div_lt_div_iff₀ (pow_pos hp (k+2))
      (show 0 < ((H : ℝ)+1) * (((b : ℝ)/q)^2) by positivity)).mp hv
    linarith
  have hv'' : ((k : ℝ)+2)^e * (((H : ℝ)+1) * ((b : ℝ)/q)) <
      ((b : ℝ)/q)^(k+1) := by
    rw [show k+2 = (k+1)+1 by omega, pow_succ] at hv'
    apply (mul_lt_mul_iff_left₀ hp).mp
    calc
      _ = ((k : ℝ)+2)^e * (((H : ℝ)+1) * (((b : ℝ)/q)^2)) := by ring
      _ < _ := hv'
  have large : (H : ℝ) ≤ ((H : ℝ)+1) * ((b : ℝ)/q) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) H) (sub_nonneg.mpr hqr.le)]
  nlinarith [mul_le_mul_of_nonneg_right large
    (show (0 : ℝ) ≤ ((k : ℝ)+2)^e by positivity)]



end Problem
