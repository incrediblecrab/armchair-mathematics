import LearnerMistakeMean.Randomised

/-!
# A randomised variant posed here, not in the paper: the RL-optimal analogue, refuted at m = 3

This is not problem (4) of Daga and Ramu (arXiv:2611.28727v1), which is stated for learners that
make at most Ldim(Int_m) mistakes. It is the analogue, posed here, for the randomised learners of
the paper's Section 9.

Pages 21–22, Section 9: "A randomised learner may predict a probability p ∈ [0,1] of the label 1 and
pays |p − y| in expectation", and the optimal expected number of mistakes of a randomised learner
in the realisable setting is the randomised Littlestone dimension RL(H).

The variant asks for a randomised learner that is worst-case optimal among randomised learners
(`RLOptimal`: every bound some randomised learner guarantees against every adversary, it guarantees
too) and whose mean on a uniform target in Int_m in uniform order is at most the natural learner's.
No numerical value of RL enters the definition. Here, at m = 3: the optimal worst case is 11/8
(`rl_value_3`; the paper lists RL(Int₃) = 11/8 on page 23), every randomised learner with worst case
at most 11/8 has mean at least 11/8 (`rmean_ge_3`), and the natural learner's mean is 4/3 < 11/8
(`natural_mean_3`). So the variant fails at m = 3 (`not_rlOptimalVariant_3`), and hence not for
every m (`not_rlOptimalVariant`, which is only the m = 3 fact). Predictions are rational.

The setting is imported: Int_m, `mean`, `natural` and the order sums from
`LearnerMistakeMean/Main.lean`; `RLearner`, `loss`, `ExpMistakeBound` and `rmean` from
`LearnerMistakeMean/Randomised.lean`.
-/

namespace LearnerMean.Randomised

open Finset

/-! ## Worst-case optimality and the RL-optimal variant (posed here) -/

/-- Predictions are probabilities. -/
def Valid {m : ℕ} (L : RLearner m) : Prop := ∀ hist x, 0 ≤ L hist x ∧ L hist x ≤ 1

/-- `L` is worst-case optimal among randomised learners: every bound that some randomised learner
guarantees against every adversary, `L` guarantees too. -/
def RLOptimal {m : ℕ} (L : RLearner m) : Prop :=
  Valid L ∧ ∀ L' : RLearner m, Valid L' → ∀ d : ℚ, ExpMistakeBound L' d → ExpMistakeBound L d

/-- The RL-optimal variant at one m, posed here (not the paper's problem (4)): some worst-case optimal
randomised learner has mean at most the natural learner's. -/
def RLOptimalVariantAt (m : ℕ) : Prop :=
  ∃ L : RLearner m, RLOptimal L ∧ rmean L ≤ mean (natural m)

/-- The RL-optimal variant for every m. -/
def RLOptimalVariant : Prop := ∀ m, RLOptimalVariantAt m

/-- The mean never exceeds a worst-case bound. -/
theorem rmean_le {m : ℕ} (L : RLearner m) (d : ℚ) (hb : ExpMistakeBound L d) : rmean L ≤ d := by
  unfold rmean
  have h1 : 0 < (intervals m).card :=
    Finset.card_pos.mpr ⟨fun _ => false, by simp [intervals]⟩
  have h2 : 0 < Nat.factorial m := Nat.factorial_pos m
  have hpos : (0 : ℚ) < ((intervals m).card * (Nat.factorial m) : ℚ) := by
    exact_mod_cast Nat.mul_pos h1 h2
  rw [div_le_iff₀ hpos]
  calc ∑ h ∈ intervals m, ∑ σ : Equiv.Perm (Fin m), loss L h (List.ofFn σ)
      ≤ ∑ h ∈ intervals m, ∑ _σ : Equiv.Perm (Fin m), d :=
        Finset.sum_le_sum (fun h hh => Finset.sum_le_sum (fun σ _ =>
          hb h hh _ (List.nodup_ofFn.mpr σ.injective)))
    _ = d * ((intervals m).card * (Nat.factorial m) : ℚ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-! ## m = 3: explicit targets and orders -/

/-- The labelling of the three points. -/
def tgt (a b c : Bool) : Hyp 3 := fun x => if x = 0 then a else if x = 1 then b else c

theorem tgt0 (a b c : Bool) : tgt a b c 0 = a := by
  first | rfl | simp [tgt]
theorem tgt1 (a b c : Bool) : tgt a b c 1 = b := by
  first | rfl | simp [tgt]
theorem tgt2 (a b c : Bool) : tgt a b c 2 = c := by
  first | rfl | simp [tgt]

def targets3 : List (Hyp 3) :=
  [tgt false false false, tgt true false false, tgt true true false, tgt true true true,
   tgt false true false, tgt false true true, tgt false false true]

def perms3 : List (List (Fin 3)) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

def nodupLists3 : List (List (Fin 3)) :=
  [[], [0], [1], [2], [0, 1], [0, 2], [1, 0], [1, 2], [2, 0], [2, 1],
   [0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

theorem intervals3_eq : intervals 3 = targets3.toFinset := by decide +kernel
theorem targets3_nodup : targets3.Nodup := by decide +kernel
theorem card3 : (intervals 3).card = 7 := by decide +kernel
theorem mem_t : ∀ a b c : Bool, (!(a && !b && c)) = true → tgt a b c ∈ intervals 3 := by
  decide +kernel

theorem nodup_mem : ∀ xs : List (Fin 3), xs.Nodup → xs ∈ nodupLists3
  | [], _ => by decide +kernel
  | [a], _ => by revert a; decide +kernel
  | [a, b], _ => by revert a b; decide +kernel
  | [a, b, c], _ => by revert a b c; decide +kernel
  | a :: b :: c :: d :: t, h => by
    exact absurd h.length_le_card (by simp only [List.length_cons, Fintype.card_fin]; omega)

theorem orderSum3 (f : List (Fin 3) → ℚ) :
    orderSum 3 (Finset.univ : Finset (Fin 3)) f = (perms3.map f).sum := by
  have e0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide +kernel
  have e1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide +kernel
  have e2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide +kernel
  have e01 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide +kernel
  have e01' : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide +kernel
  have e02 : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide +kernel
  have e02' : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide +kernel
  have e12 : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide +kernel
  have e12' : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide +kernel
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have h3 : orderSum 3 (Finset.univ : Finset (Fin 3)) f =
      ∑ x : Fin 3, ∑ y ∈ (Finset.univ : Finset (Fin 3)).erase x,
        ∑ z ∈ ((Finset.univ : Finset (Fin 3)).erase x).erase y, f [x, y, z] := by
    first
      | rfl
      | (show orderSum (2 + 1) _ _ = _; simp only [orderSum])
      | simp [orderSum]
  rw [h3, Fin.sum_univ_three]
  simp only [e0, e1, e2, Finset.sum_pair n01, Finset.sum_pair n02, Finset.sum_pair n12,
    e01, e01', e02, e02', e12, e12', Finset.sum_singleton]
  simp only [perms3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- The total over all targets in Int_3 and all orders, as an explicit sum of 42 terms. -/
theorem total_eq (F : Hyp 3 → List (Fin 3) → ℚ) :
    ∑ h ∈ intervals 3, ∑ σ : Equiv.Perm (Fin 3), F h (List.ofFn σ) =
      (targets3.map fun t => (perms3.map fun π => F t π).sum).sum := by
  have key : ∀ t, ∑ σ : Equiv.Perm (Fin 3), F t (List.ofFn σ) = (perms3.map fun π => F t π).sum :=
    fun t => (sum_perm_eq_orderSum 3 (F t)).trans (orderSum3 (F t))
  rw [intervals3_eq, List.sum_toFinset _ targets3_nodup]
  first
    | (simp only [key])
    | (congr 1; apply List.map_congr_left; intro t _; exact key t)

theorem den3 : ((intervals 3).card * (Nat.factorial 3) : ℚ) = 42 := by
  have hf : Nat.factorial 3 = 6 := by decide
  rw [card3, hf]
  norm_num

/-! ## m = 3: a learner with worst case 11/8 -/

/-- The equalising learner, as a function of the labels seen at the points 0, 1, 2 and of the
next point: p = (1 + V₁ − V₀)/2 for the game values of the two branches. -/
def opt3raw : Option Bool → Option Bool → Option Bool → ℕ → ℚ
  | none, none, none, 0 => 3/8
  | none, none, none, 1 => 5/8
  | none, none, none, 2 => 3/8
  | none, none, some false, 0 => 1/2
  | none, none, some false, 1 => 1/2
  | none, none, some true, 0 => 1/4
  | none, none, some true, 1 => 3/4
  | none, some false, none, 0 => 1/4
  | none, some false, none, 2 => 1/4
  | none, some false, some false, 0 => 1/2
  | none, some true, none, 0 => 1/2
  | none, some true, none, 2 => 1/2
  | none, some true, some false, 0 => 1/2
  | none, some true, some true, 0 => 1/2
  | some false, none, none, 1 => 1/2
  | some false, none, none, 2 => 1/2
  | some false, none, some false, 1 => 1/2
  | some false, none, some true, 1 => 1/2
  | some false, some false, none, 2 => 1/2
  | some false, some true, none, 2 => 1/2
  | some true, none, none, 1 => 3/4
  | some true, none, none, 2 => 1/4
  | some true, none, some false, 1 => 1/2
  | some true, none, some true, 1 => 1
  | some true, some true, none, 2 => 1/2
  | _, _, _, _ => 0

def opt3 : RLearner 3 := fun hist x =>
  max 0 (min 1 (opt3raw (lookup hist 0) (lookup hist 1) (lookup hist 2) x.val))

theorem opt3_valid : Valid opt3 := fun _ _ =>
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem opt3_chk : ∀ h ∈ intervals 3, ∀ xs ∈ nodupLists3, loss opt3 h xs ≤ 11 / 8 := by
  decide +kernel

theorem opt3_bound : ExpMistakeBound opt3 (11 / 8) :=
  fun h hh xs hnd => opt3_chk h hh xs (nodup_mem xs hnd)

/-! ## m = 3: every learner with worst case at most 11/8 has mean at least 11/8 -/

theorem total_ge (L : RLearner 3) (hv : Valid L) (hb : ExpMistakeBound L (11 / 8)) :
    (231 / 4 : ℚ) ≤ ∑ h ∈ intervals 3, ∑ σ : Equiv.Perm (Fin 3), loss L h (List.ofFn σ) := by
  rw [total_eq (loss L)]
  have E1 : ∀ hist x, |L hist x - lab true| = 1 - L hist x := by
    intro hist x
    have h2 := (hv hist x).2
    rw [show lab true = (1 : ℚ) from rfl, abs_of_nonpos (by linarith)]
    ring
  have E0 : ∀ hist x, |L hist x - lab false| = L hist x := by
    intro hist x
    have h1 := (hv hist x).1
    rw [show lab false = (0 : ℚ) from rfl, sub_zero, abs_of_nonneg h1]
  have h1 := hb _ (mem_t false false false rfl) [0, 1, 2] (by decide)
  have h2 := hb _ (mem_t false false false rfl) [0, 2, 1] (by decide)
  have h3 := hb _ (mem_t false false false rfl) [1, 0, 2] (by decide)
  have h4 := hb _ (mem_t false false false rfl) [1, 2, 0] (by decide)
  have h5 := hb _ (mem_t false false false rfl) [2, 0, 1] (by decide)
  have h6 := hb _ (mem_t false false false rfl) [2, 1, 0] (by decide)
  have h7 := hb _ (mem_t true false false rfl) [0, 1, 2] (by decide)
  have h8 := hb _ (mem_t true false false rfl) [0, 2, 1] (by decide)
  have h9 := hb _ (mem_t true false false rfl) [1, 0, 2] (by decide)
  have h10 := hb _ (mem_t true false false rfl) [1, 2, 0] (by decide)
  have h11 := hb _ (mem_t true false false rfl) [2, 0, 1] (by decide)
  have h12 := hb _ (mem_t true false false rfl) [2, 1, 0] (by decide)
  have h13 := hb _ (mem_t true true false rfl) [0, 1, 2] (by decide)
  have h14 := hb _ (mem_t true true false rfl) [0, 2, 1] (by decide)
  have h15 := hb _ (mem_t true true false rfl) [1, 0, 2] (by decide)
  have h16 := hb _ (mem_t true true false rfl) [1, 2, 0] (by decide)
  have h17 := hb _ (mem_t true true false rfl) [2, 0, 1] (by decide)
  have h18 := hb _ (mem_t true true false rfl) [2, 1, 0] (by decide)
  have h19 := hb _ (mem_t true true true rfl) [0, 1, 2] (by decide)
  have h20 := hb _ (mem_t true true true rfl) [0, 2, 1] (by decide)
  have h21 := hb _ (mem_t true true true rfl) [1, 0, 2] (by decide)
  have h22 := hb _ (mem_t true true true rfl) [1, 2, 0] (by decide)
  have h23 := hb _ (mem_t true true true rfl) [2, 0, 1] (by decide)
  have h24 := hb _ (mem_t true true true rfl) [2, 1, 0] (by decide)
  have h25 := hb _ (mem_t false true false rfl) [0, 1, 2] (by decide)
  have h26 := hb _ (mem_t false true false rfl) [0, 2, 1] (by decide)
  have h27 := hb _ (mem_t false true false rfl) [1, 0, 2] (by decide)
  have h28 := hb _ (mem_t false true false rfl) [1, 2, 0] (by decide)
  have h29 := hb _ (mem_t false true false rfl) [2, 0, 1] (by decide)
  have h30 := hb _ (mem_t false true false rfl) [2, 1, 0] (by decide)
  have h31 := hb _ (mem_t false true true rfl) [0, 1, 2] (by decide)
  have h32 := hb _ (mem_t false true true rfl) [0, 2, 1] (by decide)
  have h33 := hb _ (mem_t false true true rfl) [1, 0, 2] (by decide)
  have h34 := hb _ (mem_t false true true rfl) [1, 2, 0] (by decide)
  have h35 := hb _ (mem_t false true true rfl) [2, 0, 1] (by decide)
  have h36 := hb _ (mem_t false true true rfl) [2, 1, 0] (by decide)
  have h37 := hb _ (mem_t false false true rfl) [0, 1, 2] (by decide)
  have h38 := hb _ (mem_t false false true rfl) [0, 2, 1] (by decide)
  have h39 := hb _ (mem_t false false true rfl) [1, 0, 2] (by decide)
  have h40 := hb _ (mem_t false false true rfl) [1, 2, 0] (by decide)
  have h41 := hb _ (mem_t false false true rfl) [2, 0, 1] (by decide)
  have h42 := hb _ (mem_t false false true rfl) [2, 1, 0] (by decide)
  simp only [loss, lossFrom, tgt0, tgt1, tgt2, E1, E0] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42
  simp only [targets3, perms3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, loss,
    lossFrom, tgt0, tgt1, tgt2, E1, E0]
  linarith [(hv [] 0).1, (hv [] 0).2, (hv [] 1).1, (hv [] 1).2, (hv [] 2).1, (hv [] 2).2, (hv [(0, true)] 1).1, (hv [(0, true)] 1).2, (hv [(0, false)] 1).1, (hv [(0, false)] 1).2, (hv [(0, true)] 2).1, (hv [(0, true)] 2).2, (hv [(0, false)] 2).1, (hv [(0, false)] 2).2, (hv [(1, true)] 0).1, (hv [(1, true)] 0).2, (hv [(1, false)] 0).1, (hv [(1, false)] 0).2, (hv [(1, true)] 2).1, (hv [(1, true)] 2).2, (hv [(1, false)] 2).1, (hv [(1, false)] 2).2, (hv [(2, true)] 0).1, (hv [(2, true)] 0).2, (hv [(2, false)] 0).1, (hv [(2, false)] 0).2, (hv [(2, true)] 1).1, (hv [(2, true)] 1).2, (hv [(2, false)] 1).1, (hv [(2, false)] 1).2, (hv [(1, true), (0, true)] 2).1, (hv [(1, true), (0, true)] 2).2, (hv [(1, false), (0, true)] 2).1, (hv [(1, false), (0, true)] 2).2, (hv [(1, true), (0, false)] 2).1, (hv [(1, true), (0, false)] 2).2, (hv [(1, false), (0, false)] 2).1, (hv [(1, false), (0, false)] 2).2, (hv [(2, true), (0, true)] 1).1, (hv [(2, true), (0, true)] 1).2, (hv [(2, false), (0, true)] 1).1, (hv [(2, false), (0, true)] 1).2, (hv [(2, true), (0, false)] 1).1, (hv [(2, true), (0, false)] 1).2, (hv [(2, false), (0, false)] 1).1, (hv [(2, false), (0, false)] 1).2, (hv [(0, true), (1, true)] 2).1, (hv [(0, true), (1, true)] 2).2, (hv [(0, false), (1, true)] 2).1, (hv [(0, false), (1, true)] 2).2, (hv [(0, true), (1, false)] 2).1, (hv [(0, true), (1, false)] 2).2, (hv [(0, false), (1, false)] 2).1, (hv [(0, false), (1, false)] 2).2, (hv [(2, true), (1, true)] 0).1, (hv [(2, true), (1, true)] 0).2, (hv [(2, false), (1, true)] 0).1, (hv [(2, false), (1, true)] 0).2, (hv [(2, true), (1, false)] 0).1, (hv [(2, true), (1, false)] 0).2, (hv [(2, false), (1, false)] 0).1, (hv [(2, false), (1, false)] 0).2, (hv [(0, true), (2, true)] 1).1, (hv [(0, true), (2, true)] 1).2, (hv [(0, false), (2, true)] 1).1, (hv [(0, false), (2, true)] 1).2, (hv [(0, true), (2, false)] 1).1, (hv [(0, true), (2, false)] 1).2, (hv [(0, false), (2, false)] 1).1, (hv [(0, false), (2, false)] 1).2, (hv [(1, true), (2, true)] 0).1, (hv [(1, true), (2, true)] 0).2, (hv [(1, false), (2, true)] 0).1, (hv [(1, false), (2, true)] 0).2, (hv [(1, true), (2, false)] 0).1, (hv [(1, true), (2, false)] 0).2, (hv [(1, false), (2, false)] 0).1, (hv [(1, false), (2, false)] 0).2]

theorem rmean_ge_3 (L : RLearner 3) (hv : Valid L) (hb : ExpMistakeBound L (11 / 8)) :
    11 / 8 ≤ rmean L := by
  have ht := total_ge L hv hb
  unfold rmean
  rw [den3, le_div_iff₀ (by norm_num : (0 : ℚ) < 42)]
  linarith

/-! ## m = 3: the natural learner's mean is 4/3 -/

theorem natural_mean_3 : mean (natural 3) = 4 / 3 := by
  have key := total_eq (fun h π => ((mistakes (natural 3) h π : ℕ) : ℚ))
  have hN : (targets3.map fun t => (perms3.map fun π => mistakes (natural 3) t π).sum).sum = 56 := by
    decide +kernel
  have hQ : (targets3.map fun t =>
      (perms3.map fun π => ((mistakes (natural 3) t π : ℕ) : ℚ)).sum).sum = 56 := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hN
    simp only [targets3, perms3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_add, Nat.cast_zero, Nat.cast_ofNat] at h ⊢
    exact h
  have tot : ∑ h ∈ intervals 3, ∑ σ : Equiv.Perm (Fin 3),
      ((mistakes (natural 3) h (List.ofFn σ) : ℕ) : ℚ) = 56 := key.trans hQ
  unfold mean
  rw [tot, den3]
  norm_num

/-! ## Main statements -/

/-- The optimal worst case of a randomised learner for Int_3 is 11/8 = R(4) = RL(Int_3). -/
theorem rl_value_3 : (∃ L : RLearner 3, Valid L ∧ ExpMistakeBound L (11 / 8)) ∧
    ∀ L : RLearner 3, Valid L → ∀ d : ℚ, ExpMistakeBound L d → 11 / 8 ≤ d := by
  refine ⟨⟨opt3, opt3_valid, opt3_bound⟩, ?_⟩
  intro L hv d hb
  by_contra hlt
  push_neg at hlt
  have hb' : ExpMistakeBound L (11 / 8) := fun h hh xs hx => (hb h hh xs hx).trans hlt.le
  have h1 := rmean_ge_3 L hv hb'
  have h2 := rmean_le L d hb
  linarith

/-- Worst-case optimal means worst case at most 11/8. -/
theorem rlOptimal_iff_3 (L : RLearner 3) : RLOptimal L ↔ Valid L ∧ ExpMistakeBound L (11 / 8) := by
  constructor
  · rintro ⟨hv, hopt⟩
    exact ⟨hv, hopt opt3 opt3_valid (11 / 8) opt3_bound⟩
  · rintro ⟨hv, hb⟩
    refine ⟨hv, fun L' hv' d hd h hh xs hx => ?_⟩
    exact (hb h hh xs hx).trans (rl_value_3.2 L' hv' d hd)

/-- Worst-case optimal randomised learners exist at m = 3 (the statement below is not vacuous). -/
theorem exists_rlOptimal_3 : ∃ L : RLearner 3, RLOptimal L :=
  ⟨opt3, (rlOptimal_iff_3 opt3).2 ⟨opt3_valid, opt3_bound⟩⟩

/-- Every worst-case optimal randomised learner for Int_3 has a strictly larger mean than the
natural learner: at least 11/8 against 4/3. -/
theorem rlOptimal_mean_gt_3 (L : RLearner 3) (h : RLOptimal L) : mean (natural 3) < rmean L := by
  obtain ⟨hv, hb⟩ := (rlOptimal_iff_3 L).1 h
  have h1 := rmean_ge_3 L hv hb
  rw [natural_mean_3]
  linarith

theorem not_rlOptimalVariant_3 : ¬ RLOptimalVariantAt 3 := by
  rintro ⟨L, hopt, hmean⟩
  have := rlOptimal_mean_gt_3 L hopt
  linarith

theorem not_rlOptimalVariant : ¬ RLOptimalVariant := fun h => not_rlOptimalVariant_3 (h 3)

end LearnerMean.Randomised
