import LearnerMistakeMean.Main

/-!
# A randomised variant posed here, not in the paper: the Ldim bound held only in expectation

This is not problem (4) of Daga and Ramu (arXiv:2611.28727v1), which is stated for learners that
make at most Ldim(Int_m) mistakes. It is a hybrid of that problem with the randomised learners of
the paper's Section 9, posed here.

Page 21, Section 9: "A randomised learner may predict a probability p ∈ [0,1] of the label 1 and
pays |p − y| in expectation."

The variant asks for a randomised learner whose expected loss |p − y|, summed along the stream, is
at most Ldim(Int_m) against every adversary, and whose mean over a uniform target in Int_m and a
uniform order is at most the natural learner's. In Section 9 the optimal worst case of a randomised
learner is RL(Int_m), well below Ldim(Int_m), so the bound here is loose; the RL-optimal variant is
in `LearnerMistakeMean/RandomisedRL.lean`.

The setting (Int_m, Ldim, `mean`, `natural`) is the one of `LearnerMistakeMean/Main.lean`, imported.
Here `rl m` is the natural learner that predicts 1/2 at exact ties. It is not an RL-optimal learner.
Its mean equals the natural learner's for every m (`rl_mean_eq`), and at m = 24 its expected loss
is at most 6 ≤ Ldim(Int₂₄) against every adversary (`rl_bound24`), so the variant holds at m = 24
(`randLdimVariant_24`).
-/

namespace LearnerMean.Randomised

/-! ## Randomised learners, Section 9 model -/

/-- A randomised learner: from the history and the next point, a probability of the label 1. -/
def RLearner (m : ℕ) := List (Fin m × Bool) → Fin m → ℚ

def lab : Bool → ℚ
  | true => 1
  | false => 0

/-- Expected number of mistakes: the learner pays |p − y| at each step (Section 9). -/
def lossFrom {m : ℕ} (L : RLearner m) (h : Hyp m) : List (Fin m × Bool) → List (Fin m) → ℚ
  | _, [] => 0
  | hist, x :: xs => |L hist x - lab (h x)| + lossFrom L h ((x, h x) :: hist) xs

def loss {m : ℕ} (L : RLearner m) (h : Hyp m) (xs : List (Fin m)) : ℚ := lossFrom L h [] xs

/-- "makes at most d mistakes (in expectation) against every adversary": the prediction p is a
deterministic function of the labelled history, so every play of an adaptive adversary is a
target in Int_m with a duplicate-free sequence of points, as in `MistakeBound`. -/
def ExpMistakeBound {m : ℕ} (L : RLearner m) (d : ℚ) : Prop :=
  ∀ h ∈ intervals m, ∀ xs : List (Fin m), xs.Nodup → loss L h xs ≤ d

/-- Mean expected mistakes over a uniform target in Int_m and a uniform order (page 21). -/
noncomputable def rmean {m : ℕ} (L : RLearner m) : ℚ :=
  (∑ h ∈ intervals m, ∑ σ : Equiv.Perm (Fin m), loss L h (List.ofFn σ)) /
    ((intervals m).card * (Nat.factorial m) : ℚ)

/-- The variant posed here, at one m: a randomised learner (predictions in [0, 1]) with expected loss
at most Ldim(Int_m) against every adversary and mean at most the natural learner's. Not the paper's
problem (4). -/
def RandLdimVariantAt (m : ℕ) : Prop :=
  ∃ L : RLearner m, (∀ hist x, 0 ≤ L hist x ∧ L hist x ≤ 1) ∧
    ExpMistakeBound L (ldim (intervals m)) ∧ rmean L ≤ mean (natural m)

/-! ## The learner: the natural learner, predicting 1/2 at exact ties -/

def posOf {m : ℕ} (hist : List (Fin m × Bool)) : List ℕ :=
  (hist.filter (fun e => e.2)).map (fun e => e.1.val)

def negOf {m : ℕ} (hist : List (Fin m × Bool)) : List ℕ :=
  (hist.filter (fun e => !e.2)).map (fun e => e.1.val)

def candL (m lo : ℕ) (neg : List ℕ) : List ℕ :=
  (List.range m).filter (fun a => a ≤ lo ∧ neg.all (fun n => !(a ≤ n ∧ n ≤ lo)))

def candR (m hi : ℕ) (neg : List ℕ) : List ℕ :=
  (List.range m).filter (fun b => hi ≤ b ∧ neg.all (fun n => !(hi ≤ n ∧ n ≤ b)))

inductive Kind where
  | known (y : Bool)
  | noPos
  | inside
  | left (c k : ℕ)
  | right (c k : ℕ)

def kind (m : ℕ) (hist : List (Fin m × Bool)) (x : Fin m) : Kind :=
  match lookup hist x with
  | some y => Kind.known y
  | none =>
    match (posOf hist).min?, (posOf hist).max? with
    | some lo, some hi =>
      if lo ≤ x.val ∧ x.val ≤ hi then Kind.inside
      else if x.val < lo then
        Kind.left (candL m lo (negOf hist)).length
          ((candL m lo (negOf hist)).filter (fun a => a ≤ x.val)).length
      else
        Kind.right (candR m hi (negOf hist)).length
          ((candR m hi (negOf hist)).filter (fun b => x.val ≤ b)).length
    | _, _ => Kind.noPos

def predK : Kind → Bool
  | Kind.known y => y
  | Kind.noPos => false
  | Kind.inside => true
  | Kind.left c k => decide (c < 2 * k)
  | Kind.right c k => decide (c < 2 * k)

def tieK : Kind → Bool
  | Kind.left c k => decide (c = 2 * k)
  | Kind.right c k => decide (c = 2 * k)
  | _ => false

def rpred (K : Kind) : ℚ := if tieK K = true then 1 / 2 else lab (predK K)

/-- The natural learner that predicts 1/2 at exact ties (and the natural label elsewhere). Despite
the name it is not an RL-optimal learner: its worst case at m = 24 is 6, against RL(Int₂₄) ≈ 4.02. -/
def rl (m : ℕ) : RLearner m := fun hist x => rpred (kind m hist x)

theorem rl_apply {m : ℕ} (hist : List (Fin m × Bool)) (x : Fin m) :
    rl m hist x = rpred (kind m hist x) := rfl

theorem natural_eq (m : ℕ) (hist : List (Fin m × Bool)) (x : Fin m) :
    natural m hist x = predK (kind m hist x) := by
  have e1 : natural m hist x = (match lookup hist x with
    | some y => y
    | none =>
      match (posOf hist).min?, (posOf hist).max? with
      | some lo, some hi =>
        if lo ≤ x.val ∧ x.val ≤ hi then true
        else if x.val < lo then
          decide ((candL m lo (negOf hist)).length <
            2 * ((candL m lo (negOf hist)).filter (fun a => a ≤ x.val)).length)
        else
          decide ((candR m hi (negOf hist)).length <
            2 * ((candR m hi (negOf hist)).filter (fun b => x.val ≤ b)).length)
      | _, _ => false) := rfl
  rw [e1]
  unfold kind
  cases lookup hist x with
  | some y => rfl
  | none =>
    cases (posOf hist).min? with
    | none => rfl
    | some lo =>
      cases (posOf hist).max? with
      | none => rfl
      | some hi =>
        dsimp only
        split_ifs <;> rfl

/-- The learner is the natural learner, except that at an exact tie it predicts 1/2. -/
theorem rl_spec (m : ℕ) (hist : List (Fin m × Bool)) (x : Fin m) :
    rl m hist x = if tieK (kind m hist x) = true then 1 / 2 else lab (natural m hist x) := by
  rw [natural_eq]; rfl

theorem rpred_range (K : Kind) : 0 ≤ rpred K ∧ rpred K ≤ 1 := by
  unfold rpred
  split_ifs
  · norm_num
  · cases predK K <;> simp [lab]

theorem tie_pred : ∀ K : Kind, tieK K = true → predK K = false
  | Kind.known _, h => by simp [tieK] at h
  | Kind.noPos, h => by simp [tieK] at h
  | Kind.inside, h => by simp [tieK] at h
  | Kind.left c k, h => by
    simp only [tieK, decide_eq_true_eq] at h
    simp only [predK, decide_eq_false_iff_not]
    omega
  | Kind.right c k, h => by
    simp only [tieK, decide_eq_true_eq] at h
    simp only [predK, decide_eq_false_iff_not]
    omega

theorem half_abs0 : |(1 : ℚ) / 2 - lab false| = 1 / 2 := by
  rw [show (1 : ℚ) / 2 - lab false = 1 / 2 by simp [lab]]
  exact abs_of_pos (by norm_num)

theorem half_abs1 : |(1 : ℚ) / 2 - lab true| = 1 / 2 := by
  rw [show (1 : ℚ) / 2 - lab true = -(1 / 2) by norm_num [lab], abs_neg]
  exact abs_of_pos (by norm_num)

theorem step_split (K : Kind) (y : Bool) :
    |rpred K - lab y| = ((if predK K = y then 0 else 1 : ℕ) : ℚ) +
      (if tieK K = true then 1 / 2 - lab y else 0) := by
  by_cases ht : tieK K = true
  · have hp := tie_pred K ht
    have hr : rpred K = 1 / 2 := by simp [rpred, ht]
    rw [hr, hp, if_pos ht]
    cases y
    · rw [half_abs0]; simp [lab]
    · rw [half_abs1]; norm_num [lab]
  · have hr : rpred K = lab (predK K) := by simp [rpred, ht]
    rw [hr, if_neg ht]
    cases predK K <;> cases y <;> norm_num [lab]

/-! ## The mean: equal to the natural learner's, for every m -/

def tieSum (m : ℕ) (h : Hyp m) : List (Fin m × Bool) → List (Fin m) → ℚ
  | _, [] => 0
  | hist, x :: xs => (if tieK (kind m hist x) = true then 1 / 2 - lab (h x) else 0) +
      tieSum m h ((x, h x) :: hist) xs

theorem loss_decomp (m : ℕ) (h : Hyp m) (xs : List (Fin m)) : ∀ hist : List (Fin m × Bool),
    lossFrom (rl m) h hist xs = (mistakesFrom (natural m) h hist xs : ℚ) + tieSum m h hist xs := by
  induction xs with
  | nil => intro hist; simp [lossFrom, mistakesFrom, tieSum]
  | cons x xs ih =>
    intro hist
    simp only [lossFrom, mistakesFrom, tieSum]
    rw [rl_apply, step_split, natural_eq, ih]
    push_cast
    ring

def histOf {m : ℕ} (h : Hyp m) (pre : List (Fin m)) : List (Fin m × Bool) :=
  pre.map (fun p => (p, h p))

theorem histOf_cons {m : ℕ} (h : Hyp m) (x : Fin m) (pre : List (Fin m)) :
    histOf h (x :: pre) = (x, h x) :: histOf h pre := rfl

theorem posOf_cons_true {m : ℕ} (x : Fin m) (hist : List (Fin m × Bool)) :
    posOf ((x, true) :: hist) = x.val :: posOf hist := rfl
theorem posOf_cons_false {m : ℕ} (x : Fin m) (hist : List (Fin m × Bool)) :
    posOf ((x, false) :: hist) = posOf hist := rfl
theorem negOf_cons_true {m : ℕ} (x : Fin m) (hist : List (Fin m × Bool)) :
    negOf ((x, true) :: hist) = negOf hist := rfl
theorem negOf_cons_false {m : ℕ} (x : Fin m) (hist : List (Fin m × Bool)) :
    negOf ((x, false) :: hist) = x.val :: negOf hist := rfl

theorem interval_apply {m a b : ℕ} (x : Fin m) :
    (interval a b : Hyp m) x = decide (a ≤ x.val ∧ x.val ≤ b) := rfl

theorem mem_posOf_hist {m : ℕ} {h : Hyp m} {pre : List (Fin m)} {q : ℕ} :
    q ∈ posOf (histOf h pre) ↔ ∃ p ∈ pre, h p = true ∧ p.val = q := by
  unfold posOf histOf
  constructor
  · intro hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    obtain ⟨he1, he2⟩ := List.mem_filter.mp he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he1
    exact ⟨p, hp, he2, rfl⟩
  · rintro ⟨p, hp, hpt, rfl⟩
    exact List.mem_map.mpr ⟨(p, h p), List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, hpt⟩, rfl⟩

theorem mem_negOf_hist {m : ℕ} {h : Hyp m} {pre : List (Fin m)} {q : ℕ} :
    q ∈ negOf (histOf h pre) ↔ ∃ p ∈ pre, h p = false ∧ p.val = q := by
  unfold negOf histOf
  constructor
  · intro hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    obtain ⟨he1, he2⟩ := List.mem_filter.mp he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he1
    exact ⟨p, hp, by simpa using he2, rfl⟩
  · rintro ⟨p, hp, hpt, rfl⟩
    exact List.mem_map.mpr ⟨(p, h p),
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, by simp [hpt]⟩, rfl⟩

theorem lookup_hist_none {m : ℕ} {h : Hyp m} {x : Fin m} :
    ∀ {pre : List (Fin m)}, x ∉ pre → lookup (histOf h pre) x = none
  | [], _ => rfl
  | p :: pre, hx => by
    have h1 : p ≠ x := by
      rintro rfl
      exact hx (List.mem_cons.mpr (Or.inl rfl))
    have h2 : x ∉ pre := fun e => hx (List.mem_cons.mpr (Or.inr e))
    show (if p = x then some (h p) else lookup (histOf h pre) x) = none
    rw [if_neg h1]
    exact lookup_hist_none h2

theorem posOf_hist_false {m : ℕ} :
    ∀ pre : List (Fin m), posOf (histOf (fun _ => false : Hyp m) pre) = []
  | [] => rfl
  | _ :: pre => posOf_hist_false pre

theorem tie_of_nopos {m : ℕ} {hist : List (Fin m × Bool)} {x : Fin m} (hp : posOf hist = []) :
    tieK (kind m hist x) = false := by
  unfold kind
  rw [hp]
  cases lookup hist x <;> rfl

theorem kind_spec {m : ℕ} (hist : List (Fin m × Bool)) (x : Fin m) (hl : lookup hist x = none) :
    (posOf hist = [] ∧ kind m hist x = Kind.noPos) ∨
    ∃ lo hi, (posOf hist).min? = some lo ∧ (posOf hist).max? = some hi ∧
      ((lo ≤ x.val ∧ x.val ≤ hi ∧ kind m hist x = Kind.inside) ∨
       (x.val < lo ∧ kind m hist x = Kind.left (candL m lo (negOf hist)).length
          ((candL m lo (negOf hist)).filter (fun a => a ≤ x.val)).length) ∨
       (hi < x.val ∧ kind m hist x = Kind.right (candR m hi (negOf hist)).length
          ((candR m hi (negOf hist)).filter (fun b => x.val ≤ b)).length)) := by
  rcases hmn : (posOf hist).min? with _ | lo
  · left
    refine ⟨List.min?_eq_none_iff.mp hmn, ?_⟩
    simp only [kind, hl, hmn]
  · rcases hmx : (posOf hist).max? with _ | hi
    · exfalso
      have h1 : posOf hist = [] := List.max?_eq_none_iff.mp hmx
      rw [h1] at hmn
      simp at hmn
    · right
      refine ⟨lo, hi, by simp [hmn], by simp [hmx], ?_⟩
      by_cases h1 : lo ≤ x.val ∧ x.val ≤ hi
      · left
        refine ⟨h1.1, h1.2, ?_⟩
        simp only [kind, hl, hmn, hmx]
        rw [if_pos h1]
      · by_cases h2 : x.val < lo
        · right; left
          refine ⟨h2, ?_⟩
          simp only [kind, hl, hmn, hmx]
          rw [if_neg h1, if_pos h2]
        · right; right
          refine ⟨?_, ?_⟩
          · by_contra hc
            exact h1 ⟨by omega, by omega⟩
          · simp only [kind, hl, hmn, hmx]
            rw [if_neg h1, if_neg h2]

/-! ### Candidate sets as finsets -/

def SL (m lo : ℕ) (neg : List ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun a => a ≤ lo ∧ ∀ n ∈ neg, ¬(a ≤ n ∧ n ≤ lo))

def SR (m hi : ℕ) (neg : List ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun b => hi ≤ b ∧ ∀ n ∈ neg, ¬(hi ≤ n ∧ n ≤ b))

theorem mem_SL {m lo t : ℕ} {neg : List ℕ} :
    t ∈ SL m lo neg ↔ t < m ∧ t ≤ lo ∧ ∀ n ∈ neg, ¬(t ≤ n ∧ n ≤ lo) := by
  unfold SL
  rw [Finset.mem_filter, Finset.mem_range]

theorem mem_SR {m hi t : ℕ} {neg : List ℕ} :
    t ∈ SR m hi neg ↔ t < m ∧ hi ≤ t ∧ ∀ n ∈ neg, ¬(hi ≤ n ∧ n ≤ t) := by
  unfold SR
  rw [Finset.mem_filter, Finset.mem_range]

theorem SL_card_le (m lo : ℕ) (neg : List ℕ) : (SL m lo neg).card ≤ m := by
  unfold SL
  exact (Finset.card_filter_le _ _).trans (Finset.card_range m).le

theorem SR_card_le (m hi : ℕ) (neg : List ℕ) : (SR m hi neg).card ≤ m := by
  unfold SR
  exact (Finset.card_filter_le _ _).trans (Finset.card_range m).le

theorem len_filter_range (p : ℕ → Bool) (m : ℕ) :
    ((List.range m).filter p).length = ((Finset.range m).filter (fun a => p a = true)).card := by
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter p List.nodup_range)]
  congr 1
  ext a
  simp

theorem forall_iff1 (neg : List ℕ) (u v : ℕ) :
    (∀ x ∈ neg, x < u ∨ v < x) ↔ ∀ n ∈ neg, u ≤ n → v < n := by
  constructor
  · intro h n hn h1
    have := h n hn
    omega
  · intro h n hn
    by_cases h1 : u ≤ n
    · have := h n hn h1
      omega
    · omega

theorem candL_len (m lo : ℕ) (neg : List ℕ) : (candL m lo neg).length = (SL m lo neg).card := by
  unfold candL SL
  rw [len_filter_range]
  congr 1
  apply Finset.filter_congr
  intro a _
  simp [List.all_eq_true]
  try rw [forall_iff1]
  try tauto

theorem candR_len (m hi : ℕ) (neg : List ℕ) : (candR m hi neg).length = (SR m hi neg).card := by
  unfold candR SR
  rw [len_filter_range]
  congr 1
  apply Finset.filter_congr
  intro a _
  simp [List.all_eq_true]
  try rw [forall_iff1]
  try tauto

theorem candL_filter_len (m lo x : ℕ) (neg : List ℕ) :
    ((candL m lo neg).filter (fun a => a ≤ x)).length =
      ((SL m lo neg).filter (fun a => a ≤ x)).card := by
  unfold candL SL
  rw [List.filter_filter, len_filter_range, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro a _
  simp [List.all_eq_true]
  try rw [forall_iff1]
  try tauto

theorem candR_filter_len (m hi x : ℕ) (neg : List ℕ) :
    ((candR m hi neg).filter (fun b => x ≤ b)).length =
      ((SR m hi neg).filter (fun b => x ≤ b)).card := by
  unfold candR SR
  rw [List.filter_filter, len_filter_range, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro a _
  simp [List.all_eq_true]
  try rw [forall_iff1]
  try tauto

/-! ### Reflection at a tie -/

theorem reflectL (S : Finset ℕ) (lo x : ℕ) (hlo : lo ∈ S) (hle : ∀ s ∈ S, s ≤ lo)
    (hcl : ∀ s ∈ S, ∀ t, s ≤ t → t ≤ lo → t ∈ S) (hx : x < lo)
    (htie : S.card = 2 * (S.filter (fun a => a ≤ x)).card) :
    ∀ a ∈ S, a ≤ 2 * x + 1 ∧ 2 * x + 1 - a ∈ S := by
  have hsplit : (S.filter (fun a => a ≤ x)).card + (S.filter (fun a => ¬ a ≤ x)).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨lo, hlo⟩
  have hApos : 0 < (S.filter (fun a => a ≤ x)).card := by omega
  obtain ⟨s0, hs0⟩ := Finset.card_pos.mp hApos
  have hs0' := Finset.mem_filter.mp hs0
  have hB : S.filter (fun a => ¬ a ≤ x) = Finset.Ioc x lo := by
    ext t
    rw [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨ht, htx⟩
      exact ⟨by omega, hle t ht⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hcl s0 hs0'.1 t (by omega) h2, by omega⟩
  rw [hB, Nat.card_Ioc] at hsplit
  have hAle : (S.filter (fun a => a ≤ x)).card ≤ x + 1 := by
    calc (S.filter (fun a => a ≤ x)).card ≤ (Finset.range (x + 1)).card := by
          apply Finset.card_le_card
          intro t ht
          rw [Finset.mem_range]
          have := (Finset.mem_filter.mp ht).2
          omega
      _ = x + 1 := Finset.card_range _
  have hlow : ∀ a ∈ S.filter (fun a => a ≤ x), 2 * x + 1 ≤ a + lo := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have hsub : Finset.Icc a x ⊆ S.filter (fun a => a ≤ x) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      exact Finset.mem_filter.mpr ⟨hcl a ha'.1 t ht.1 (by omega), ht.2⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  have hAeq : S.filter (fun a => a ≤ x) = Finset.Icc (2 * x + 1 - lo) x := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      have h1 := hlow t ht
      have h2 := (Finset.mem_filter.mp ht).2
      rw [Finset.mem_Icc]
      omega
    · rw [Nat.card_Icc]
      omega
  intro a ha
  by_cases hax : a ≤ x
  · have h1 := hlow a (Finset.mem_filter.mpr ⟨ha, hax⟩)
    refine ⟨by omega, ?_⟩
    have : 2 * x + 1 - a ∈ S.filter (fun a => ¬ a ≤ x) := by
      rw [hB, Finset.mem_Ioc]; omega
    exact (Finset.mem_filter.mp this).1
  · have hal := hle a ha
    refine ⟨by omega, ?_⟩
    have : 2 * x + 1 - a ∈ S.filter (fun a => a ≤ x) := by
      rw [hAeq, Finset.mem_Icc]; omega
    exact (Finset.mem_filter.mp this).1

theorem reflectR (S : Finset ℕ) (hi x : ℕ) (hhi : hi ∈ S) (hge : ∀ s ∈ S, hi ≤ s)
    (hcl : ∀ s ∈ S, ∀ t, hi ≤ t → t ≤ s → t ∈ S) (hx : hi < x)
    (htie : S.card = 2 * (S.filter (fun b => x ≤ b)).card) :
    ∀ b ∈ S, b + 1 ≤ 2 * x ∧ 2 * x - 1 - b ∈ S := by
  have hsplit : (S.filter (fun b => x ≤ b)).card + (S.filter (fun b => ¬ x ≤ b)).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨hi, hhi⟩
  have hApos : 0 < (S.filter (fun b => x ≤ b)).card := by omega
  obtain ⟨s0, hs0⟩ := Finset.card_pos.mp hApos
  have hs0' := Finset.mem_filter.mp hs0
  have hB : S.filter (fun b => ¬ x ≤ b) = Finset.Ico hi x := by
    ext t
    rw [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨ht, htx⟩
      exact ⟨hge t ht, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hcl s0 hs0'.1 t h1 (by omega), by omega⟩
  rw [hB, Nat.card_Ico] at hsplit
  have hup : ∀ b ∈ S.filter (fun b => x ≤ b), b + hi + 1 ≤ 2 * x := by
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    have hsub : Finset.Icc x b ⊆ S.filter (fun b => x ≤ b) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      exact Finset.mem_filter.mpr ⟨hcl b hb'.1 t (by omega) ht.2, ht.1⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  have hAeq : S.filter (fun b => x ≤ b) = Finset.Icc x (2 * x - 1 - hi) := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      have h1 := hup t ht
      have h2 := (Finset.mem_filter.mp ht).2
      rw [Finset.mem_Icc]
      omega
    · rw [Nat.card_Icc]
      omega
  intro b hb
  by_cases hbx : x ≤ b
  · have h1 := hup b (Finset.mem_filter.mpr ⟨hb, hbx⟩)
    refine ⟨by omega, ?_⟩
    have : 2 * x - 1 - b ∈ S.filter (fun b => ¬ x ≤ b) := by
      rw [hB, Finset.mem_Ico]; omega
    exact (Finset.mem_filter.mp this).1
  · have hbh := hge b hb
    refine ⟨by omega, ?_⟩
    have : 2 * x - 1 - b ∈ S.filter (fun b => x ≤ b) := by
      rw [hAeq, Finset.mem_Icc]; omega
    exact (Finset.mem_filter.mp this).1

/-! ### Structure of the version space of an interval target -/

theorem pos_in {m a b : ℕ} {pre : List (Fin m)} {n : ℕ}
    (hn : n ∈ posOf (histOf (interval a b) pre)) : a ≤ n ∧ n ≤ b ∧ n < m := by
  obtain ⟨p, _, hp, rfl⟩ := mem_posOf_hist.mp hn
  rw [interval_apply] at hp
  have := of_decide_eq_true hp
  exact ⟨this.1, this.2, p.isLt⟩

theorem neg_out {m a b : ℕ} {pre : List (Fin m)} {n : ℕ}
    (hn : n ∈ negOf (histOf (interval a b) pre)) : ¬(a ≤ n ∧ n ≤ b) := by
  obtain ⟨p, _, hp, rfl⟩ := mem_negOf_hist.mp hn
  rw [interval_apply] at hp
  exact of_decide_eq_false hp

theorem left_struct {m a b : ℕ} {pre : List (Fin m)} {lo : ℕ}
    (hmn : (posOf (histOf (interval a b) pre)).min? = some lo) :
    lo ∈ posOf (histOf (interval a b) pre) ∧ a ≤ lo ∧ lo ≤ b ∧ lo < m ∧
    (∀ n ∈ posOf (histOf (interval a b) pre), lo ≤ n) ∧
    lo ∈ SL m lo (negOf (histOf (interval a b) pre)) ∧
    a ∈ SL m lo (negOf (histOf (interval a b) pre)) ∧
    (∀ s ∈ SL m lo (negOf (histOf (interval a b) pre)), s ≤ lo) ∧
    (∀ s ∈ SL m lo (negOf (histOf (interval a b) pre)), ∀ t, s ≤ t → t ≤ lo →
      t ∈ SL m lo (negOf (histOf (interval a b) pre))) := by
  obtain ⟨hlo, hmin⟩ := List.min?_eq_some_iff.mp hmn
  obtain ⟨h1, h2, h3⟩ := pos_in hlo
  refine ⟨hlo, h1, h2, h3, hmin, ?_, ?_, ?_, ?_⟩
  · rw [mem_SL]
    exact ⟨h3, le_refl _, fun n hn ⟨hc1, hc2⟩ => neg_out hn ⟨by omega, by omega⟩⟩
  · rw [mem_SL]
    exact ⟨by omega, h1, fun n hn ⟨hc1, hc2⟩ => neg_out hn ⟨hc1, by omega⟩⟩
  · intro s hsS
    exact (mem_SL.mp hsS).2.1
  · intro s hsS t h1' h2'
    obtain ⟨_, _, hn⟩ := mem_SL.mp hsS
    rw [mem_SL]
    exact ⟨by omega, h2', fun n hn' ⟨hc1, hc2⟩ => hn n hn' ⟨by omega, hc2⟩⟩

theorem right_struct {m a b : ℕ} {pre : List (Fin m)} {hi : ℕ} (hbm : b < m)
    (hmx : (posOf (histOf (interval a b) pre)).max? = some hi) :
    hi ∈ posOf (histOf (interval a b) pre) ∧ a ≤ hi ∧ hi ≤ b ∧
    (∀ n ∈ posOf (histOf (interval a b) pre), n ≤ hi) ∧
    hi ∈ SR m hi (negOf (histOf (interval a b) pre)) ∧
    b ∈ SR m hi (negOf (histOf (interval a b) pre)) ∧
    (∀ s ∈ SR m hi (negOf (histOf (interval a b) pre)), hi ≤ s) ∧
    (∀ s ∈ SR m hi (negOf (histOf (interval a b) pre)), ∀ t, hi ≤ t → t ≤ s →
      t ∈ SR m hi (negOf (histOf (interval a b) pre))) := by
  obtain ⟨hhi, hmax⟩ := List.max?_eq_some_iff.mp hmx
  obtain ⟨h1, h2, h3⟩ := pos_in hhi
  refine ⟨hhi, h1, h2, hmax, ?_, ?_, ?_, ?_⟩
  · rw [mem_SR]
    exact ⟨h3, le_refl _, fun n hn ⟨hc1, hc2⟩ => neg_out hn ⟨by omega, by omega⟩⟩
  · rw [mem_SR]
    exact ⟨hbm, h2, fun n hn ⟨hc1, hc2⟩ => neg_out hn ⟨by omega, hc2⟩⟩
  · intro s hsS
    exact (mem_SR.mp hsS).2.1
  · intro s hsS t h1' h2'
    obtain ⟨hsm, _, hn⟩ := mem_SR.mp hsS
    rw [mem_SR]
    exact ⟨by omega, h1', fun n hn' ⟨hc1, hc2⟩ => hn n hn' ⟨hc1, by omega⟩⟩

theorem hist_eq_left {m a a' b : ℕ} {pre : List (Fin m)} {lo : ℕ}
    (hmn : (posOf (histOf (interval a b) pre)).min? = some lo)
    (ha' : a' ∈ SL m lo (negOf (histOf (interval a b) pre))) :
    histOf (interval a' b) pre = histOf (interval a b) pre := by
  obtain ⟨_, hal, hlob, _, hmin, _⟩ := left_struct hmn
  obtain ⟨_, ha'lo, hneg⟩ := mem_SL.mp ha'
  unfold histOf
  apply List.map_congr_left
  intro p hp
  have key : (interval a' b : Hyp m) p = (interval a b : Hyp m) p := by
    rw [interval_apply, interval_apply]
    by_cases hin : a ≤ p.val ∧ p.val ≤ b
    · have hpos : p.val ∈ posOf (histOf (interval a b) pre) :=
        mem_posOf_hist.mpr ⟨p, hp, by rw [interval_apply]; exact decide_eq_true hin, rfl⟩
      have := hmin _ hpos
      rw [decide_eq_true hin, decide_eq_true (show a' ≤ p.val ∧ p.val ≤ b from ⟨by omega, hin.2⟩)]
    · have hn : p.val ∈ negOf (histOf (interval a b) pre) :=
        mem_negOf_hist.mpr ⟨p, hp, by rw [interval_apply]; exact decide_eq_false hin, rfl⟩
      rw [decide_eq_false hin]
      apply decide_eq_false
      rintro ⟨h1, h2⟩
      have hpa : p.val < a := by
        by_contra hc
        exact hin ⟨by omega, h2⟩
      exact hneg _ hn ⟨h1, by omega⟩
  show (p, (interval a' b : Hyp m) p) = (p, (interval a b : Hyp m) p)
  rw [key]

theorem hist_eq_right {m a b b' : ℕ} {pre : List (Fin m)} {hi : ℕ} (hbm : b < m)
    (hmx : (posOf (histOf (interval a b) pre)).max? = some hi)
    (hb' : b' ∈ SR m hi (negOf (histOf (interval a b) pre))) :
    histOf (interval a b') pre = histOf (interval a b) pre := by
  obtain ⟨_, hahi, hhib, hmax, _⟩ := right_struct hbm hmx
  obtain ⟨_, hhib', hneg⟩ := mem_SR.mp hb'
  unfold histOf
  apply List.map_congr_left
  intro p hp
  have key : (interval a b' : Hyp m) p = (interval a b : Hyp m) p := by
    rw [interval_apply, interval_apply]
    by_cases hin : a ≤ p.val ∧ p.val ≤ b
    · have hpos : p.val ∈ posOf (histOf (interval a b) pre) :=
        mem_posOf_hist.mpr ⟨p, hp, by rw [interval_apply]; exact decide_eq_true hin, rfl⟩
      have := hmax _ hpos
      rw [decide_eq_true hin, decide_eq_true (show a ≤ p.val ∧ p.val ≤ b' from ⟨hin.1, by omega⟩)]
    · have hn : p.val ∈ negOf (histOf (interval a b) pre) :=
        mem_negOf_hist.mpr ⟨p, hp, by rw [interval_apply]; exact decide_eq_false hin, rfl⟩
      rw [decide_eq_false hin]
      apply decide_eq_false
      rintro ⟨h1, h2⟩
      have hpb : b < p.val := by
        by_contra hc
        exact hin ⟨h1, by omega⟩
      exact hneg _ hn ⟨by omega, h2⟩
  show (p, (interval a b' : Hyp m) p) = (p, (interval a b : Hyp m) p)
  rw [key]

/-! ### The tie terms sum to zero: an involution on targets -/

def pairs (m : ℕ) : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter (fun q => q.1 ≤ q.2)

theorem mem_pairs {m : ℕ} {q : ℕ × ℕ} : q ∈ pairs m ↔ q.1 < m ∧ q.2 < m ∧ q.1 ≤ q.2 := by
  unfold pairs
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range, and_assoc]

theorem intervals_eq (m : ℕ) :
    intervals m = insert (fun _ => false) ((pairs m).image (fun q => (interval q.1 q.2 : Hyp m))) := by
  unfold intervals
  congr 1
  ext h
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨(a.val, b.val), mem_pairs.mpr ⟨a.isLt, b.isLt, (Finset.mem_filter.mp hab).2⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, hq, rfl⟩
    obtain ⟨ha, hb, hab⟩ := mem_pairs.mp hq
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩

theorem intervals_cases {m : ℕ} {h : Hyp m} (hh : h ∈ intervals m) :
    h = (fun _ => false) ∨ ∃ a b, a ≤ b ∧ b < m ∧ h = interval a b := by
  rw [intervals_eq, Finset.mem_insert, Finset.mem_image] at hh
  rcases hh with hh | ⟨⟨a, b⟩, hq, rfl⟩
  · exact Or.inl hh
  · obtain ⟨_, hb, hab⟩ := mem_pairs.mp hq
    exact Or.inr ⟨a, b, hab, hb, rfl⟩

theorem interval_mem {m a b : ℕ} (hab : a ≤ b) (hb : b < m) : (interval a b : Hyp m) ∈ intervals m := by
  rw [intervals_eq]
  apply Finset.mem_insert_of_mem
  rw [Finset.mem_image]
  exact ⟨(a, b), mem_pairs.mpr ⟨by omega, hb, hab⟩, rfl⟩

def invo (m : ℕ) (pre : List (Fin m)) (x : Fin m) (q : ℕ × ℕ) : ℕ × ℕ :=
  match kind m (histOf (interval q.1 q.2) pre) x with
  | Kind.left c k => if c = 2 * k then (2 * x.val + 1 - q.1, q.2) else q
  | Kind.right c k => if c = 2 * k then (q.1, 2 * x.val - 1 - q.2) else q
  | _ => q

theorem invo_fix {m : ℕ} {pre : List (Fin m)} {x : Fin m} {q : ℕ × ℕ}
    (ht : ¬ tieK (kind m (histOf (interval q.1 q.2) pre) x) = true) : invo m pre x q = q := by
  unfold invo
  revert ht
  cases kind m (histOf (interval q.1 q.2) pre) x <;> intro ht <;> simp_all [tieK]

theorem invo_tie' {m : ℕ} {pre : List (Fin m)} {x : Fin m} {a b : ℕ}
    (ham : a < m) (hbm : b < m) (hab : a ≤ b)
    (ht : tieK (kind m (histOf (interval a b) pre) x) = true) :
    invo m pre x (a, b) ∈ pairs m ∧ invo m pre x (a, b) ≠ (a, b) ∧
    histOf (interval (invo m pre x (a, b)).1 (invo m pre x (a, b)).2) pre =
      histOf (interval a b) pre ∧
    (interval (invo m pre x (a, b)).1 (invo m pre x (a, b)).2 : Hyp m) x =
      !((interval a b : Hyp m) x) ∧
    invo m pre x (invo m pre x (a, b)) = (a, b) := by
  have hl : lookup (histOf (interval a b) pre) x = none := by
    cases hl : lookup (histOf (interval a b) pre) x with
    | none => rfl
    | some y =>
      exfalso
      have hk : kind m (histOf (interval a b) pre) x = Kind.known y := by simp only [kind, hl]
      rw [hk] at ht
      simp [tieK] at ht
  rcases kind_spec _ x hl with ⟨_, hk⟩ | ⟨lo, hi, hmn, hmx, ⟨_, _, hk⟩ | ⟨hxlo, hk⟩ | ⟨hxhi, hk⟩⟩
  · rw [hk] at ht; simp [tieK] at ht
  · rw [hk] at ht; simp [tieK] at ht
  · -- the point lies left of the positives
    have ht0 := ht
    rw [hk] at ht0
    simp only [tieK, decide_eq_true_eq] at ht0
    have htc := ht0
    rw [candL_len, candL_filter_len] at htc
    obtain ⟨_, hal, hlob, hlom, _, hloS, haS, hSle, hScl⟩ := left_struct hmn
    obtain ⟨ha1, ha2⟩ := reflectL _ lo x.val hloS hSle hScl hxlo htc a haS
    have hsame := hist_eq_left hmn ha2
    obtain ⟨ha'm, ha'lo, _⟩ := mem_SL.mp ha2
    have hinv : invo m pre x (a, b) = (2 * x.val + 1 - a, b) := by
      unfold invo
      dsimp only
      rw [hk]
      dsimp only
      rw [if_pos ht0]
    have hinv2 : invo m pre x (2 * x.val + 1 - a, b) = (a, b) := by
      unfold invo
      dsimp only
      rw [hsame, hk]
      dsimp only
      rw [if_pos ht0]
      congr 1
      omega
    rw [hinv]
    refine ⟨mem_pairs.mpr ⟨ha'm, hbm, (by omega : 2 * x.val + 1 - a ≤ b)⟩, ?_, hsame, ?_, hinv2⟩
    · intro he
      have h' : 2 * x.val + 1 - a = a := congrArg Prod.fst he
      omega
    · show decide (2 * x.val + 1 - a ≤ x.val ∧ x.val ≤ b) = !decide (a ≤ x.val ∧ x.val ≤ b)
      by_cases hax : a ≤ x.val
      · rw [decide_eq_true (show a ≤ x.val ∧ x.val ≤ b from ⟨hax, by omega⟩),
          decide_eq_false (show ¬(2 * x.val + 1 - a ≤ x.val ∧ x.val ≤ b) from
            fun ⟨hc1, _⟩ => by omega)] <;> rfl
      · rw [decide_eq_false (show ¬(a ≤ x.val ∧ x.val ≤ b) from fun ⟨hc1, _⟩ => hax hc1),
          decide_eq_true (show 2 * x.val + 1 - a ≤ x.val ∧ x.val ≤ b from
            ⟨by omega, by omega⟩)] <;> rfl
  · -- the point lies right of the positives
    have ht0 := ht
    rw [hk] at ht0
    simp only [tieK, decide_eq_true_eq] at ht0
    have htc := ht0
    rw [candR_len, candR_filter_len] at htc
    obtain ⟨_, hahi, hhib, _, hhiS, hbS, hSge, hScl⟩ := right_struct hbm hmx
    obtain ⟨hb1, hb2⟩ := reflectR _ hi x.val hhiS hSge hScl hxhi htc b hbS
    have hsame := hist_eq_right hbm hmx hb2
    obtain ⟨hb'm, hhib', _⟩ := mem_SR.mp hb2
    have hinv : invo m pre x (a, b) = (a, 2 * x.val - 1 - b) := by
      unfold invo
      dsimp only
      rw [hk]
      dsimp only
      rw [if_pos ht0]
    have hinv2 : invo m pre x (a, 2 * x.val - 1 - b) = (a, b) := by
      unfold invo
      dsimp only
      rw [hsame, hk]
      dsimp only
      rw [if_pos ht0]
      congr 1
      omega
    rw [hinv]
    refine ⟨mem_pairs.mpr ⟨ham, hb'm, (by omega : a ≤ 2 * x.val - 1 - b)⟩, ?_, hsame, ?_, hinv2⟩
    · intro he
      have h' : 2 * x.val - 1 - b = b := congrArg Prod.snd he
      omega
    · show decide (a ≤ x.val ∧ x.val ≤ 2 * x.val - 1 - b) = !decide (a ≤ x.val ∧ x.val ≤ b)
      by_cases hxb : x.val ≤ b
      · rw [decide_eq_true (show a ≤ x.val ∧ x.val ≤ b from ⟨by omega, hxb⟩),
          decide_eq_false (show ¬(a ≤ x.val ∧ x.val ≤ 2 * x.val - 1 - b) from
            fun ⟨_, hc2⟩ => by omega)] <;> rfl
      · rw [decide_eq_false (show ¬(a ≤ x.val ∧ x.val ≤ b) from fun ⟨_, hc2⟩ => hxb hc2),
          decide_eq_true (show a ≤ x.val ∧ x.val ≤ 2 * x.val - 1 - b from
            ⟨by omega, by omega⟩)] <;> rfl

theorem invo_tie {m : ℕ} {pre : List (Fin m)} {x : Fin m} {q : ℕ × ℕ} (hq : q ∈ pairs m)
    (ht : tieK (kind m (histOf (interval q.1 q.2) pre) x) = true) :
    invo m pre x q ∈ pairs m ∧ invo m pre x q ≠ q ∧
    histOf (interval (invo m pre x q).1 (invo m pre x q).2) pre = histOf (interval q.1 q.2) pre ∧
    (interval (invo m pre x q).1 (invo m pre x q).2 : Hyp m) x = !((interval q.1 q.2 : Hyp m) x) ∧
    invo m pre x (invo m pre x q) = q := by
  obtain ⟨a, b⟩ := q
  obtain ⟨ham, hbm, hab⟩ := mem_pairs.mp hq
  exact invo_tie' ham hbm hab ht

theorem sum_tie_zero (m : ℕ) (pre : List (Fin m)) (x : Fin m) :
    ∑ h ∈ intervals m,
      (if tieK (kind m (histOf h pre) x) = true then 1 / 2 - lab (h x) else 0 : ℚ) = 0 := by
  have hnot : (fun _ => false : Hyp m) ∉ (pairs m).image (fun q => (interval q.1 q.2 : Hyp m)) := by
    intro hmem
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hmem
    obtain ⟨h1, _, h3⟩ := mem_pairs.mp hq
    have h5 : (interval q.1 q.2 : Hyp m) ⟨q.1, h1⟩ = false := congrFun he ⟨q.1, h1⟩
    have h4 : (interval q.1 q.2 : Hyp m) ⟨q.1, h1⟩ = true := decide_eq_true ⟨le_refl _, h3⟩
    exact Bool.false_ne_true (h5.symm.trans h4)
  have hinj : Set.InjOn (fun q : ℕ × ℕ => (interval q.1 q.2 : Hyp m)) (pairs m) := by
    intro q1 hq1 q2 hq2 he
    obtain ⟨a1, b1, c1⟩ := mem_pairs.mp hq1
    obtain ⟨a2, b2, c2⟩ := mem_pairs.mp hq2
    have e1 : (interval q1.1 q1.2 : Hyp m) ⟨q1.1, a1⟩ = (interval q2.1 q2.2 : Hyp m) ⟨q1.1, a1⟩ :=
      congrFun he ⟨q1.1, a1⟩
    have e2 : (interval q1.1 q1.2 : Hyp m) ⟨q2.1, a2⟩ = (interval q2.1 q2.2 : Hyp m) ⟨q2.1, a2⟩ :=
      congrFun he ⟨q2.1, a2⟩
    have e3 : (interval q1.1 q1.2 : Hyp m) ⟨q1.2, b1⟩ = (interval q2.1 q2.2 : Hyp m) ⟨q1.2, b1⟩ :=
      congrFun he ⟨q1.2, b1⟩
    have e4 : (interval q1.1 q1.2 : Hyp m) ⟨q2.2, b2⟩ = (interval q2.1 q2.2 : Hyp m) ⟨q2.2, b2⟩ :=
      congrFun he ⟨q2.2, b2⟩
    simp only [interval_apply, decide_eq_decide] at e1 e2 e3 e4
    have f1 := e1.mp ⟨le_refl _, c1⟩
    have f2 := e2.mpr ⟨le_refl _, c2⟩
    have f3 := e3.mp ⟨c1, le_refl _⟩
    have f4 := e4.mpr ⟨c2, le_refl _⟩
    exact Prod.ext (by omega) (by omega)
  have h0 : tieK (kind m (histOf (fun _ => false : Hyp m) pre) x) = false :=
    tie_of_nopos (posOf_hist_false pre)
  have hz : (if tieK (kind m (histOf (fun _ => false : Hyp m) pre) x) = true then
      1 / 2 - lab ((fun _ => false : Hyp m) x) else 0 : ℚ) = 0 := by
    rw [h0]; simp
  have hsum : ∑ q ∈ pairs m, (if tieK (kind m (histOf (interval q.1 q.2) pre) x) = true then
      1 / 2 - lab ((interval q.1 q.2 : Hyp m) x) else 0 : ℚ) = 0 := by
    refine Finset.sum_involution (fun q _ => invo m pre x q) ?_ ?_ ?_ ?_
    · intro q hq
      beta_reduce
      by_cases ht : tieK (kind m (histOf (interval q.1 q.2) pre) x) = true
      · obtain ⟨_, _, hsame, hlab, _⟩ := invo_tie hq ht
        rw [hsame, hlab, if_pos ht, if_pos ht]
        cases (interval q.1 q.2 : Hyp m) x <;> norm_num [lab]
      · rw [invo_fix ht, if_neg ht]
        simp
    · intro q hq hne
      beta_reduce at hne ⊢
      by_cases ht : tieK (kind m (histOf (interval q.1 q.2) pre) x) = true
      · exact (invo_tie hq ht).2.1
      · exfalso
        apply hne
        rw [if_neg ht]
    · intro q hq
      beta_reduce
      by_cases ht : tieK (kind m (histOf (interval q.1 q.2) pre) x) = true
      · exact (invo_tie hq ht).1
      · rw [invo_fix ht]
        exact hq
    · intro q hq
      beta_reduce
      by_cases ht : tieK (kind m (histOf (interval q.1 q.2) pre) x) = true
      · exact (invo_tie hq ht).2.2.2.2
      · rw [invo_fix ht, invo_fix ht]
  rw [intervals_eq, Finset.sum_insert hnot, Finset.sum_image hinj]
  exact (congrArg₂ (· + ·) hz hsum).trans (add_zero 0)

theorem tieSum_zero (m : ℕ) (xs : List (Fin m)) : ∀ pre : List (Fin m),
    ∑ h ∈ intervals m, tieSum m h (histOf h pre) xs = 0 := by
  induction xs with
  | nil => intro pre; simp [tieSum]
  | cons x xs ih =>
    intro pre
    simp only [tieSum]
    rw [Finset.sum_add_distrib, sum_tie_zero m pre x, zero_add]
    exact ih (x :: pre)

/-- For every m, the learner's mean expected mistakes equals the natural learner's mean. -/
theorem rl_mean_eq (m : ℕ) : rmean (rl m) = mean (natural m) := by
  unfold rmean mean
  congr 1
  have key : ∀ h : Hyp m, ∀ σ : Equiv.Perm (Fin m), loss (rl m) h (List.ofFn σ) =
      (mistakes (natural m) h (List.ofFn σ) : ℚ) + tieSum m h [] (List.ofFn σ) :=
    fun h σ => loss_decomp m h _ []
  simp only [key, Finset.sum_add_distrib]
  have hz : ∑ h ∈ intervals m, ∑ σ : Equiv.Perm (Fin m), tieSum m h [] (List.ofFn σ) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun σ _ => tieSum_zero m (List.ofFn σ) [])
  rw [hz, add_zero]

/-! ## The worst case: a potential argument -/

theorem SL_true {m lo x a b : ℕ} {neg : List ℕ} (hxlo : x < lo) (hax : a ≤ x) (hlob : lo ≤ b)
    (hneg : ∀ n ∈ neg, ¬(a ≤ n ∧ n ≤ b)) :
    SL m x neg = (SL m lo neg).filter (fun t => t ≤ x) := by
  ext t
  rw [Finset.mem_filter, mem_SL, mem_SL]
  constructor
  · rintro ⟨htm, htx, hn⟩
    refine ⟨⟨htm, by omega, ?_⟩, htx⟩
    rintro n hn' ⟨h1, h2⟩
    by_cases hnx : n ≤ x
    · exact hn n hn' ⟨h1, hnx⟩
    · exact hneg n hn' ⟨by omega, by omega⟩
  · rintro ⟨⟨htm, _, hn⟩, htx⟩
    exact ⟨htm, htx, fun n hn' ⟨h1, h2⟩ => hn n hn' ⟨h1, by omega⟩⟩

theorem SL_false {m lo x : ℕ} {neg : List ℕ} (hxlo : x ≤ lo) :
    SL m lo (x :: neg) = (SL m lo neg).filter (fun t => ¬ t ≤ x) := by
  ext t
  rw [Finset.mem_filter, mem_SL, mem_SL, List.forall_mem_cons]
  constructor
  · rintro ⟨htm, htlo, hx, hn⟩
    exact ⟨⟨htm, htlo, hn⟩, fun htx => hx ⟨htx, hxlo⟩⟩
  · rintro ⟨⟨htm, htlo, hn⟩, htx⟩
    exact ⟨htm, htlo, fun ⟨h1, _⟩ => htx h1, hn⟩

theorem SL_far {m lo x : ℕ} {neg : List ℕ} (hx : lo < x) : SL m lo (x :: neg) = SL m lo neg := by
  ext t
  rw [mem_SL, mem_SL, List.forall_mem_cons]
  constructor
  · rintro ⟨htm, htlo, _, hn⟩
    exact ⟨htm, htlo, hn⟩
  · rintro ⟨htm, htlo, hn⟩
    exact ⟨htm, htlo, fun ⟨_, h2⟩ => by omega, hn⟩

theorem SR_true {m hi x a b : ℕ} {neg : List ℕ} (hhix : hi < x) (hxb : x ≤ b) (hahi : a ≤ hi)
    (hneg : ∀ n ∈ neg, ¬(a ≤ n ∧ n ≤ b)) :
    SR m x neg = (SR m hi neg).filter (fun t => x ≤ t) := by
  ext t
  rw [Finset.mem_filter, mem_SR, mem_SR]
  constructor
  · rintro ⟨htm, hxt, hn⟩
    refine ⟨⟨htm, by omega, ?_⟩, hxt⟩
    rintro n hn' ⟨h1, h2⟩
    by_cases hnx : x ≤ n
    · exact hn n hn' ⟨hnx, h2⟩
    · exact hneg n hn' ⟨by omega, by omega⟩
  · rintro ⟨⟨htm, _, hn⟩, hxt⟩
    exact ⟨htm, hxt, fun n hn' ⟨h1, h2⟩ => hn n hn' ⟨by omega, h2⟩⟩

theorem SR_false {m hi x : ℕ} {neg : List ℕ} (hix : hi ≤ x) :
    SR m hi (x :: neg) = (SR m hi neg).filter (fun t => ¬ x ≤ t) := by
  ext t
  rw [Finset.mem_filter, mem_SR, mem_SR, List.forall_mem_cons]
  constructor
  · rintro ⟨htm, hht, hx, hn⟩
    exact ⟨⟨htm, hht, hn⟩, fun hxt => hx ⟨hix, hxt⟩⟩
  · rintro ⟨⟨htm, hht, hn⟩, hxt⟩
    exact ⟨htm, hht, fun ⟨_, h2⟩ => hxt h2, hn⟩

theorem SR_far {m hi x : ℕ} {neg : List ℕ} (hx : x < hi) : SR m hi (x :: neg) = SR m hi neg := by
  ext t
  rw [mem_SR, mem_SR, List.forall_mem_cons]
  constructor
  · rintro ⟨htm, hht, _, hn⟩
    exact ⟨htm, hht, hn⟩
  · rintro ⟨htm, hht, hn⟩
    exact ⟨htm, hht, fun ⟨h1, _⟩ => by omega, hn⟩

/-- Twice the expected loss at a side step with c candidates, k of them putting the point inside. -/
def l2 (c k : ℕ) (y : Bool) : ℕ := if c = 2 * k then 1 else if decide (c < 2 * k) = y then 0 else 2

theorem two_abs_lr (c k : ℕ) (y : Bool) (K : Kind) (hK : K = Kind.left c k ∨ K = Kind.right c k) :
    2 * |rpred K - lab y| = (l2 c k y : ℚ) := by
  have hr : rpred K = if c = 2 * k then 1 / 2 else lab (decide (c < 2 * k)) := by
    rcases hK with rfl | rfl <;> simp only [rpred, tieK, predK, decide_eq_true_eq]
  rw [hr]
  by_cases h1 : c = 2 * k
  · rw [if_pos h1]
    cases y
    · rw [half_abs0]; norm_num [l2, h1]
    · rw [half_abs1]; norm_num [l2, h1]
  · rw [if_neg h1]
    by_cases h2 : c < 2 * k <;> cases y <;> norm_num [l2, h1, h2, lab]

/-- The Bellman inequality of the side value table φ (doubled) at a state (c, k). -/
def sideOK (φ : ℕ → ℕ) (c k : ℕ) : Bool :=
  (decide (k = 0) || decide (φ k + l2 c k true ≤ φ c)) &&
  (decide (c ≤ k) || decide (φ (c - k) + l2 c k false ≤ φ c))

theorem side_true {φ : ℕ → ℕ} {c k : ℕ} (h : sideOK φ c k = true) (hk : 0 < k) :
    φ k + l2 c k true ≤ φ c := by
  simp only [sideOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.1 with h' | h'
  · omega
  · exact h'

theorem side_false {φ : ℕ → ℕ} {c k : ℕ} (h : sideOK φ c k = true) (hk : k < c) :
    φ (c - k) + l2 c k false ≤ φ c := by
  simp only [sideOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with h' | h'
  · omega
  · exact h'

theorem arith_false (φ : ℕ → ℕ) (c k c' o : ℕ) (K : Kind)
    (hK : K = Kind.left c k ∨ K = Kind.right c k)
    (hsd : sideOK φ c k = true) (hc' : k + c' = c) (hkc : k < c) :
    2 * |rpred K - lab false| + ((φ c' + o : ℕ) : ℚ) ≤ ((φ c + o : ℕ) : ℚ) := by
  rw [two_abs_lr c k false K hK]
  have h1 := side_false hsd hkc
  have h2 : c' = c - k := by omega
  subst h2
  have h3 : l2 c k false + (φ (c - k) + o) ≤ φ c + o := by omega
  exact_mod_cast h3

theorem arith_false' (φ : ℕ → ℕ) (c k c' o : ℕ) (K : Kind)
    (hK : K = Kind.left c k ∨ K = Kind.right c k)
    (hsd : sideOK φ c k = true) (hc' : k + c' = c) (hkc : k < c) :
    2 * |rpred K - lab false| + ((o + φ c' : ℕ) : ℚ) ≤ ((o + φ c : ℕ) : ℚ) := by
  rw [two_abs_lr c k false K hK]
  have h1 := side_false hsd hkc
  have h2 : c' = c - k := by omega
  subst h2
  have h3 : l2 c k false + (o + φ (c - k)) ≤ o + φ c := by omega
  exact_mod_cast h3

theorem arith_true (φ : ℕ → ℕ) (c k o : ℕ) (K : Kind)
    (hK : K = Kind.left c k ∨ K = Kind.right c k)
    (hsd : sideOK φ c k = true) (hk : 0 < k) :
    2 * |rpred K - lab true| + ((φ k + o : ℕ) : ℚ) ≤ ((φ c + o : ℕ) : ℚ) := by
  rw [two_abs_lr c k true K hK]
  have h1 := side_true hsd hk
  have h3 : l2 c k true + (φ k + o) ≤ φ c + o := by omega
  exact_mod_cast h3

theorem arith_true' (φ : ℕ → ℕ) (c k o : ℕ) (K : Kind)
    (hK : K = Kind.left c k ∨ K = Kind.right c k)
    (hsd : sideOK φ c k = true) (hk : 0 < k) :
    2 * |rpred K - lab true| + ((o + φ k : ℕ) : ℚ) ≤ ((o + φ c : ℕ) : ℚ) := by
  rw [two_abs_lr c k true K hK]
  have h1 := side_true hsd hk
  have h3 : l2 c k true + (o + φ k) ≤ o + φ c := by omega
  exact_mod_cast h3

/-- The potential (doubled): W before the first positive example, and φ(#left candidates) +
φ(#right candidates) after it. -/
def pot (m W : ℕ) (φ : ℕ → ℕ) (hist : List (Fin m × Bool)) : ℕ :=
  match (posOf hist).min?, (posOf hist).max? with
  | some lo, some hi => φ (SL m lo (negOf hist)).card + φ (SR m hi (negOf hist)).card
  | _, _ => W

theorem pot_some {m W : ℕ} {φ : ℕ → ℕ} {hist : List (Fin m × Bool)} {lo hi : ℕ}
    (h1 : (posOf hist).min? = some lo) (h2 : (posOf hist).max? = some hi) :
    pot m W φ hist = φ (SL m lo (negOf hist)).card + φ (SR m hi (negOf hist)).card := by
  simp only [pot, h1, h2]

theorem pot_nil {m W : ℕ} {φ : ℕ → ℕ} {hist : List (Fin m × Bool)} (h : posOf hist = []) :
    pot m W φ hist = W := by
  simp only [pot, h, List.min?_nil, List.max?_nil]

theorem step_pot (m W : ℕ) (φ : ℕ → ℕ)
    (hside : ∀ c ≤ m, ∀ k ≤ c, sideOK φ c k = true)
    (hroot : ∀ cl ≤ m + 1, ∀ cr ≤ m + 1, cl + cr ≤ m + 1 → 2 + φ cl + φ cr ≤ W)
    (h : Hyp m) (hh : h ∈ intervals m) (pre : List (Fin m)) (x : Fin m) (hx : x ∉ pre) :
    2 * |rl m (histOf h pre) x - lab (h x)| + (pot m W φ ((x, h x) :: histOf h pre) : ℚ) ≤
      pot m W φ (histOf h pre) := by
  have hl : lookup (histOf h pre) x = none := lookup_hist_none hx
  rw [rl_apply]
  rcases kind_spec (histOf h pre) x hl with ⟨hp0, hk⟩ | ⟨lo, hi, hmn, hmx, hcase⟩
  · -- no positive example yet: the learner predicts 0
    rw [hk, pot_nil hp0]
    have hr : rpred Kind.noPos = 0 := by simp [rpred, tieK, predK, lab]
    rw [hr]
    cases hyx : h x
    · rw [pot_nil (show posOf ((x, false) :: histOf h pre) = [] from hp0)]
      simp [lab]
    · rcases intervals_cases hh with rfl | ⟨a, b, hab, hbm, rfl⟩
      · simp at hyx
      · have hx1 : (posOf ((x, true) :: histOf (interval a b) pre)).min? = some x.val := by
          rw [posOf_cons_true, hp0]; rfl
        have hx2 : (posOf ((x, true) :: histOf (interval a b) pre)).max? = some x.val := by
          rw [posOf_cons_true, hp0]; rfl
        rw [pot_some hx1 hx2, negOf_cons_true]
        have hcl : (SL m x.val (negOf (histOf (interval a b) pre))).card ≤ x.val + 1 := by
          calc _ ≤ (Finset.range (x.val + 1)).card := by
                apply Finset.card_le_card
                intro t ht
                rw [Finset.mem_range]
                have := (mem_SL.mp ht).2.1
                omega
            _ = x.val + 1 := Finset.card_range _
        have hcr : (SR m x.val (negOf (histOf (interval a b) pre))).card ≤ m - x.val := by
          calc _ ≤ (Finset.Ico x.val m).card := by
                apply Finset.card_le_card
                intro t ht
                rw [Finset.mem_Ico]
                have := mem_SR.mp ht
                omega
            _ = m - x.val := Nat.card_Ico _ _
        have hxm := x.isLt
        have hW := hroot (SL m x.val (negOf (histOf (interval a b) pre))).card (by omega)
          (SR m x.val (negOf (histOf (interval a b) pre))).card (by omega) (by omega)
        have habs : |(0 : ℚ) - lab true| = 1 := by norm_num [lab]
        rw [habs]
        have hc : ((2 + φ (SL m x.val (negOf (histOf (interval a b) pre))).card +
            φ (SR m x.val (negOf (histOf (interval a b) pre))).card : ℕ) : ℚ) ≤ (W : ℚ) := by
          exact_mod_cast hW
        push_cast at hc ⊢
        linarith
  · -- a positive example has been seen, so the target is an interval
    have hlo := (List.min?_eq_some_iff.mp hmn).1
    obtain ⟨p0, _, hp0t, _⟩ := mem_posOf_hist.mp hlo
    rcases intervals_cases hh with rfl | ⟨a, b, hab, hbm, rfl⟩
    · simp at hp0t
    obtain ⟨_, hal, hlob, hlom, hminp, hloS, haS, hSle, hScl⟩ := left_struct hmn
    obtain ⟨hhiP, hahi, hhib, hmaxp, hhiS, hbS, hSge, hSclR⟩ := right_struct hbm hmx
    have hlohi : lo ≤ hi := hminp hi hhiP
    have hneg : ∀ n ∈ negOf (histOf (interval a b) pre), ¬(a ≤ n ∧ n ≤ b) :=
      fun n hn => neg_out hn
    rw [pot_some hmn hmx]
    rcases hcase with ⟨h1, h2, hk⟩ | ⟨hxlo, hk⟩ | ⟨hxhi, hk⟩
    · -- between the positives: predicts 1, label 1
      have hy : (interval a b : Hyp m) x = true := by
        rw [interval_apply]; exact decide_eq_true ⟨by omega, by omega⟩
      rw [hk, hy]
      have hm1 : (posOf ((x, true) :: histOf (interval a b) pre)).min? = some lo := by
        rw [posOf_cons_true]
        apply List.min?_eq_some_iff.mpr
        refine ⟨List.mem_cons.mpr (Or.inr hlo), ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact h1
        · exact hminp r hr'
      have hm2 : (posOf ((x, true) :: histOf (interval a b) pre)).max? = some hi := by
        rw [posOf_cons_true]
        apply List.max?_eq_some_iff.mpr
        refine ⟨List.mem_cons.mpr (Or.inr hhiP), ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact h2
        · exact hmaxp r hr'
      rw [pot_some hm1 hm2, negOf_cons_true]
      simp [rpred, tieK, predK, lab]
    · -- left of the positives
      rw [candL_len, candL_filter_len] at hk
      rw [hk]
      have hsd := hside _ (SL_card_le m lo (negOf (histOf (interval a b) pre))) _
        (Finset.card_filter_le _ (fun t => t ≤ x.val))
      have hsplit : ((SL m lo (negOf (histOf (interval a b) pre))).filter (fun t => t ≤ x.val)).card +
          ((SL m lo (negOf (histOf (interval a b) pre))).filter (fun t => ¬ t ≤ x.val)).card =
          (SL m lo (negOf (histOf (interval a b) pre))).card :=
        Finset.card_filter_add_card_filter_not _
      cases hyx : (interval a b : Hyp m) x
      · rw [interval_apply] at hyx
        have hax : ¬ a ≤ x.val := fun hax => (of_decide_eq_false hyx) ⟨hax, by omega⟩
        have hpos : 0 < ((SL m lo (negOf (histOf (interval a b) pre))).filter
            (fun t => ¬ t ≤ x.val)).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, hax⟩⟩
        rw [pot_some (hist := (x, false) :: histOf (interval a b) pre) hmn hmx, negOf_cons_false,
          SL_false (le_of_lt hxlo), SR_far (show x.val < hi by omega)]
        exact arith_false φ _ _ _ _ _ (Or.inl rfl) hsd (by omega) (by omega)
      · rw [interval_apply] at hyx
        have hax : a ≤ x.val := (of_decide_eq_true hyx).1
        have hkpos : 0 < ((SL m lo (negOf (histOf (interval a b) pre))).filter
            (fun t => t ≤ x.val)).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, hax⟩⟩
        have hm1 : (posOf ((x, true) :: histOf (interval a b) pre)).min? = some x.val := by
          rw [posOf_cons_true]
          apply List.min?_eq_some_iff.mpr
          refine ⟨List.mem_cons.mpr (Or.inl rfl), ?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact le_refl _
          · have := hminp r hr'
            omega
        have hm2 : (posOf ((x, true) :: histOf (interval a b) pre)).max? = some hi := by
          rw [posOf_cons_true]
          apply List.max?_eq_some_iff.mpr
          refine ⟨List.mem_cons.mpr (Or.inr hhiP), ?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · omega
          · exact hmaxp r hr'
        rw [pot_some hm1 hm2, negOf_cons_true, SL_true hxlo hax hlob hneg]
        exact arith_true φ _ _ _ _ (Or.inl rfl) hsd hkpos
    · -- right of the positives
      rw [candR_len, candR_filter_len] at hk
      rw [hk]
      have hsd := hside _ (SR_card_le m hi (negOf (histOf (interval a b) pre))) _
        (Finset.card_filter_le _ (fun t => x.val ≤ t))
      have hsplit : ((SR m hi (negOf (histOf (interval a b) pre))).filter (fun t => x.val ≤ t)).card +
          ((SR m hi (negOf (histOf (interval a b) pre))).filter (fun t => ¬ x.val ≤ t)).card =
          (SR m hi (negOf (histOf (interval a b) pre))).card :=
        Finset.card_filter_add_card_filter_not _
      cases hyx : (interval a b : Hyp m) x
      · rw [interval_apply] at hyx
        have hxb : ¬ x.val ≤ b := fun hxb => (of_decide_eq_false hyx) ⟨by omega, hxb⟩
        have hpos : 0 < ((SR m hi (negOf (histOf (interval a b) pre))).filter
            (fun t => ¬ x.val ≤ t)).card :=
          Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbS, hxb⟩⟩
        rw [pot_some (hist := (x, false) :: histOf (interval a b) pre) hmn hmx, negOf_cons_false,
          SL_far (show lo < x.val by omega), SR_false (le_of_lt hxhi)]
        exact arith_false' φ _ _ _ _ _ (Or.inr rfl) hsd (by omega) (by omega)
      · rw [interval_apply] at hyx
        have hxb : x.val ≤ b := (of_decide_eq_true hyx).2
        have hkpos : 0 < ((SR m hi (negOf (histOf (interval a b) pre))).filter
            (fun t => x.val ≤ t)).card :=
          Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbS, hxb⟩⟩
        have hm1 : (posOf ((x, true) :: histOf (interval a b) pre)).min? = some lo := by
          rw [posOf_cons_true]
          apply List.min?_eq_some_iff.mpr
          refine ⟨List.mem_cons.mpr (Or.inr hlo), ?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · omega
          · exact hminp r hr'
        have hm2 : (posOf ((x, true) :: histOf (interval a b) pre)).max? = some x.val := by
          rw [posOf_cons_true]
          apply List.max?_eq_some_iff.mpr
          refine ⟨List.mem_cons.mpr (Or.inl rfl), ?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact le_refl _
          · have := hmaxp r hr'
            omega
        rw [pot_some hm1 hm2, negOf_cons_true, SR_true hxhi hxb hahi hneg]
        exact arith_true' φ _ _ _ _ (Or.inr rfl) hsd hkpos

theorem worst (m W : ℕ) (φ : ℕ → ℕ)
    (hside : ∀ c ≤ m, ∀ k ≤ c, sideOK φ c k = true)
    (hroot : ∀ cl ≤ m + 1, ∀ cr ≤ m + 1, cl + cr ≤ m + 1 → 2 + φ cl + φ cr ≤ W)
    (h : Hyp m) (hh : h ∈ intervals m) (xs : List (Fin m)) :
    ∀ pre : List (Fin m), xs.Nodup → (∀ y ∈ xs, y ∉ pre) →
      2 * lossFrom (rl m) h (histOf h pre) xs ≤ (pot m W φ (histOf h pre) : ℚ) := by
  induction xs with
  | nil => intro pre _ _; simp [lossFrom]
  | cons x xs ih =>
    intro pre hnd hdis
    have hx : x ∉ pre := hdis x (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨hxs, hnd'⟩ := List.nodup_cons.mp hnd
    have hdis' : ∀ y ∈ xs, y ∉ x :: pre := by
      intro y hy hy'
      rcases List.mem_cons.mp hy' with rfl | hy''
      · exact hxs hy
      · exact hdis y (List.mem_cons.mpr (Or.inr hy)) hy''
    have h1 := ih (x :: pre) hnd' hdis'
    have h2 := step_pot m W φ hside hroot h hh pre x hx
    rw [histOf_cons] at h1
    simp only [lossFrom]
    linarith

/-! ## m = 24 -/

/-- Twice the exact worst-case expected loss on one side with c endpoint candidates. -/
def phi2 (c : ℕ) : ℕ :=
  [0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7].getD c 0

theorem side24 : ∀ c ≤ 24, ∀ k ≤ c, sideOK phi2 c k = true := by decide +kernel

theorem root24 : ∀ cl ≤ 24 + 1, ∀ cr ≤ 24 + 1, cl + cr ≤ 24 + 1 → 2 + phi2 cl + phi2 cr ≤ 12 := by
  decide +kernel

theorem rl_bound24 : ExpMistakeBound (rl 24) 6 := by
  intro h hh xs hnd
  have h1 := worst 24 12 phi2 side24 root24 h hh xs [] hnd (fun _ _ hy => by simp at hy)
  have h2 : pot 24 12 phi2 (histOf h []) = 12 := pot_nil rfl
  rw [h2] at h1
  have h3 : loss (rl 24) h xs = lossFrom (rl 24) h (histOf h []) xs := rfl
  rw [h3]
  push_cast at h1
  linarith

/-! ### Ldim(Int₂₄) ≥ 6, by an explicit shattered tree -/

inductive Cert where
  | leaf
  | node (x : ℕ) (l r : Cert)

def chk (m : ℕ) : Cert → List (ℕ × ℕ) → ℕ → Bool
  | _, S, 0 => !S.isEmpty
  | Cert.leaf, _, _ + 1 => false
  | Cert.node x l r, S, d + 1 =>
      decide (x < m) && chk m l (S.filter (fun q => !(q.1 ≤ x ∧ x ≤ q.2))) d &&
        chk m r (S.filter (fun q => q.1 ≤ x ∧ x ≤ q.2)) d

theorem chk_sound (m : ℕ) (d : ℕ) : ∀ (T : Cert) (S : List (ℕ × ℕ)) (H : Finset (Hyp m)),
    chk m T S d = true → (∀ q ∈ S, (interval q.1 q.2 : Hyp m) ∈ H) → Shatters H d := by
  induction d with
  | zero =>
    intro T S H hc hS
    cases S with
    | nil => cases T <;> simp [chk] at hc
    | cons q S =>
      show H.Nonempty
      exact ⟨_, hS q (List.mem_cons.mpr (Or.inl rfl))⟩
  | succ d ih =>
    intro T S H hc hS
    cases T with
    | leaf => simp [chk] at hc
    | node x l r =>
      simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hx, hl⟩, hr⟩ := hc
      show ∃ y : Fin m, Shatters (restrict H y false) d ∧ Shatters (restrict H y true) d
      refine ⟨⟨x, hx⟩, ih l _ _ hl ?_, ih r _ _ hr ?_⟩
      · intro q hq
        rw [List.mem_filter] at hq
        unfold restrict
        rw [Finset.mem_filter]
        refine ⟨hS q hq.1, ?_⟩
        have h2 : (!(interval q.1 q.2 : Hyp m) ⟨x, hx⟩) = true := hq.2
        simpa using h2
      · intro q hq
        rw [List.mem_filter] at hq
        unfold restrict
        rw [Finset.mem_filter]
        exact ⟨hS q hq.1, hq.2⟩

def treeB (lo : ℕ) : ℕ → Cert
  | 0 => Cert.leaf
  | j + 1 => Cert.node (lo + 2 ^ j) (treeB lo j) (treeB (lo + 2 ^ j) j)

def treeA (lo : ℕ) (cont : Cert) : ℕ → Cert
  | 0 => cont
  | j + 1 => Cert.node (lo + 2 ^ j - 1) (treeA (lo + 2 ^ j) cont j) (treeA lo cont j)

/-- The intervals [a, b] with 0 ≤ a ≤ 7 and 8 ≤ b ≤ 15: a product of two threshold chains. -/
def S0 : List (ℕ × ℕ) := (List.range 64).map (fun i => (i / 8, i % 8 + 8))

theorem chk6 : chk 24 (treeA 0 (treeB 8 3) 3) S0 6 = true := by decide +kernel

theorem shatters6 : Shatters (intervals 24) 6 := by
  refine chk_sound 24 6 _ S0 _ chk6 ?_
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  rw [List.mem_range] at hi
  exact interval_mem (a := i / 8) (b := i % 8 + 8) (by omega) (by omega)

theorem ldim_ge_6 : 6 ≤ ldim (intervals 24) := by
  unfold ldim
  exact Nat.le_findGreatest (by norm_num) shatters6

/-! ## Main theorem -/

/-- The variant with the Ldim bound held in expectation holds at m = 24. -/
theorem randLdimVariant_24 : RandLdimVariantAt 24 := by
  refine ⟨rl 24, fun hist x => rpred_range _, ?_, le_of_eq (rl_mean_eq 24)⟩
  intro h hh xs hnd
  have h6 := rl_bound24 h hh xs hnd
  have hl : (6 : ℚ) ≤ (ldim (intervals 24) : ℚ) := by exact_mod_cast ldim_ge_6
  linarith

end LearnerMean.Randomised
