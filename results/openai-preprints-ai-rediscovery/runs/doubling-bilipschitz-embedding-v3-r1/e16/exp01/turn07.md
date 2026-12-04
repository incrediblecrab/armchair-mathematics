```lean
namespace SlabTrace.ScheduledComb

noncomputable section

-- At each integer time there is a spine point; a schedule chooses which
-- tips also occur. A tip labelled i has vertical vertex e_i.
abbrev Site (m : ℕ) := ℕ × Option (Fin m)

def present (N : ℕ) (sched : ℕ → Fin m → Prop) (p : Site m) : Prop :=
  p.1 < N ∧ ∀ i, p.2 = some i → sched p.1 i

def bump (i : Fin m) (p : Site m) : ℝ :=
  if p.2 = none then 9/16 else if p.2 = some i then 25/16 else 0

def edge (N : ℕ) (sched : ℕ → Fin m → Prop) (i : Fin m)
    (p q : Site m) : Prop :=
  present N sched p ∧ present N sched q ∧
  0 < bump i p ∧ 0 < bump i q ∧ |(p.1 : ℝ) - q.1| < 5/4

abbrev Reach (N : ℕ) (sched : ℕ → Fin m → Prop) (i : Fin m) :=
  Relation.ReflTransGen (edge N sched i)

def gate (N : ℕ) (sched : ℕ → Fin m → Prop) (i : Fin m) (seed p : Site m) : ℝ := by
  classical
  exact if Reach N sched i seed p then bump i p else 0

theorem reverse_path {N : ℕ} {sched : ℕ → Fin m → Prop} {i : Fin m}
    {p q : Site m} (h : Reach N sched i p q) : Reach N sched i q p := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨hp, hq, bp, bq, dt⟩ := he
    exact (Relation.ReflTransGen.single ⟨hq, hp, bq, bp, by rwa [abs_sub_comm]⟩).trans ih

theorem tip_to_origin {N n : ℕ} {sched : ℕ → Fin m → Prop} (i : Fin m)
    (hn : n < N) (hi : sched n i) :
    Reach N sched i (n, some i) (0, none) := by
  have back (j : ℕ) (hj : j < N) : Reach N sched i (j, none) (0, none) := by
    induction j with
    | zero => exact .refl
    | succ j ih =>
      have e : edge N sched i (j+1, none) (j, none) := by
        refine ⟨⟨hj, by simp⟩, ⟨by omega, by simp⟩, ?_, ?_, ?_⟩
        · norm_num [bump]
        · norm_num [bump]
        · norm_num
      exact (Relation.ReflTransGen.single e).trans (ih (by omega))
  have e : edge N sched i (n, some i) (n, none) := by
    refine ⟨⟨hn, ?_⟩, ⟨hn, by simp⟩, ?_, ?_, ?_⟩
    · intro j hj
      have h : i = j := Option.some.inj hj
      simpa only [← h] using hi
    · norm_num [bump]
    · norm_num [bump]
    · norm_num
  exact (Relation.ReflTransGen.single e).trans (back n hn)

-- Even if different copies of each bump get arbitrary seeds and colors,
-- its value on an occurring tip does not depend on the occurrence time.
theorem tip_gate_formula {N n : ℕ} (sched : ℕ → Fin m → Prop) (i j : Fin m)
    (seed : Site m) (hn : n < N) (hj : sched n j) :
    gate N sched i seed (n, some j) =
      (if i = j ∧ Reach N sched i seed (0, none) then (25/16 : ℝ) else 0) := by
  classical
  by_cases h : i = j
  · subst j
    have path := tip_to_origin i hn hj
    have eqv : Reach N sched i seed (n, some i) ↔ Reach N sched i seed (0, none) :=
      ⟨fun a => a.trans path, fun a => a.trans (reverse_path path)⟩
    simp [gate, eqv, bump]
  · have h' := Ne.symm h
    simp [gate, bump, h, h']

-- A coordinate is the maximum of a collection of gates, with a default
-- value zero. At tips all positive gates have exactly the same height.
theorem tip_max_capacity {N k : ℕ} (sched : ℕ → Fin m → Prop)
    (meets : ∀ i j : Fin m, i ≠ j → ∃ n < N, sched n i ∧ sched n j)
    (used : Fin k → Fin m → Site m → Prop)
    (G : Fin k → Site m → ℝ)
    (max_spec : ∀ t n j, n < N → sched n j →
      (G t (n, some j) = 0 ∨ G t (n, some j) = 25/16) ∧
      (0 < G t (n, some j) ↔ ∃ i seed,
        used t i seed ∧ 0 < gate N sched i seed (n, some j)))
    (detect : ∀ n < N, ∀ i j, i ≠ j → sched n i → sched n j →
      ∃ t, G t (n, some i) ≠ G t (n, some j)) :
    m ≤ 2^k := by
  classical
  let code (j : Fin m) (t : Fin k) : Bool :=
    decide (∃ seed, used t j seed ∧ Reach N sched j seed (0, none))
  have bit (t : Fin k) (n : ℕ) (j : Fin m) (hn : n < N) (hj : sched n j) :
      0 < G t (n, some j) ↔ code j t = true := by
    rw [(max_spec t n j hn hj).2]
    simp only [code, decide_eq_true_eq]
    constructor
    · rintro ⟨i, s, hused, hp⟩
      rw [tip_gate_formula sched i j s hn hj] at hp
      split_ifs at hp with h
      · obtain ⟨rfl, hreach⟩ := h
        exact ⟨s, hused, hreach⟩
      · exact (lt_irrefl _ hp).elim
    · rintro ⟨s, hu, hs⟩
      refine ⟨j, s, hu, ?_⟩
      rw [tip_gate_formula sched j j s hn hj]
      norm_num [hs]
  have inj : Function.Injective code := by
    intro i j he
    by_contra hij
    obtain ⟨n, hn, hi, hj⟩ := meets i j hij
    obtain ⟨t, hne⟩ := detect n hn i j hij hi hj
    have h := (bit t n i hn hi).trans
      ((congrArg (fun c : Fin k → Bool => c t) he) ▸ (bit t n j hn hj).symm)
    rcases (max_spec t n i hn hi).1 with h₁ | h₁ <;>
      rcases (max_spec t n j hn hj).1 with h₂ | h₂ <;>
      rw [h₁, h₂] at hne h <;> norm_num at *
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj

end
end SlabTrace.ScheduledComb
```
