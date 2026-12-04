```lean
namespace SlabTrace.ScheduledComb

noncomputable section
open Classical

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
      simpa only [← Option.some.inj hj] using hi
    · norm_num [bump]
    · norm_num [bump]
    · norm_num
  exact (Relation.ReflTransGen.single e).trans (back n hn)

theorem tip_gate_pos {N n : ℕ} (sched : ℕ → Fin m → Prop) (i j : Fin m)
    (s : Site m) (hn : n < N) (hj : sched n j) :
    0 < gate N sched i s (n, some j) ↔
      i = j ∧ Reach N sched i s (0, none) := by
  classical
  by_cases h : i = j
  · subst j
    have path := tip_to_origin i hn hj
    have eqv : Reach N sched i s (n, some i) ↔ Reach N sched i s (0, none) :=
      ⟨fun a => a.trans path, fun a => a.trans (reverse_path path)⟩
    by_cases h0 : Reach N sched i s (0, none) <;> norm_num [gate, eqv, h0, bump]
  · simp [gate, bump, h, Ne.symm h]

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
    · rintro ⟨i, s, hu, hp⟩
      obtain ⟨rfl, hs⟩ := (tip_gate_pos sched i j s hn hj).mp hp
      exact ⟨s, hu, hs⟩
    · rintro ⟨s, hu, hs⟩
      exact ⟨j, s, hu, (tip_gate_pos sched j j s hn hj).mpr ⟨rfl, hs⟩⟩
  have inj : Function.Injective code := by
    intro i j he
    by_contra hij
    obtain ⟨n, hn, hi, hj⟩ := meets i j hij
    obtain ⟨t, hne⟩ := detect n hn i j hij hi hj
    have h := bit t n i hn hi
    rw [he, ← bit t n j hn hj] at h
    rcases (max_spec t n i hn hi).1 with h₁ | h₁ <;>
      rcases (max_spec t n j hn hj).1 with h₂ | h₂ <;>
      rw [h₁, h₂] at hne h <;> norm_num at *
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj

-- Enumerate pairs in m*m time slots, with at most two tips at each slot.
def schedPair (m n : ℕ) (i : Fin m) : Prop := i.val = n / m ∨ i.val = n % m

theorem schedule_meets (i j : Fin m) :
    ∃ n < m*m, schedPair m n i ∧ schedPair m n j := by
  let n := i.val*m + j.val
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have q : n / m = i.val := by
    dsimp [n]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have remn : n % m = j.val := by
    dsimp [n]
    simp [Nat.add_mod, Nat.mod_eq_of_lt j.isLt]
  refine ⟨n, ?_, Or.inl q.symm, Or.inr remn.symm⟩
  calc
    n < i.val*m + m := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*m := (Nat.succ_mul ..).symm
    _ ≤ m*m := Nat.mul_le_mul_right _ i.isLt

theorem schedule_fiber_small (m n : ℕ) :
    (Finset.univ.filter (fun i : Fin m => schedPair m n i)).card ≤ 2 := by
  classical
  let A := Finset.univ.filter (fun i : Fin m => schedPair m n i)
  have incl : A.image Fin.val ⊆ {n / m, n % m} := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    simpa using (Finset.mem_filter.mp hi).2
  calc
    A.card = (A.image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ ({n / m, n % m} : Finset ℕ).card := Finset.card_le_card incl
    _ ≤ 2 := by
      by_cases h : n / m = n % m <;> simp [h]

end
end SlabTrace.ScheduledComb
```
