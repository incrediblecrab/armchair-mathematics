```lean
namespace Ascent
noncomputable section

abbrev Pol (W K : Type) [Field K] := MvPolynomial W K

inductive Legal {W K : Type} [Field K] (S : Pol W K → Prop) : Pol W K → Prop where
  | var (v : W) : Legal S (X v)
  | lit (c : K) : Legal S (C c)
  | plus {p q} : S p → S q → Legal S (p + q)
  | times {p q} : S p → S q → Legal S (p * q)

variable {W K : Type} [Field K]

theorem Legal.mono {S T : Pol W K → Prop} (h : ∀ ⦃p⦄, S p → T p)
    {p} (hp : Legal S p) : Legal T p := by
  cases hp with
  | var v => exact .var v
  | lit c => exact .lit c
  | plus ha hb => exact .plus (h ha) (h hb)
  | times ha hb => exact .times (h ha) (h hb)

def Seen (q : ℕ → Pol W K) (t : ℕ) (p : Pol W K) : Prop :=
  ∃ i < t, q i = p

structure Bank (W K : Type) [Field K] where
  len : ℕ
  val : ℕ → Pol W K
  ok : ∀ t < len, Legal (Seen val t) (val t)

def Bank.Has (A : Bank W K) : Pol W K → Prop := Seen A.val A.len

def Incl (A B : Bank W K) : Prop := ∀ ⦃p⦄, A.Has p → B.Has p

def Grows (A B : Bank W K) (c : ℕ) : Prop :=
  Incl A B ∧ B.len ≤ A.len + c

theorem grows_trans {A B D : Bank W K} {a b c : ℕ}
    (h : Grows A B a) (k : Grows B D b) (hc : a+b ≤ c) : Grows A D c := by
  refine ⟨fun _ hp => k.1 (h.1 hp), ?_⟩
  have := h.2
  have := k.2
  omega

theorem grows_weaken {A B : Bank W K} {a b : ℕ}
    (h : Grows A B a) (hab : a ≤ b) : Grows A B b :=
  ⟨h.1, h.2.trans (Nat.add_le_add_left hab _)⟩

def emptyBank (W K : Type) [Field K] : Bank W K :=
  ⟨0, fun _ => 0, fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem bank_push (A : Bank W K) {p : Pol W K} (hp : Legal A.Has p) :
    ∃ B, Grows A B 1 ∧ B.Has p := by
  let f (i : ℕ) := if i = A.len then p else A.val i
  have keep (t : ℕ) (ht : t ≤ A.len) {u} (hu : Seen A.val t u) : Seen f t u := by
    obtain ⟨i, hi, he⟩ := hu
    exact ⟨i, hi, by simpa [f, show i ≠ A.len by omega] using he⟩
  let B : Bank W K := ⟨A.len+1, f, by
    intro t ht
    by_cases h : t = A.len
    · subst t
      simpa only [f, if_pos rfl] using hp.mono (keep A.len le_rfl)
    · have hlt : t < A.len := by omega
      simpa only [f, if_neg h] using (A.ok t hlt).mono (keep t hlt.le)⟩
  refine ⟨B, ⟨?_, le_rfl⟩, A.len, Nat.lt_succ_self _, ?_⟩
  · intro u hu
    obtain ⟨i, hi, he⟩ := keep A.len le_rfl hu
    exact ⟨i, Nat.lt_succ_of_lt hi, he⟩
  · change f A.len = p
    simp [f]

theorem bank_computes (A : Bank W K) {p : Pol W K} (hp : A.Has p) :
    Computes p A.len := by
  refine ⟨A.val, ?_, hp⟩
  intro t ht
  generalize he : A.val t = y
  have hy : Legal (Seen A.val t) y := he ▸ A.ok t ht
  cases hy with
  | var v => exact Or.inl ⟨v, rfl⟩
  | lit c => exact Or.inr (Or.inl ⟨c, rfl⟩)
  | plus ha hb =>
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩))
  | times ha hb =>
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩))

theorem bank_scan (A : Bank W K) (p : ℕ → Pol W K) (c N : ℕ)
    (step : ∀ i < N, ∀ B : Bank W K, Incl A B →
      (∀ j < i, B.Has (p j)) → ∃ D, Grows B D c ∧ D.Has (p i)) :
    ∃ B, Grows A B (N*c) ∧ ∀ i < N, B.Has (p i) := by
  induction N with
  | zero => exact ⟨A, ⟨fun _ h => h, by simp⟩, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨B, hAB, hh⟩ := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    obtain ⟨D, hBD, hv⟩ := step N (Nat.lt_succ_self _) B hAB.1 hh
    refine ⟨D, grows_trans hAB hBD (by simp [Nat.succ_mul]), ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact hBD.1 (hh i h)
    · exact hv

theorem bank_sum (A : Bank W K) (p : ℕ → Pol W K) (c N : ℕ)
    (step : ∀ i < N, ∀ B : Bank W K, Incl A B →
      ∃ D, Grows B D c ∧ D.Has (p i)) :
    ∃ B, Grows A B (1+N*(c+1)) ∧ B.Has (∑ i ∈ Finset.range N, p i) := by
  induction N with
  | zero =>
    obtain ⟨B, h, hz⟩ := bank_push A (Legal.lit 0)
    exact ⟨B, by simpa using h, by simpa using hz⟩
  | succ N ih =>
    obtain ⟨B, hAB, hsum⟩ := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    obtain ⟨D, hBD, hv⟩ := step N (Nat.lt_succ_self _) B hAB.1
    obtain ⟨E, hDE, he⟩ := bank_push D (Legal.plus (hBD.1 hsum) hv)
    refine ⟨E, grows_trans hAB (grows_trans hBD hDE (le_refl (c+1))) ?_, ?_⟩
    · simp [Nat.succ_mul, Nat.add_assoc]
    · simpa only [Finset.sum_range_succ] using he

theorem computes_pad {p : Pol W K} {s t : ℕ} (h : Computes p s) (hst : s ≤ t) :
    Computes p t := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  let q (i : ℕ) := if i < s then l i else 0
  refine ⟨q, ?_, k, hk.trans_le hst, by simpa [q, hk] using hout⟩
  intro u _
  by_cases hu : u < s
  · rcases hl u hu with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl ⟨v, by simpa [q, hu] using hv⟩
    · exact Or.inr (Or.inl ⟨a, by simpa [q, hu] using ha⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj,
        by simpa [q, hu, hi.trans hu, hj.trans hu] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj,
        by simpa [q, hu, hi.trans hu, hj.trans hu] using he⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [q, hu]⟩)

end
end Ascent
```
