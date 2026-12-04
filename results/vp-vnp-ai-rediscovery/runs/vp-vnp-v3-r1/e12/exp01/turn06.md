```lean
namespace Ascent
noncomputable section

abbrev Pol (W K : Type) [Field K] := MvPolynomial W K

inductive Op (V L : Type) (t : ℕ) where
  | var (v : V)
  | lit (c : L)
  | add (i j : Fin t)
  | mul (i j : Fin t)

variable {V W K L : Type} [Field K]

def row {t : ℕ} (z : W) (x : V → W) (o : Op V L t)
    (u : Fin t → ℕ → Pol W K) : ℕ → Pol W K
  | 0 => X z
  | j+1 => match o with
    | .var v => if j = 0 then X (x v) else 0
    | .lit _ => 0
    | .add i k => u i (j+1) + u k (j+1)
    | .mul i k => ∑ a ∈ Finset.range (j+2), u i a * u k (j+1-a)

def piece (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (t : ℕ) : ℕ → Pol W K :=
  row (z t) x (op t) (fun i => piece z x op i.val)
termination_by t
decreasing_by exact i.isLt

inductive Legal {W K : Type} [Field K] (S : Pol W K → Prop) : Pol W K → Prop where
  | var (v : W) : Legal S (X v)
  | lit (c : K) : Legal S (C c)
  | plus {p q} : S p → S q → Legal S (p + q)
  | times {p q} : S p → S q → Legal S (p * q)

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
      have hf : f A.len = p := by simp [f]
      rw [hf]
      exact Legal.mono (S := A.Has) (T := Seen f A.len)
        (fun ⦃_⦄ hu => keep A.len le_rfl hu) hp
    · have hlt : t < A.len := by omega
      have hf : f t = A.val t := by simp [f, h]
      rw [hf]
      exact Legal.mono (S := Seen A.val t) (T := Seen f t)
        (fun ⦃_⦄ hu => keep t hlt.le hu) (A.ok t hlt)⟩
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

def slotCost (d : ℕ) := 1+(d+1)*2

theorem bank_slot (A : Bank W K) {t : ℕ} (z : W) (x : V → W)
    (o : Op V L t) (u : Fin t → ℕ → Pol W K) (d j : ℕ) (hj : j ≤ d)
    (hu : ∀ i a, a ≤ d → A.Has (u i a)) :
    ∃ B, Grows A B (slotCost d) ∧ B.Has (row z x o u j) := by
  have single {p : Pol W K} (h : Legal A.Has p) :
      ∃ B, Grows A B (slotCost d) ∧ B.Has p := by
    obtain ⟨B, hB, hp⟩ := bank_push A h
    exact ⟨B, grows_weaken hB (by unfold slotCost; omega), hp⟩
  cases j with
  | zero => exact single (.var z)
  | succ j =>
    cases o with
    | var v =>
      by_cases h : j = 0
      · simpa [row, h] using single (.var (x v))
      · simpa [row, h] using single (.lit 0)
    | lit c => simpa [row] using single (.lit 0)
    | add i k => exact single (.plus (hu i _ hj) (hu k _ hj))
    | mul i k =>
      obtain ⟨B, hB, hsum⟩ := bank_sum A (fun a => u i a * u k (j+1-a)) 1 (j+2)
        (fun a ha D hAD => bank_push D (.times
          (hAD (hu i a (by omega))) (hAD (hu k (j+1-a) (by omega)))))
      exact ⟨B, grows_weaken hB (by unfold slotCost; omega), hsum⟩

theorem bank_pieces (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (d n : ℕ) : ∃ B : Bank W K,
    B.len ≤ n*((d+1)*slotCost d) ∧ ∀ t < n, ∀ j ≤ d, B.Has (piece z x op t j) := by
  induction n with
  | zero => exact ⟨emptyBank W K, by simp [emptyBank], fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨A, hlen, hold⟩ := ih
    obtain ⟨B, hAB, hnew⟩ := bank_scan A (piece z x op n) (slotCost d) (d+1) (by
      intro j hj D hAD _
      rw [piece]
      exact bank_slot D (z n) x (op n) _ d j (by omega)
        (fun i a ha => hAD (hold i i.isLt a ha)))
    refine ⟨B, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact hAB.2.trans (Nat.add_le_add_right hlen _)
    · intro t ht j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
      · exact hAB.1 (hold t h j hj)
      · exact hnew j (by omega)

def tapeCost (s d : ℕ) := s*((d+1)*slotCost d) + (1+(d+1))

theorem pieces_circuit (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (s d k : ℕ) (hk : k < s) : ∃ m ≤ tapeCost s d,
    Computes (∑ j ∈ Finset.range (d+1), piece (K := K) z x op k j) m := by
  obtain ⟨A, ha, hp⟩ := bank_pieces (K := K) z x op d s
  obtain ⟨B, hB, hsum⟩ := bank_sum A (piece z x op k) 0 (d+1) (by
    intro j hj D hAD
    exact ⟨D, ⟨fun _ h => h, by simp⟩, hAD (hp k hk j (by omega))⟩)
  refine ⟨B.len, ?_, bank_computes B hsum⟩
  exact (by simpa [tapeCost] using hB.2.trans (Nat.add_le_add_right ha _))

end
end Ascent
```
