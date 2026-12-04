```lean
namespace WireSchedule

open Multiset

-- The two counters count copies and binary arithmetic operations, respectively.
-- Multisets make reordering live wires free. Both inputs to an operation
-- are consumed, even when their polynomial values agree.
inductive Run {α : Type} [Add α] [Mul α] :
    Multiset α → Multiset α → ℕ → ℕ → Prop where
  | refl (S) : Run S S 0 0
  | copy (p : α) (S) : Run (p ::ₘ S) (p ::ₘ p ::ₘ S) 1 0
  | plus (p q : α) (S) : Run (p ::ₘ q ::ₘ S) ((p + q) ::ₘ S) 0 1
  | times (p q : α) (S) : Run (p ::ₘ q ::ₘ S) ((p * q) ::ₘ S) 0 1
  | carry {S T k g} (h : Run S T k g) (p : α) :
      Run (p ::ₘ S) (p ::ₘ T) k g
  | seq {S T U k g k' g'} (h : Run S T k g) (h' : Run T U k' g') :
      Run S U (k + k') (g + g')

theorem Run.balance {α : Type} [Add α] [Mul α] {S T : Multiset α} {k g}
    (h : Run S T k g) : k + S.card = g + T.card := by
  induction h <;> simp_all <;> omega

private def pack {I α : Type} (f : I → α) (s : Finset I) : Multiset α :=
  s.val.map f

private theorem fresh {I α : Type} [DecidableEq I] (f : I → α) (i : I)
    (s : Finset I) (hi : i ∉ s) :
    pack f (insert i s) = f i ::ₘ pack f s := by
  have he : (insert i s).val = i ::ₘ s.val := by
    first
    | exact?
    | simp [Finset.insert_def, Multiset.ndinsert_of_notMem, hi]
  simp [pack, he]

private theorem split_existing {I α : Type} [DecidableEq I] (f : I → α)
    (i : I) (s : Finset I) (hi : i ∈ s) :
    pack f s = f i ::ₘ pack f (s.erase i) := by
  simpa only [Finset.insert_erase hi] using
    fresh f i (s.erase i) (Finset.notMem_erase i s)

-- Requesting a predecessor that is already live costs exactly one copy;
-- a fresh predecessor is already exposed without a copy.
private theorem expose {I α : Type} [DecidableEq I] [Add α] [Mul α]
    (f : I → α) (i : I) (s : Finset I) :
    ∃ k, Run (pack f (insert i s)) (f i ::ₘ pack f s) k 0 := by
  by_cases hi : i ∈ s
  · rw [Finset.insert_eq_of_mem hi, split_existing f i s hi]
    exact ⟨1, .copy _ _⟩
  · rw [fresh f i s hi]
    exact ⟨0, .refl _⟩

variable {V F : Type} [CommSemiring F]
private abbrev Poly (V F : Type) [CommSemiring F] := MvPolynomial V F

def IsLeaf (p : MvPolynomial V F) : Prop :=
  (∃ v : V, p = X v) ∨ ∃ a : F, p = C a

private def Legal (l : ℕ → Poly V F) (s : ℕ) : Prop :=
  ∀ i < s, (∃ v : V, l i = X v) ∨ (∃ a : F, l i = C a) ∨
    (∃ u < i, ∃ v < i, l i = l u + l v) ∨
    (∃ u < i, ∃ v < i, l i = l u * l v)

private def Trimmed (l : ℕ → Poly V F) (s : ℕ) (T : Finset ℕ) : Prop :=
  ∃ (L : Finset (Poly V F)) (k g : ℕ), (∀ p ∈ L, IsLeaf p) ∧
    Run (pack id L) (pack l T) k g ∧ g + L.card ≤ s

private theorem trim (l : ℕ → Poly V F) :
    ∀ s, Legal l s → ∀ T : Finset ℕ, (∀ j ∈ T, j < s) → Trimmed l s T := by
  classical
  intro s
  induction s with
  | zero =>
    intro _ T ht
    have hT : T = ∅ := by
      ext i
      constructor
      · intro hi
        exact ((Nat.not_lt_zero i) (ht i hi)).elim
      · simp
    subst T
    exact ⟨∅, 0, 0, by simp, by
      simpa [pack] using (Run.refl (0 : Multiset (Poly V F))), by simp⟩
  | succ n ih =>
    intro hl T ht
    have hl' : Legal l n := fun i hi => hl i (by omega)
    by_cases hn : n ∈ T
    · let t := T.erase n
      have ht' : ∀ i ∈ t, i < n := by
        intro i hi
        obtain ⟨hne, him⟩ := Finset.mem_erase.mp hi
        have := ht i him
        omega
      have hout : pack l T = l n ::ₘ pack l t := split_existing l n T hn
      have leaf (hleaf : IsLeaf (l n)) : Trimmed l (n+1) T := by
        obtain ⟨L, k, g, hL, hrun, hbound⟩ := ih hl' t ht'
        obtain ⟨c, hc⟩ := expose id (l n) L
        refine ⟨insert (l n) L, c+k, g, ?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact hleaf
          · exact hL _ hp
        · rw [hout]
          simpa using hc.seq (hrun.carry (l n))
        · have hh := Finset.card_insert_le (l n) L
          omega
      have binary (i j : ℕ) (hi : i < n) (hj : j < n)
          (op : ∀ S, Run (l i ::ₘ l j ::ₘ S) (l n ::ₘ S) 0 1) :
          Trimmed l (n+1) T := by
        have hreq : ∀ a ∈ insert i (insert j t), a < n := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hi
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hj
          · exact ht' _ ha
        obtain ⟨L, k, g, hL, hrun, hbound⟩ := ih hl' _ hreq
        obtain ⟨ci, hci⟩ := expose l i (insert j t)
        obtain ⟨cj, hcj⟩ := expose l j t
        have hlast := ((hrun.seq hci).seq (hcj.carry (l i))).seq (op (pack l t))
        refine ⟨L, _, _, hL, ?_, ?_⟩
        · rw [hout]
          exact hlast
        · omega
      rcases hl n (Nat.lt_succ_self n) with hv | hc | ⟨i, hi, j, hj, he⟩ |
          ⟨i, hi, j, hj, he⟩
      · exact leaf (Or.inl hv)
      · exact leaf (Or.inr hc)
      · exact binary i j hi hj (fun S => by rw [he]; exact Run.plus _ _ S)
      · exact binary i j hi hj (fun S => by rw [he]; exact Run.times _ _ S)
    · have hsmall : ∀ i ∈ T, i < n := by
        intro i hi
        have hne : i ≠ n := fun h => hn (h ▸ hi)
        have := ht i hi
        omega
      obtain ⟨L, k, g, hL, hrun, hbound⟩ := ih hl' T hsmall
      exact ⟨L, k, g, hL, hrun, by omega⟩

theorem of_computes {p : MvPolynomial V F} {m : ℕ} (h : Computes p m) :
    ∃ (L : Finset (MvPolynomial V F)) (k g : ℕ), (∀ q ∈ L, IsLeaf q) ∧
      Run L.val {p} k g ∧ g + L.card ≤ m ∧
      k + L.card = g + 1 ∧ k + 2 * L.card ≤ m + 1 := by
  classical
  obtain ⟨l, hl, j, hj, he⟩ := h
  obtain ⟨L, k, g, hL, hrun, hbound⟩ :=
    trim l m hl {j} (by simpa using hj)
  have hh : Run L.val {p} k g := by simpa [pack, he] using hrun
  have hb : k + L.card = g + 1 := by simpa using hh.balance
  exact ⟨L, k, g, hL, hh, hbound, hb, by omega⟩

end WireSchedule
```
