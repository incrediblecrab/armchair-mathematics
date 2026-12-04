```lean
namespace BoolML

variable {R V : Type} [CommSemiring R]

inductive Gate (seen : MvPolynomial V R → Prop) : MvPolynomial V R → Prop
  | var (v : V) : Gate seen (X v)
  | lit (c : R) : Gate seen (C c)
  | add {p q} : seen p → seen q → Gate seen (p + q)
  | mul {p q} : seen p → seen q → Gate seen (p * q)

theorem Gate.mono {A B : MvPolynomial V R → Prop}
    (h : ∀ p, A p → B p) {p} (hp : Gate A p) : Gate B p := by
  cases hp with
  | var v => exact .var v
  | lit c => exact .lit c
  | add ha hb => exact .add (h _ ha) (h _ hb)
  | mul ha hb => exact .mul (h _ ha) (h _ hb)

structure Tape (R V : Type) [CommSemiring R] where
  len : ℕ
  line : ℕ → MvPolynomial V R
  valid : ∀ i < len, Gate (fun p => ∃ j < i, line j = p) (line i)

namespace Tape

def Has (T : Tape R V) (p : MvPolynomial V R) : Prop := ∃ i < T.len, T.line i = p
def Keeps (T U : Tape R V) : Prop := ∀ p, T.Has p → U.Has p

theorem keeps_refl (T : Tape R V) : T.Keeps T := fun _ h => h

theorem Keeps.trans {T U W : Tape R V} (h : T.Keeps U) (k : U.Keeps W) :
    T.Keeps W := fun _ a => k _ (h _ a)

def empty : Tape R V where
  len := 0
  line := fun _ => 0
  valid := by omega

def push (T : Tape R V) (p : MvPolynomial V R) (hp : Gate T.Has p) : Tape R V where
  len := T.len + 1
  line := fun i => if i < T.len then T.line i else p
  valid := by
    intro i hi
    by_cases h : i < T.len
    · rw [if_pos h]
      apply Gate.mono _ (T.valid i h)
      rintro q ⟨j, hj, hq⟩
      exact ⟨j, hj, by simpa [hj.trans h] using hq⟩
    · have he : i = T.len := by omega
      subst i
      rw [if_neg (Nat.lt_irrefl _)]
      apply Gate.mono _ hp
      rintro q ⟨j, hj, hq⟩
      exact ⟨j, hj, by simpa [hj] using hq⟩

theorem keeps_push (T : Tape R V) (p) (hp : Gate T.Has p) : T.Keeps (T.push p hp) := by
  rintro q ⟨i, hi, hq⟩
  exact ⟨i, Nat.lt_succ_of_lt hi, by simpa [push, hi] using hq⟩

theorem has_push (T : Tape R V) (p) (hp : Gate T.Has p) : (T.push p hp).Has p :=
  ⟨T.len, Nat.lt_succ_self _, by simp [push]⟩

theorem one_step (T : Tape R V) (p) (hp : Gate T.Has p) :
    ∃ U, T.Keeps U ∧ U.len = T.len + 1 ∧ U.Has p :=
  ⟨_, T.keeps_push p hp, rfl, T.has_push p hp⟩

theorem computes {T : Tape R V} {p s} (hs : T.len ≤ s) (hp : T.Has p) : Computes p s := by
  let l := fun i => if i < T.len then T.line i else C (0 : R)
  obtain ⟨k, hk, hout⟩ := hp
  refine ⟨l, ?_, k, hk.trans_le hs, by simpa [l, hk] using hout⟩
  intro i _
  by_cases hi : i < T.len
  · have hg : Gate (fun q => ∃ j < i, l j = q) (l i) := by
      change Gate _ (if i < T.len then T.line i else _)
      rw [if_pos hi]
      apply Gate.mono _ (T.valid i hi)
      rintro q ⟨j, hj, hq⟩
      exact ⟨j, hj, by simpa [l, hj.trans hi] using hq⟩
    generalize he : l i = w at hg
    cases hg with
    | var v => exact Or.inl ⟨v, he⟩
    | lit c => exact Or.inr (Or.inl ⟨c, he⟩)
    | add h₁ h₂ =>
      obtain ⟨a, ha, rfl⟩ := h₁
      obtain ⟨b, hb, rfl⟩ := h₂
      exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, he⟩))
    | mul h₁ h₂ =>
      obtain ⟨a, ha, rfl⟩ := h₁
      obtain ⟨b, hb, rfl⟩ := h₂
      exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, he⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [l, hi]⟩)

theorem dot (T : Tape R V) (a b : ℕ → MvPolynomial V R) (n : ℕ)
    (ha : ∀ i < n, T.Has (a i)) (hb : ∀ i < n, T.Has (b i)) :
    ∃ U, T.Keeps U ∧ U.len ≤ T.len + 2*n + 1 ∧
      U.Has (∑ i ∈ Finset.range n, a i * b i) := by
  induction n with
  | zero =>
    obtain ⟨U, h, hlen, hp⟩ := T.one_step (C 0) (.lit 0)
    exact ⟨U, h, by omega, by simpa using hp⟩
  | succ n ih =>
    obtain ⟨U, hTU, hU, hsum⟩ := ih (fun i h => ha i (Nat.lt_succ_of_lt h))
      (fun i h => hb i (Nat.lt_succ_of_lt h))
    obtain ⟨W, hUW, hW, hprod⟩ := U.one_step _ (.mul (hTU _ (ha n (Nat.lt_succ_self n)))
      (hTU _ (hb n (Nat.lt_succ_self n))))
    obtain ⟨Z, hWZ, hZ, hout⟩ := W.one_step _ (.add (hUW _ hsum) hprod)
    exact ⟨Z, (hTU.trans hUW).trans hWZ, by omega,
      by simpa only [Finset.sum_range_succ] using hout⟩

theorem collect (T : Tape R V) (out : ℕ → MvPolynomial V R) (d cost : ℕ)
    (step : ∀ U, T.Keeps U → ∀ j < d, ∃ W, U.Keeps W ∧ W.len ≤ U.len + cost ∧ W.Has (out j)) :
    ∃ U, T.Keeps U ∧ U.len ≤ T.len + d*cost ∧ ∀ j < d, U.Has (out j) := by
  induction d with
  | zero => exact ⟨T, T.keeps_refl, by simp, by omega⟩
  | succ d ih =>
    obtain ⟨U, hTU, hU, hprev⟩ := ih (fun W h j hj => step W h j (Nat.lt_succ_of_lt hj))
    obtain ⟨W, hUW, hW, hlast⟩ := step U hTU d (Nat.lt_succ_self _)
    refine ⟨W, hTU.trans hUW, ?_, ?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro j hj
      by_cases h : j < d
      · exact hUW _ (hprev j h)
      · have : j = d := by omega
        simpa [this] using hlast

end Tape
end BoolML
```
