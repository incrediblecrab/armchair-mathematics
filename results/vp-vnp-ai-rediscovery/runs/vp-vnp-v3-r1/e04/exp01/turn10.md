```lean
namespace UniversalVerifier

namespace Circuit

variable {V R : Type} [CommSemiring R]
local notation "Pol" => MvPolynomial V R

def GateAt (l : ℕ → Pol) (k : ℕ) (p : Pol) : Prop :=
  (∃ v, p = X v) ∨ (∃ a, p = C a) ∨
    (∃ i < k, ∃ j < k, p = l i + l j) ∨ (∃ i < k, ∃ j < k, p = l i * l j)

structure Tape (V R : Type) [CommSemiring R] where
  size : ℕ
  l : ℕ → MvPolynomial V R
  valid : ∀ k < size, GateAt l k (l k)

def Tape.Has (T : Tape V R) (p : Pol) : Prop := ∃ i < T.size, T.l i = p

structure Grow (T U : Tape V R) (a : ℕ) : Prop where
  bound : U.size ≤ T.size + a
  keep : ∀ ⦃p⦄, T.Has p → U.Has p

theorem Grow.refl (T : Tape V R) : Grow T T 0 := ⟨by simp, fun h => h⟩

theorem Grow.trans {T U W : Tape V R} {a b : ℕ} (h : Grow T U a) (g : Grow U W b) :
    Grow T W (a + b) :=
  ⟨by have := h.bound; have := g.bound; omega, fun hp => g.keep (h.keep hp)⟩

theorem Grow.weaken {T U : Tape V R} {a b : ℕ} (h : Grow T U a) (hab : a ≤ b) :
    Grow T U b := ⟨h.bound.trans (Nat.add_le_add_left hab _), h.keep⟩

theorem tack (T : Tape V R) (p : Pol) (h : GateAt T.l T.size p) :
    ∃ U, Grow T U 1 ∧ U.Has p := by
  let l' : ℕ → Pol := fun i => if i < T.size then T.l i else p
  have preserve (k : ℕ) (hk : k ≤ T.size) (q : Pol) (hq : GateAt T.l k q) :
      GateAt l' k q := by
    rcases hq with h | h | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simpa [l', hi.trans_le hk, hj.trans_le hk] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simpa [l', hi.trans_le hk, hj.trans_le hk] using he⟩))
  let U : Tape V R := {
    size := T.size + 1
    l := l'
    valid := by
      intro k hk
      by_cases hlt : k < T.size
      · simpa only [l', if_pos hlt] using preserve k hlt.le (T.l k) (T.valid k hlt)
      · have he : k = T.size := by omega
        subst k
        simpa [l'] using preserve T.size le_rfl p h }
  refine ⟨U, ⟨le_rfl, ?_⟩, T.size, Nat.lt_succ_self _, by simp [U, l']⟩
  rintro q ⟨i, hi, he⟩
  exact ⟨i, hi.trans (Nat.lt_succ_self _), by simpa [U, l', hi] using he⟩

theorem tack_add (T : Tape V R) {p q : Pol} (hp : T.Has p) (hq : T.Has q) :
    ∃ U, Grow T U 1 ∧ U.Has (p + q) := by
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨j, hj, rfl⟩ := hq
  exact tack T _ (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩)))

theorem tack_mul (T : Tape V R) {p q : Pol} (hp : T.Has p) (hq : T.Has q) :
    ∃ U, Grow T U 1 ∧ U.Has (p * q) := by
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨j, hj, rfl⟩ := hq
  exact tack T _ (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩)))

-- A formula for one new gate value can reference already saved values for free.
inductive Local (S : Pol → Prop) : ℕ → Pol → Prop
  | saved {p} : S p → Local S 0 p
  | var (v : V) : Local S 1 (X v)
  | scalar (a : R) : Local S 1 (C a)
  | add {a b p q} : Local S a p → Local S b q → Local S (a + b + 1) (p + q)
  | mul {a b p q} : Local S a p → Local S b q → Local S (a + b + 1) (p * q)
  | weaken {a b p} : Local S a p → a ≤ b → Local S b p

theorem Local.compile {S : Pol → Prop} {a : ℕ} {p : Pol} (h : Local S a p) :
    ∀ T : Tape V R, (∀ q, S q → T.Has q) → ∃ U, Grow T U a ∧ U.Has p := by
  induction h with
  | saved hp => exact fun T ready => ⟨T, Grow.refl T, ready _ hp⟩
  | var v => exact fun T _ => tack T _ (Or.inl ⟨v, rfl⟩)
  | scalar c => exact fun T _ => tack T _ (Or.inr (Or.inl ⟨c, rfl⟩))
  | add _ _ ih ih' =>
    intro T ready
    obtain ⟨U, hu, hp⟩ := ih T ready
    obtain ⟨W, hw, hq⟩ := ih' U (fun q h => hu.keep (ready q h))
    obtain ⟨Z, hz, hout⟩ := tack_add W (hw.keep hp) hq
    exact ⟨Z, (hu.trans hw).trans hz, hout⟩
  | mul _ _ ih ih' =>
    intro T ready
    obtain ⟨U, hu, hp⟩ := ih T ready
    obtain ⟨W, hw, hq⟩ := ih' U (fun q h => hu.keep (ready q h))
    obtain ⟨Z, hz, hout⟩ := tack_mul W (hw.keep hp) hq
    exact ⟨Z, (hu.trans hw).trans hz, hout⟩
  | weaken _ hab ih =>
    intro T ready
    obtain ⟨U, hu, hp⟩ := ih T ready
    exact ⟨U, hu.weaken hab, hp⟩

theorem Local.compileMany {J : Type} {S : Pol → Prop} (js : Finset J) (f : J → Pol) (a : ℕ)
    (h : ∀ j ∈ js, Local S a (f j)) (T : Tape V R) (ready : ∀ q, S q → T.Has q) :
    ∃ U, Grow T U (js.card * a) ∧ ∀ j ∈ js, U.Has (f j) := by
  classical
  induction js using Finset.induction_on with
  | empty => exact ⟨T, by simpa using Grow.refl T, by simp⟩
  | @insert j js hj ih =>
    obtain ⟨U, hu, hold⟩ := ih fun i hi => h i (by simp [hi])
    obtain ⟨W, hw, hnew⟩ := (h j (by simp)).compile U (fun q hq => hu.keep (ready q hq))
    refine ⟨W, ?_, ?_⟩
    · simpa [hj, Nat.succ_mul] using hu.trans hw
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hnew
      · exact hw.keep (hold i hi)

theorem Local.sum {J : Type} {S : Pol → Prop} (js : Finset J) (f : J → Pol) (a : ℕ)
    (h : ∀ j ∈ js, Local S a (f j)) :
    Local S (1 + js.card * (a + 1)) (∑ j ∈ js, f j) := by
  classical
  induction js using Finset.induction_on with
  | empty => simpa using (Local.scalar (S := S) (0 : R))
  | @insert j js hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    apply ((h j (by simp)).add (ih fun i hi => h i (by simp [hi]))).weaken
    rw [Nat.add_mul]
    omega

theorem Local.prod {J : Type} {S : Pol → Prop} (js : Finset J) (f : J → Pol) (a : ℕ)
    (h : ∀ j ∈ js, Local S a (f j)) :
    Local S (1 + js.card * (a + 1)) (∏ j ∈ js, f j) := by
  classical
  induction js using Finset.induction_on with
  | empty => simpa using (Local.scalar (S := S) (1 : R))
  | @insert j js hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    apply ((h j (by simp)).mul (ih fun i hi => h i (by simp [hi]))).weaken
    rw [Nat.add_mul]
    omega

def emptyTape (V R : Type) [CommSemiring R] : Tape V R :=
  ⟨0, fun _ => 0, by simp⟩

theorem Tape.computes (T : Tape V R) {p : Pol} (hp : T.Has p) : Computes p T.size :=
  ⟨T.l, T.valid, hp⟩

end Circuit
end UniversalVerifier
```
