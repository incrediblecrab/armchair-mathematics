```lean
namespace UniversalVerifier

structure Weights (I A : Type) where
  bias : ℕ → A
  input : ℕ → I → A
  lin : ℕ → ℕ → A
  quad : ℕ → ℕ → ℕ → A

def newLayer {I A : Type} [Fintype I] [CommSemiring A]
    (w : Weights I A) (x : I → A) (t : ℕ) (H : ℕ → ℕ → A) (k : ℕ) : A :=
  (if k = 0 then ∑ v, w.input t v * x v else 0) +
    (∑ i ∈ Finset.range t, w.lin t i * H i k) +
    ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t,
      w.quad t i j * ∑ a ∈ Finset.range k, H i a * H j (k - 1 - a)

def history {I A : Type} [Fintype I] [CommSemiring A]
    (w : Weights I A) (x : I → A) : ℕ → ℕ → ℕ → A
  | 0 => fun _ _ => 0
  | t + 1 => fun i k =>
      if i = t then newLayer w x t (history w x t) k else history w x t i k

def readout {I A : Type} [Fintype I] [CommSemiring A] (s d : ℕ)
    (w : Weights I A) (x : I → A) (sel : Fin s → A) : A :=
  ∑ t : Fin s, sel t * (w.bias t + ∑ k ∈ Finset.range d, history w x s t k)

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

theorem Grow.refl (T : Tape V R) : Grow T T 0 :=
  ⟨by simp, by intro p hp; exact hp⟩

theorem Grow.trans {T U W : Tape V R} {a b : ℕ} (h : Grow T U a) (g : Grow U W b) :
    Grow T W (a + b) :=
  ⟨by have := h.bound; have := g.bound; omega, by intro p hp; exact g.keep (h.keep hp)⟩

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

def agg (n a : ℕ) := 1 + n * (a + 1)
def bin (a b : ℕ) := a + b + 1

theorem Local.sum {J : Type} {S : Pol → Prop} (js : Finset J) (f : J → Pol) (a : ℕ)
    (h : ∀ j ∈ js, Local S a (f j)) :
    Local S (agg js.card a) (∑ j ∈ js, f j) := by
  classical
  unfold agg
  induction js using Finset.induction_on with
  | empty => simpa using (Local.scalar (S := S) (0 : R))
  | @insert j js hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    apply ((h j (by simp)).add (ih fun i hi => h i (by simp [hi]))).weaken
    rw [Nat.add_mul]
    omega

theorem Local.sum_le {J : Type} {S : Pol → Prop} {js : Finset J} {f : J → Pol} {a n : ℕ}
    (hn : js.card ≤ n) (h : ∀ j ∈ js, Local S a (f j)) :
    Local S (agg n a) (∑ j ∈ js, f j) :=
  (Local.sum js f a h).weaken (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)

theorem Local.prod {J : Type} {S : Pol → Prop} (js : Finset J) (f : J → Pol) (a : ℕ)
    (h : ∀ j ∈ js, Local S a (f j)) :
    Local S (agg js.card a) (∏ j ∈ js, f j) := by
  classical
  unfold agg
  induction js using Finset.induction_on with
  | empty => simpa using (Local.scalar (S := S) (1 : R))
  | @insert j js hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    apply ((h j (by simp)).mul (ih fun i hi => h i (by simp [hi]))).weaken
    rw [Nat.add_mul]
    omega

noncomputable def emptyTape (V R : Type) [CommSemiring R] : Tape V R :=
  ⟨0, fun _ => 0, by simp⟩

theorem Tape.computes (T : Tape V R) {p : Pol} (hp : T.Has p) : Computes p T.size :=
  ⟨T.l, T.valid, hp⟩

def Leaf (p : Pol) := (∃ v, p = X v) ∨ ∃ c, p = C c

theorem Leaf.localGate {p : Pol} (hp : Leaf p) (S : Pol → Prop) : Local S 1 p := by
  rcases hp with ⟨v, rfl⟩ | ⟨c, rfl⟩
  · exact .var v
  · exact .scalar c

def rowCost (n s d : ℕ) :=
  bin (bin (agg n (bin 1 1)) (agg s (bin 1 0)))
    (agg s (agg s (bin 1 (agg d (bin 0 0)))))

def outCost (s d : ℕ) := agg s (bin 1 (bin 1 (agg d 0)))

structure Leaves {I : Type} (w : Weights I Pol) (x : I → Pol) : Prop where
  bias : ∀ t, Leaf (w.bias t)
  input : ∀ t i, Leaf (w.input t i)
  lin : ∀ t i, Leaf (w.lin t i)
  quad : ∀ t i j, Leaf (w.quad t i j)
  vars : ∀ i, Leaf (x i)

theorem layer_local {I : Type} [Fintype I] {w : Weights I Pol} {x : I → Pol}
    (hw : Leaves w x) (S : Pol → Prop) (H : ℕ → ℕ → Pol) {s d t k : ℕ}
    (ht : t ≤ s) (hk : k < d) (ready : ∀ i < t, ∀ a < d, S (H i a)) :
    Local S (rowCost (Fintype.card I) s d) (newLayer w x t H k) := by
  classical
  unfold rowCost newLayer
  apply Local.add
  · apply Local.add
    · split
      · apply Local.sum_le (by simp)
        intro v _
        exact ((hw.input t v).localGate S).mul ((hw.vars v).localGate S)
      · exact (show Local S 1 0 by simpa using (Local.scalar (S := S) (0 : R))).weaken
          (by unfold agg; omega)
    · apply Local.sum_le (by simpa using ht)
      intro i hi
      exact ((hw.lin t i).localGate S).mul (.saved (ready i (Finset.mem_range.mp hi) k hk))
  · apply Local.sum_le (by simpa using ht)
    intro i hi
    apply Local.sum_le (by simpa using ht)
    intro j hj
    apply ((hw.quad t i j).localGate S).mul
    apply Local.sum_le (by simpa using hk.le)
    intro a ha
    have ha' := Finset.mem_range.mp ha
    exact (Local.saved (ready i (Finset.mem_range.mp hi) a (by omega))).mul
      (.saved (ready j (Finset.mem_range.mp hj) (k - 1 - a) (by omega)))

theorem history_tape {I : Type} [Fintype I] {w : Weights I Pol} {x : I → Pol}
    (hw : Leaves w x) (s d t : ℕ) (ht : t ≤ s) :
    ∃ T : Tape V R, T.size ≤ t * (d * rowCost (Fintype.card I) s d) ∧
      ∀ i < t, ∀ k < d, T.Has (history w x t i k) := by
  induction t with
  | zero => exact ⟨emptyTape V R, by simp [emptyTape], by simp⟩
  | succ t ih =>
    obtain ⟨T, hsize, hold⟩ := ih (by omega)
    let f := newLayer w x t (history w x t)
    have hrow : ∀ k ∈ Finset.range d, Local T.Has (rowCost (Fintype.card I) s d) (f k) :=
      fun _ hk => layer_local hw T.Has _ (by omega) (Finset.mem_range.mp hk) hold
    obtain ⟨U, hu, hall⟩ := Local.compileMany (Finset.range d) f _ hrow T (fun _ h => h)
    refine ⟨U, ?_, ?_⟩
    · have h := hu.bound
      simp only [Finset.card_range] at h
      rw [Nat.succ_mul]
      exact h.trans (Nat.add_le_add_right hsize _)
    · intro i hi k hk
      by_cases he : i = t
      · subst i
        simpa [history, f] using hall k (Finset.mem_range.mpr hk)
      · simpa only [history, if_neg he] using hu.keep (hold i (by omega) k hk)

theorem readout_tape {I : Type} [Fintype I] {w : Weights I Pol} {x : I → Pol}
    (hw : Leaves w x) (s d : ℕ) (sel : Fin s → Pol) (hs : ∀ t, Leaf (sel t)) :
    ∃ T : Tape V R, T.size ≤ s * (d * rowCost (Fintype.card I) s d) + outCost s d ∧
      T.Has (readout s d w x sel) := by
  obtain ⟨T, hb, hall⟩ := history_tape hw s d s le_rfl
  have hf : Local T.Has (outCost s d) (readout s d w x sel) := by
    unfold readout outCost
    apply Local.sum_le (by simp)
    intro t _
    apply ((hs t).localGate _).mul
    apply ((hw.bias t).localGate _).add
    apply Local.sum_le (by simp)
    intro k hk
    exact .saved (hall t t.isLt k (Finset.mem_range.mp hk))
  obtain ⟨U, hu, hout⟩ := hf.compile T (fun _ h => h)
  exact ⟨U, hu.bound.trans (Nat.add_le_add_right hb _), hout⟩

section Mask
variable {F I J W : Type} [CommRing F] [Fintype I] [Fintype J]

theorem masked_readout_computes
    {w : Weights I (MvPolynomial W F)} {x : I → MvPolynomial W F}
    (hw : Leaves w x) (s d : ℕ) (sel : Fin s → MvPolynomial W F) (hs : ∀ t, Leaf (sel t))
    (b y : J → MvPolynomial W F) (hb : ∀ j, Leaf (b j)) (hy : ∀ j, Leaf (y j)) :
    ∃ u ≤ s * (d * rowCost (Fintype.card I) s d) + outCost s d + agg (Fintype.card J) 7 + 1,
      Computes ((∏ j : J, (1 - b j * y j)) * readout s d w x sel) u := by
  obtain ⟨T, hsize, hout⟩ := readout_tape hw s d sel hs
  have hf (j : J) : Local T.Has 7 (1 - b j * y j) := by
    have h := (Local.scalar (S := T.Has) (1 : F)).add
      ((Local.scalar (S := T.Has) (-1 : F)).mul (((hb j).localGate _).mul ((hy j).localGate _)))
    simpa [sub_eq_add_neg] using h
  have hm := Local.prod (S := T.Has) Finset.univ (fun j => 1 - b j * y j) 7 (fun j _ => hf j)
  obtain ⟨U, hu, hmask⟩ := hm.compile T (fun _ h => h)
  obtain ⟨Z, hz, hfinal⟩ := tack_mul U hmask (hu.keep hout)
  refine ⟨Z.size, ?_, Z.computes hfinal⟩
  have hu' := hu.bound
  have hz' := hz.bound
  simp only [Finset.card_univ] at hu'
  omega

end Mask
end Circuit
end UniversalVerifier
```
