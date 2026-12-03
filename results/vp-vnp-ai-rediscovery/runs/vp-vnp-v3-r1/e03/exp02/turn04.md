```lean
open MvPolynomial

section Tape
variable {R W : Type} [CommSemiring R]
local notation "Poly" => MvPolynomial W R

def LayerStep (H : Poly → Prop) (q : Poly) : Prop :=
  (∃ v, q = X v) ∨ (∃ c, q = C c) ∨
    (∃ a, H a ∧ ∃ b, H b ∧ q = a+b) ∨ (∃ a, H a ∧ ∃ b, H b ∧ q = a*b)

theorem LayerStep.mono {H G : Poly → Prop} {q : Poly}
    (h : LayerStep H q) (hHG : ∀ p, H p → G p) : LayerStep G q := by
  rcases h with h | h | ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨a, hHG a ha, b, hHG b hb, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, hHG a ha, b, hHG b hb, h⟩))

structure LayerTape (W R : Type) [CommSemiring R] where
  len : ℕ
  cell : ℕ → MvPolynomial W R
  ok : ∀ i < len, LayerStep (fun p => ∃ j<i, cell j = p) (cell i)

namespace LayerTape
local notation "Tape" => LayerTape W R

def empty : Tape := ⟨0, fun _ => 0, by simp⟩
def Has (t : Tape) (p : Poly) := ∃ i<t.len, t.cell i = p
def Ext (t u : Tape) (c : ℕ) := (∀ p, t.Has p → u.Has p) ∧ u.len ≤ t.len+c

theorem Ext.refl (t : Tape) : t.Ext t 0 := ⟨fun _ h => h, by simp⟩
theorem Ext.trans {t u v : Tape} {a b : ℕ} (h : t.Ext u a) (g : u.Ext v b) :
    t.Ext v (a+b) :=
  ⟨fun p hp => g.1 p (h.1 p hp), by have := h.2; have := g.2; omega⟩
theorem Ext.mono {t u : Tape} {a b : ℕ} (h : t.Ext u a) (hab : a ≤ b) :
    t.Ext u b := ⟨h.1, by have := h.2; omega⟩

theorem push (t : Tape) (q : Poly) (h : LayerStep t.Has q) :
    ∃ u : Tape, t.Ext u 1 ∧ u.Has q := by
  let f (i : ℕ) := if i = t.len then q else t.cell i
  have keep {i : ℕ} (hi : i ≤ t.len) (p : Poly) :
      (∃ j<i, t.cell j = p) → ∃ j<i, f j = p := by
    rintro ⟨j, hj, he⟩
    exact ⟨j, hj, by simpa [f, show j ≠ t.len by omega] using he⟩
  have valid (i : ℕ) (hi : i < t.len+1) :
      LayerStep (fun p => ∃ j<i, f j = p) (f i) := by
    by_cases he : i = t.len
    · subst i
      simpa only [f, if_pos rfl] using h.mono (keep (le_refl _))
    · have hlt : i < t.len := by omega
      simpa only [f, if_neg he] using (t.ok i hlt).mono (keep hlt.le)
  let u : Tape := ⟨t.len+1, f, valid⟩
  refine ⟨u, ⟨?_, le_refl _⟩, t.len, Nat.lt_succ_self _, by simp [u, f]⟩
  rintro p ⟨j, hj, hp⟩
  exact ⟨j, Nat.lt_succ_of_lt hj, by simpa [u, f, hj.ne] using hp⟩

theorem pushX (t : Tape) (v : W) :
    ∃ u : Tape, t.Ext u 1 ∧ u.Has (X v) :=
  push t _ (Or.inl ⟨v, rfl⟩)

theorem pushZero (t : Tape) : ∃ u : Tape, t.Ext u 1 ∧ u.Has 0 :=
  push t _ (Or.inr (Or.inl ⟨0, by simp⟩))

theorem pushAdd (t : Tape) {a b : Poly} (ha : t.Has a) (hb : t.Has b) :
    ∃ u : Tape, t.Ext u 1 ∧ u.Has (a+b) :=
  push t _ (Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩)))

theorem pushMul (t : Tape) {a b : Poly} (ha : t.Has a) (hb : t.Has b) :
    ∃ u : Tape, t.Ext u 1 ∧ u.Has (a*b) :=
  push t _ (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩)))

theorem buildDot {ι : Type} (t : Tape) (s : Finset ι) (a b : ι → Poly)
    (ha : ∀ i ∈ s, t.Has (a i)) (hb : ∀ i ∈ s, t.Has (b i)) :
    ∃ u : Tape, t.Ext u (1+2*s.card) ∧ u.Has (∑ i ∈ s, a i*b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t.pushZero
  | @insert i s hi ih =>
    obtain ⟨u, hu, hs⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    obtain ⟨v, hv, hp⟩ := u.pushMul (hu.1 _ (ha i (Finset.mem_insert_self ..)))
      (hu.1 _ (hb i (Finset.mem_insert_self ..)))
    obtain ⟨w, hw, hsum⟩ := v.pushAdd hp (hv.1 _ hs)
    refine ⟨w, ((hu.trans hv).trans hw).mono ?_, by simpa [hi] using hsum⟩
    rw [Finset.card_insert_of_notMem hi]
    omega

theorem buildSum {ι : Type} (t : Tape) (s : Finset ι) (a : ι → Poly)
    (ha : ∀ i ∈ s, t.Has (a i)) :
    ∃ u : Tape, t.Ext u (1+s.card) ∧ u.Has (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t.pushZero
  | @insert i s hi ih =>
    obtain ⟨u, hu, hs⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    obtain ⟨w, hw, hsum⟩ := u.pushAdd (hu.1 _ (ha i (Finset.mem_insert_self ..))) hs
    refine ⟨w, (hu.trans hw).mono ?_, by simpa [hi] using hsum⟩
    rw [Finset.card_insert_of_notMem hi]
    omega

theorem loop (t : Tape) (n c : ℕ) (Q : ℕ → Tape → Prop) (h0 : Q 0 t)
    (step : ∀ i<n, ∀ u : Tape, t.Ext u (i*c) → Q i u →
      ∃ v : Tape, u.Ext v c ∧ Q (i+1) v) :
    ∃ u : Tape, t.Ext u (n*c) ∧ Q n u := by
  have aux (i : ℕ) (hi : i ≤ n) : ∃ u : Tape, t.Ext u (i*c) ∧ Q i u := by
    induction i with
    | zero => exact ⟨t, by simpa using Ext.refl t, h0⟩
    | succ i ih =>
      obtain ⟨u, hu, hq⟩ := ih (by omega)
      obtain ⟨v, hv, hr⟩ := step i (by omega) u hu hq
      exact ⟨v, by simpa [Nat.succ_mul] using hu.trans hv, hr⟩
  exact aux n le_rfl

theorem computes {t : Tape} {p : Poly} (hp : t.Has p) {s : ℕ} (hs : t.len ≤ s) :
    Computes p s := by
  let f (i : ℕ) := if i<t.len then t.cell i else 0
  obtain ⟨out, hout, hval⟩ := hp
  refine ⟨f, ?_, out, hout.trans_le hs, by simpa [f, hout] using hval⟩
  intro i _
  by_cases hi : i<t.len
  · rcases t.ok i hi with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨a, ⟨j, hj, rfl⟩, b, ⟨k, hk, rfl⟩, hab⟩ |
        ⟨a, ⟨j, hj, rfl⟩, b, ⟨k, hk, rfl⟩, hab⟩
    · exact Or.inl ⟨v, by simpa [f, hi] using hv⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [f, hi] using hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j,hj,k,hk, by simpa [f,hi,hj.trans hi,hk.trans hi] using hab⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j,hj,k,hk, by simpa [f,hi,hj.trans hi,hk.trans hi] using hab⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [f, hi]⟩)

end LayerTape
end Tape
```
