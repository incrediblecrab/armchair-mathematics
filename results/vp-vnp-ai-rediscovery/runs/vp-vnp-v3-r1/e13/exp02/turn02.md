```lean
namespace BoolML

noncomputable section

variable {R V W : Type} [CommSemiring R]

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

theorem Keeps.trans {T U Z : Tape R V} (h : T.Keeps U) (k : U.Keeps Z) :
    T.Keeps Z := fun _ a => k _ (h _ a)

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
    | var v => exact Or.inl ⟨v, rfl⟩
    | lit c => exact Or.inr (Or.inl ⟨c, rfl⟩)
    | add h₁ h₂ =>
      obtain ⟨a, ha, rfl⟩ := h₁
      obtain ⟨b, hb, rfl⟩ := h₂
      exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩))
    | mul h₁ h₂ =>
      obtain ⟨a, ha, rfl⟩ := h₁
      obtain ⟨b, hb, rfl⟩ := h₂
      exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩))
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
    obtain ⟨W', hUW, hW, hprod⟩ := U.one_step _ (.mul (hTU _ (ha n (Nat.lt_succ_self n)))
      (hTU _ (hb n (Nat.lt_succ_self n))))
    obtain ⟨Z, hWZ, hZ, hout⟩ := W'.one_step _ (.add (hUW _ hsum) hprod)
    exact ⟨Z, (hTU.trans hUW).trans hWZ, by omega,
      by simpa only [Finset.sum_range_succ] using hout⟩

theorem collect (T : Tape R V) (out : ℕ → MvPolynomial V R) (d cost : ℕ)
    (step : ∀ U, T.Keeps U → ∀ j < d, ∃ Z, U.Keeps Z ∧ Z.len ≤ U.len + cost ∧ Z.Has (out j)) :
    ∃ U, T.Keeps U ∧ U.len ≤ T.len + d*cost ∧ ∀ j < d, U.Has (out j) := by
  induction d with
  | zero => exact ⟨T, T.keeps_refl, by simp, by omega⟩
  | succ d ih =>
    obtain ⟨U, hTU, hU, hprev⟩ := ih (fun Z h j hj => step Z h j (Nat.lt_succ_of_lt hj))
    obtain ⟨Z, hUZ, hZ, hlast⟩ := step U hTU d (Nat.lt_succ_self _)
    refine ⟨Z, hTU.trans hUZ, ?_, ?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro j hj
      by_cases h : j < d
      · exact hUZ _ (hprev j h)
      · have : j = d := by omega
        simpa [this] using hlast

end Tape

def diag : MvPolynomial (V ⊕ W) R →ₐ[R] Polynomial (MvPolynomial V R) :=
  aeval (Sum.elim (fun v => Polynomial.C (X v)) (fun _ => Polynomial.X))

theorem diag_C (c : R) :
    diag (V := V) (W := W) (C c) = Polynomial.C (C c) := by
  rw [diag, aeval_C]
  rfl

theorem diag_step {A : MvPolynomial (V ⊕ W) R → Prop} {p} (hp : Gate A p)
    (T : Tape R V) (d j : ℕ) (hj : j ≤ d)
    (hA : ∀ q, A q → ∀ k ≤ d, T.Has ((diag q).coeff k)) :
    ∃ U, T.Keeps U ∧ U.len ≤ T.len + (2*(d+1)+1) ∧ U.Has ((diag p).coeff j) := by
  have single (q : MvPolynomial V R) (h : Gate T.Has q) :
      ∃ U, T.Keeps U ∧ U.len ≤ T.len + (2*(d+1)+1) ∧ U.Has q := by
    obtain ⟨U, hTU, hU, ho⟩ := T.one_step q h
    exact ⟨U, hTU, by omega, ho⟩
  cases hp with
  | var v =>
    cases v with
    | inl v =>
      apply single
      by_cases h : j = 0
      · subst j
        simpa [diag] using (Gate.var (R := R) (seen := T.Has) v)
      · simpa [diag, Polynomial.coeff_C, h, Ne.symm h] using (Gate.lit (seen := T.Has) (0 : R))
    | inr w =>
      apply single
      by_cases h : j = 1
      · subst j
        simpa [diag] using (Gate.lit (seen := T.Has) (1 : R))
      · simpa [diag, Polynomial.coeff_X, h, Ne.symm h] using (Gate.lit (seen := T.Has) (0 : R))
  | lit c =>
    apply single
    rw [diag_C]
    by_cases h : j = 0
    · subst j
      simpa using (Gate.lit (seen := T.Has) c)
    · simpa [Polynomial.coeff_C, h, Ne.symm h] using (Gate.lit (seen := T.Has) (0 : R))
  | add ha hb =>
    rw [map_add, Polynomial.coeff_add]
    exact single _ (.add (hA _ ha j hj) (hA _ hb j hj))
  | @mul a b ha hb =>
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
    obtain ⟨U, hTU, hU, ho⟩ := T.dot (fun k => (diag a).coeff k)
      (fun k => (diag b).coeff (j-k)) (j+1) (fun k hk => hA a ha k (by omega))
      (fun k _ => hA b hb (j-k) (by omega))
    exact ⟨U, hTU, by omega, ho⟩

theorem computes_diag_coeff {p : MvPolynomial (V ⊕ W) R} {s : ℕ} (h : Computes p s) (d : ℕ) :
    Computes ((diag p).coeff d) (s*((d+1)*(2*(d+1)+1))) := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  let B := (d+1)*(2*(d+1)+1)
  have build (n : ℕ) (hn : n ≤ s) : ∃ T : Tape R V, T.len ≤ n*B ∧
      ∀ i < n, ∀ j ≤ d, T.Has ((diag (l i)).coeff j) := by
    induction n with
    | zero => exact ⟨Tape.empty, by simp [Tape.empty], by omega⟩
    | succ n ih =>
      obtain ⟨T, hT, hprev⟩ := ih (by omega)
      have hg : Gate (fun q => ∃ i < n, l i = q) (l n) := by
        rcases hl n (by omega) with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
        · rw [hv]; exact .var v
        · rw [hc]; exact .lit c
        · rw [he]; exact .add ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
        · rw [he]; exact .mul ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
      obtain ⟨U, hTU, hU, hall⟩ := T.collect (fun j => (diag (l n)).coeff j) (d+1) (2*(d+1)+1)
        (by
          intro Z hTZ j hj
          apply diag_step hg Z d j (by omega)
          rintro q ⟨i, hi, rfl⟩ a ha
          exact hTZ _ (hprev i hi a ha))
      refine ⟨U, ?_, ?_⟩
      · change U.len ≤ (n+1)*B
        rw [Nat.succ_mul]
        exact hU.trans (Nat.add_le_add_right hT _)
      · intro i hi j hj
        by_cases he : i < n
        · exact hTU _ (hprev i he j hj)
        · have : i = n := by omega
          subst i
          exact hall j (by omega)
  obtain ⟨T, hT, hall⟩ := build s le_rfl
  rw [← hout]
  exact Tape.computes hT (hall k hk d le_rfl)

end
end BoolML
```
