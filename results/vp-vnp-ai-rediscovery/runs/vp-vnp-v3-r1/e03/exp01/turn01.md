```lean
def boolSum {F V : Type} [CommSemiring F] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) : MvPolynomial V F :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p

structure BudgetVerifier (F : Type) [CommSemiring F] (m : ℕ) where
  vars : Type
  [fin : Fintype vars]
  bits : ℕ
  poly : MvPolynomial (vars ⊕ Fin bits) F
  card_le : Fintype.card (vars ⊕ Fin bits) ≤ m
  degree_le : poly.totalDegree ≤ m
  circuit : Computes poly m

attribute [instance] BudgetVerifier.fin

def B (F : Type) [CommSemiring F] (m s : ℕ) : Prop :=
  ∀ v : BudgetVerifier F m, Computes (boolSum v.poly) s

theorem budget_pad {F V : Type} [CommSemiring F] {p : MvPolynomial V F}
    {s t : ℕ} (h : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, o, ho, hp⟩ := h
  let L : ℕ → MvPolynomial V F := fun i => if i < s then l i else C 0
  refine ⟨L, ?_, o, lt_of_lt_of_le ho hst, by simpa [L, ho] using hp⟩
  intro i hi
  by_cases his : i < s
  · rcases hl i his with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, k, hk, ha⟩ | ⟨j, hj, k, hk, hm⟩
    · exact Or.inl ⟨v, by simpa [L, his] using hv⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [L, his] using hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, k, hk, by
        simpa [L, his, hj.trans his, hk.trans his] using ha⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, k, hk, by
        simpa [L, his, hj.trans his, hk.trans his] using hm⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [L, his]⟩)

theorem budget_add {F V : Type} [CommSemiring F] {p q : MvPolynomial V F}
    {s t : ℕ} (hp : Computes p s) (hq : Computes q t) :
    Computes (p + q) (s + t + 1) := by
  obtain ⟨l, hl, o, ho, hop⟩ := hp
  obtain ⟨k, hk, u, hu, huq⟩ := hq
  let L : ℕ → MvPolynomial V F := fun i =>
    if i < s then l i else if i < s + t then k (i - s) else p + q
  have left (i : ℕ) (h : i < s) : L i = l i := by simp [L, h]
  have right (i : ℕ) (h : i < t) : L (s + i) = k i := by simp [L, h]
  have last : L (s + t) = p + q := by simp [L]
  refine ⟨L, ?_, s + t, by omega, last⟩
  intro i hi
  by_cases h : i < s
  · rcases hl i h with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, a, ha, hh⟩ | ⟨j, hj, a, ha, hh⟩
    · exact Or.inl ⟨v, (left i h).trans hv⟩
    · exact Or.inr (Or.inl ⟨c, (left i h).trans hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, a, ha, by
        simpa only [left i h, left j (hj.trans h), left a (ha.trans h)] using hh⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, a, ha, by
        simpa only [left i h, left j (hj.trans h), left a (ha.trans h)] using hh⟩))
  · by_cases h' : i < s + t
    · obtain ⟨d, rfl⟩ : ∃ d, i = s + d := ⟨i - s, by omega⟩
      have hd : d < t := by omega
      rcases hk d hd with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, a, ha, hh⟩ | ⟨j, hj, a, ha, hh⟩
      · exact Or.inl ⟨v, (right _ hd).trans hv⟩
      · exact Or.inr (Or.inl ⟨c, (right _ hd).trans hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨s+j, by omega, s+a, by omega, by
          simpa only [right d hd, right j (hj.trans hd), right a (ha.trans hd)] using hh⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨s+j, by omega, s+a, by omega, by
          simpa only [right d hd, right j (hj.trans hd), right a (ha.trans hd)] using hh⟩))
    · obtain rfl : i = s + t := by omega
      exact Or.inr (Or.inr (Or.inl ⟨o, by omega, s+u, by omega, by
        rw [last, left o ho, right u hu, hop, huq]⟩))

theorem budget_eval {F V : Type} [CommSemiring F] {r s : ℕ}
    {p : MvPolynomial (V ⊕ Fin r) F} (h : Computes p s) (e : Fin r → Bool) :
    Computes (aeval (Sum.elim (X : V → MvPolynomial V F) fun i => if e i then 1 else 0) p) s := by
  let A := aeval (R := F) (Sum.elim (X : V → MvPolynomial V F) fun i : Fin r => if e i then 1 else 0)
  obtain ⟨l, hl, o, ho, hout⟩ := h
  refine ⟨fun i => A (l i), ?_, o, ho, congrArg A hout⟩
  intro i hi
  rcases hl i hi with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, k, hk, ha⟩ | ⟨j, hj, k, hk, hm⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [A, hv]⟩
    | inr b =>
      exact Or.inr (Or.inl ⟨if e b then 1 else 0, by cases hb : e b <;> simp [A, hv, hb]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [A, hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, k, hk, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hj, k, hk, by simp [hm]⟩))

theorem budget_sum {F V I : Type} [CommSemiring F] (u : Finset I)
    (p : I → MvPolynomial V F) (s : ℕ) (h : ∀ i, Computes (p i) s) :
    Computes (∑ i ∈ u, p i) (1 + u.card * (s + 1)) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simpa using (show Computes (0 : MvPolynomial V F) 1 from
      ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl ⟨0, by simp⟩), 0, by decide, rfl⟩)
  | @insert i u hi ih =>
    simpa [hi, Nat.add_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      budget_add (h i) ih

theorem budget_enum (F : Type) [CommSemiring F] (m : ℕ) :
    B F m (1 + 2^m * (m + 1)) := by
  intro v
  have hr : v.bits ≤ m := by
    have hc := v.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  apply budget_pad (budget_sum Finset.univ _ m (budget_eval v.circuit))
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  gcongr
  exact hr
```
