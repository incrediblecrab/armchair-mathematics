```lean
#check MvPolynomial.homogeneousComponent
#check MvPolynomial.homogeneousComponent_mul
#check MvPolynomial.homogeneousComponent_add
#check MvPolynomial.homogeneousComponent_X
#check MvPolynomial.homogeneousComponent_C
#check MvPolynomial.sum_homogeneousComponent
#check MvPolynomial.coeff_homogeneousComponent
#check Finset.Nat.sum_antidiagonal_eq_sum_range_succ

inductive TrOp {R V : Type} [CommSemiring R] (S : MvPolynomial V R → Prop) :
    MvPolynomial V R → Prop where
  | var (v : V) : TrOp S (X v)
  | scalar (a : R) : TrOp S (C a)
  | plus {p q} : S p → S q → TrOp S (p + q)
  | times {p q} : S p → S q → TrOp S (p * q)

theorem TrOp.weaken {R V : Type} [CommSemiring R]
    {S T : MvPolynomial V R → Prop} (h : ∀ p, S p → T p)
    {p} (hp : TrOp S p) : TrOp T p := by
  cases hp with
  | var v => exact .var v
  | scalar a => exact .scalar a
  | plus hp hq => exact .plus (h _ hp) (h _ hq)
  | times hp hq => exact .times (h _ hp) (h _ hq)

def trSeen {A : Type} (l : ℕ → A) (s : ℕ) (p : A) : Prop :=
  ∃ i < s, l i = p

structure TrCirc (R V : Type) [CommSemiring R] where
  size : ℕ
  gate : ℕ → MvPolynomial V R
  valid : ∀ i < size, TrOp (trSeen gate i) (gate i)

namespace TrCirc

variable {R V : Type} [CommSemiring R]
abbrev Has (c : TrCirc R V) := trSeen c.gate c.size
def Keeps (c b : TrCirc R V) := ∀ p, c.Has p → b.Has p

theorem emit (c : TrCirc R V) {p : MvPolynomial V R} (hp : TrOp c.Has p) :
    ∃ b : TrCirc R V, b.size = c.size + 1 ∧ c.Keeps b ∧ b.Has p := by
  let l := fun i => if i < c.size then c.gate i else p
  have keep (i : ℕ) (hi : i ≤ c.size) (q : MvPolynomial V R)
      (hq : trSeen c.gate i q) : trSeen l i q := by
    obtain ⟨j, hj, hjq⟩ := hq
    exact ⟨j, hj, by simpa [l, lt_of_lt_of_le hj hi] using hjq⟩
  have ok : ∀ i < c.size + 1, TrOp (trSeen l i) (l i) := by
    intro i hi
    by_cases h : i < c.size
    · simpa [l, h] using (c.valid i h).weaken (keep i h.le)
    · have he : i = c.size := by omega
      subst i
      simpa [l] using hp.weaken (keep c.size le_rfl)
  refine ⟨⟨c.size + 1, l, ok⟩, rfl, ?_, c.size, by omega, by simp [l]⟩
  intro q hq
  obtain ⟨j, hj, he⟩ := keep c.size le_rfl q hq
  exact ⟨j, by change j < c.size + 1; omega, he⟩

theorem finish (c : TrCirc R V) {s : ℕ} (hs : c.size ≤ s)
    {p : MvPolynomial V R} (hp : c.Has p) : Computes p s := by
  classical
  let l := fun i => if i < c.size then c.gate i else 0
  have keep {i : ℕ} (hi : i ≤ c.size) (q : MvPolynomial V R)
      (hq : trSeen c.gate i q) : trSeen l i q := by
    obtain ⟨j, hj, he⟩ := hq
    exact ⟨j, hj, by simpa [l, lt_of_lt_of_le hj hi] using he⟩
  refine ⟨l, ?_, ?_⟩
  · intro i _
    by_cases hi : i < c.size
    · have h : TrOp (trSeen l i) (l i) := by
        simpa [l, hi] using (c.valid i hi).weaken (keep hi.le)
      generalize he : l i = z at h ⊢
      cases h with
      | var v => exact Or.inl ⟨v, rfl⟩
      | scalar a => exact Or.inr (Or.inl ⟨a, rfl⟩)
      | plus hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩))
      | times hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩))
    · exact Or.inr (Or.inl ⟨0, by simp [l, hi]⟩)
  · obtain ⟨i, hi, he⟩ := keep le_rfl p hp
    exact ⟨i, lt_of_lt_of_le hi hs, he⟩

theorem dot (c : TrCirc R V) (x y : ℕ → MvPolynomial V R) (k : ℕ)
    (h : ∀ i ≤ k, c.Has (x i) ∧ c.Has (y i)) :
    ∃ b : TrCirc R V, b.size = c.size + (2*k+1) ∧ c.Keeps b ∧
      b.Has (∑ i ∈ Finset.range (k+1), x i * y i) := by
  induction k with
  | zero =>
    obtain ⟨hx, hy⟩ := h 0 le_rfl
    simpa using c.emit (TrOp.times hx hy)
  | succ k ih =>
    obtain ⟨a, ha, hca, hout⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨hx, hy⟩ := h (k+1) le_rfl
    obtain ⟨b, hb, hab, hprod⟩ := a.emit (TrOp.times (hca _ hx) (hca _ hy))
    obtain ⟨z, hz, hbz, hsum⟩ := b.emit (TrOp.plus (hab _ hout) hprod)
    refine ⟨z, by omega, fun p hp => hbz _ (hab _ (hca p hp)), ?_⟩
    rwa [Finset.sum_range_succ]

end TrCirc
```
