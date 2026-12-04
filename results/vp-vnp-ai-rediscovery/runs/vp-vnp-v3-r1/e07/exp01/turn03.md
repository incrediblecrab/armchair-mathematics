```lean
theorem trLayer_mul {R V : Type} [CommSemiring R] (p q : MvPolynomial V R) (k : ℕ) :
    homogeneousComponent k (p*q) = ∑ i ∈ Finset.range (k+1),
      homogeneousComponent i p * homogeneousComponent (k-i) q := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_mul, coeff_sum]
  simp_rw [coeff_mul]
  rw [Finset.sum_comm]
  have deg {ab : (V →₀ ℕ) × (V →₀ ℕ)}
      (h : ab ∈ Finset.HasAntidiagonal.antidiagonal m) :
      Finsupp.degree ab.1 + Finsupp.degree ab.2 = Finsupp.degree m := by
    have hab : ab.1 + ab.2 = m := by simpa using h
    simpa using congrArg (fun a : V →₀ ℕ => Finsupp.degree a) hab
  by_cases hk : Finsupp.degree m = k
  · rw [if_pos hk]
    apply Finset.sum_congr rfl
    intro ab hab
    have hh := (deg hab).trans hk
    symm
    rw [Finset.sum_eq_single (Finsupp.degree ab.1)]
    · have hsub : Finsupp.degree ab.2 = k - Finsupp.degree ab.1 := by omega
      simp [coeff_homogeneousComponent, hsub]
    · intro i _ hi
      simp [coeff_homogeneousComponent, Ne.symm hi]
    · intro hn
      simp only [Finset.mem_range] at hn
      omega
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro ab hab
    have hh := deg hab
    apply Finset.sum_eq_zero
    intro i hi
    have hir := Finset.mem_range.mp hi
    by_cases ha : Finsupp.degree ab.1 = i
    · have hb : Finsupp.degree ab.2 ≠ k-i := by omega
      simp [coeff_homogeneousComponent, hb]
    · simp [coeff_homogeneousComponent, ha]

abbrev TrNode (R V : Type) [CommSemiring R] := ℕ × MvPolynomial V R

inductive TrOp {R V : Type} [CommSemiring R] (strict : Bool) (S : TrNode R V → Prop) :
    TrNode R V → Prop where
  | var (v : V) : TrOp strict S (1, X v)
  | scalar (a : R) : TrOp strict S (0, C a)
  | zero (k : ℕ) : TrOp strict S (k, 0)
  | plus {k : ℕ} {p q} : S (k,p) → S (k,q) → TrOp strict S (k,p+q)
  | times {i j : ℕ} {p q} : S (i,p) → S (j,q) → TrOp strict S (i+j,p*q)
  | mixed {i j : ℕ} {p q} : strict = false → S (i,p) → S (j,q) → TrOp strict S (0,p+q)

theorem TrOp.lift {R V : Type} [CommSemiring R] {b b' : Bool} {S T : TrNode R V → Prop}
    (h : ∀ z, S z → T z) (hm : b = false → b' = false) {z} (hz : TrOp b S z) :
    TrOp b' T z := by
  cases hz with
  | var v => exact .var v
  | scalar a => exact .scalar a
  | zero k => exact .zero k
  | plus hp hq => exact .plus (h _ hp) (h _ hq)
  | times hp hq => exact .times (h _ hp) (h _ hq)
  | mixed he hp hq => exact .mixed (hm he) (h _ hp) (h _ hq)

def trSeen {A : Type} (l : ℕ → A) (s : ℕ) (z : A) : Prop := ∃ i < s, l i = z

structure TrCirc (R V : Type) [CommSemiring R] (strict : Bool) where
  size : ℕ
  gate : ℕ → TrNode R V
  valid : ∀ i < size, TrOp strict (trSeen gate i) (gate i)

namespace TrCirc

variable {R V : Type} [CommSemiring R] {b : Bool}

abbrev Has (c : TrCirc R V b) := trSeen c.gate c.size
def Keeps (c a : TrCirc R V b) := ∀ z, c.Has z → a.Has z

def loose (c : TrCirc R V true) : TrCirc R V false :=
  ⟨c.size, c.gate, fun i hi => (c.valid i hi).lift (fun _ h => h) (fun _ => rfl)⟩

theorem emit (c : TrCirc R V b) {z : TrNode R V} (hz : TrOp b c.Has z) :
    ∃ a : TrCirc R V b, a.size = c.size + 1 ∧ c.Keeps a ∧ a.Has z := by
  let l := fun i => if i < c.size then c.gate i else z
  have keep (i : ℕ) (hi : i ≤ c.size) (w : TrNode R V)
      (hw : trSeen c.gate i w) : trSeen l i w := by
    obtain ⟨j, hj, hjw⟩ := hw
    exact ⟨j, hj, by simpa [l, lt_of_lt_of_le hj hi] using hjw⟩
  have ok : ∀ i < c.size + 1, TrOp b (trSeen l i) (l i) := by
    intro i hi
    by_cases h : i < c.size
    · simpa [l, h] using (c.valid i h).lift (keep i h.le) id
    · obtain rfl : i = c.size := by omega
      simpa [l] using hz.lift (keep c.size le_rfl) id
  refine ⟨⟨c.size + 1, l, ok⟩, rfl, ?_, ?_⟩
  · intro w hw
    obtain ⟨j, hj, he⟩ := keep c.size le_rfl w hw
    exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
  · exact ⟨c.size, Nat.lt_succ_self _, by simp [l]⟩

theorem dot (c : TrCirc R V b) (x y : ℕ → MvPolynomial V R) (k t : ℕ) (ht : t ≤ k)
    (h : ∀ i ≤ t, c.Has (i,x i) ∧ c.Has (k-i,y i)) :
    ∃ a : TrCirc R V b, a.size = c.size + (2*t+1) ∧ c.Keeps a ∧
      a.Has (k, ∑ i ∈ Finset.range (t+1), x i * y i) := by
  have term (a : TrCirc R V b) (i : ℕ) (hi : i ≤ k)
      (hx : a.Has (i,x i)) (hy : a.Has (k-i,y i)) :
      TrOp b a.Has (k,x i * y i) := by
    have he : i + (k-i) = k := by omega
    simpa only [he] using (TrOp.times (strict := b) (S := a.Has) hx hy)
  induction t with
  | zero =>
    obtain ⟨hx, hy⟩ := h 0 le_rfl
    simpa using c.emit (term c 0 ht hx hy)
  | succ t ih =>
    obtain ⟨a, ha, hca, hout⟩ := ih (by omega) (fun i hi => h i (by omega))
    obtain ⟨hx, hy⟩ := h (t+1) le_rfl
    obtain ⟨u, hu, hau, hprod⟩ := a.emit (term a (t+1) ht (hca _ hx) (hca _ hy))
    obtain ⟨z, hz, huz, hsum⟩ := u.emit (TrOp.plus (hau _ hout) hprod)
    refine ⟨z, by omega, fun w hw => huz _ (hau _ (hca w hw)), ?_⟩
    rwa [Finset.sum_range_succ]

theorem layers (c : TrCirc R V b) (p : ℕ → MvPolynomial V R) (d : ℕ)
    (step : ∀ k ≤ d, ∀ a : TrCirc R V b, c.Keeps a →
      ∃ u : TrCirc R V b, u.size ≤ a.size + (2*k+1) ∧ a.Keeps u ∧ u.Has (k,p k)) :
    ∃ u : TrCirc R V b, u.size ≤ c.size + (d+1)^2 ∧ c.Keeps u ∧
      ∀ k ≤ d, u.Has (k,p k) := by
  induction d with
  | zero =>
    obtain ⟨u, hu, hcu, hout⟩ := step 0 le_rfl c (fun _ h => h)
    refine ⟨u, by simpa using hu, hcu, ?_⟩
    intro k hk
    obtain rfl : k = 0 := by omega
    exact hout
  | succ d ih =>
    obtain ⟨a, ha, hca, hold⟩ := ih (fun k hk => step k (by omega))
    obtain ⟨u, hu, hau, hout⟩ := step (d+1) le_rfl a hca
    refine ⟨u, ?_, fun w hw => hau _ (hca w hw), ?_⟩
    · calc
        u.size ≤ a.size + (2*(d+1)+1) := hu
        _ ≤ (c.size+(d+1)^2) + (2*(d+1)+1) := Nat.add_le_add_right ha _
        _ = c.size + (d.succ+1)^2 := by simp only [Nat.succ_eq_add_one]; ring
    · intro k hk
      by_cases h : k ≤ d
      · exact hau _ (hold k h)
      · obtain rfl : k = d+1 := by omega
        exact hout

end TrCirc
```
