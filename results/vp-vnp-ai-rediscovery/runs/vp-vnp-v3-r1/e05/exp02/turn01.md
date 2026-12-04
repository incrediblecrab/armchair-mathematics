```lean
namespace DiagonalCircuit

variable {R V : Type} [CommSemiring R]

def Seen (l : ℕ → MvPolynomial V R) (n : ℕ) : Set (MvPolynomial V R) :=
  {p | ∃ i < n, l i = p}

def Gate (S : Set (MvPolynomial V R)) (p : MvPolynomial V R) : Prop :=
  (∃ v, p = X v) ∨ (∃ a, p = C a) ∨
    (∃ x ∈ S, ∃ y ∈ S, p = x + y) ∨ (∃ x ∈ S, ∃ y ∈ S, p = x * y)

def Good (S : Set (MvPolynomial V R)) (n : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R, (∀ k < n, Gate (Seen l k) (l k)) ∧ S ⊆ Seen l n

theorem Gate.mono {S T : Set (MvPolynomial V R)} {p} (h : Gate S p) (hst : S ⊆ T) :
    Gate T p := by
  rcases h with hx | hc | ⟨x, hx, y, hy, he⟩ | ⟨x, hx, y, hy, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨x, hst hx, y, hst hy, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, hst hx, y, hst hy, he⟩))

theorem Good.computes {S : Set (MvPolynomial V R)} {n p} (h : Good S n) (hp : p ∈ S) :
    Computes p n := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, ?_, hs hp⟩
  intro k hk
  rcases hl k hk with hx | hc | ⟨x, ⟨i, hi, rfl⟩, y, ⟨j, hj, rfl⟩, he⟩ |
    ⟨x, ⟨i, hi, rfl⟩, y, ⟨j, hj, rfl⟩, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, he⟩))

theorem Good.cut {S T : Set (MvPolynomial V R)} {n} (h : Good S n) (ht : T ⊆ S) :
    Good T n := by
  obtain ⟨l, hl, hs⟩ := h
  exact ⟨l, hl, ht.trans hs⟩

theorem good_empty : Good (∅ : Set (MvPolynomial V R)) 0 :=
  ⟨fun _ => 0, by simp, Set.empty_subset _⟩

theorem Good.push {S : Set (MvPolynomial V R)} {n p} (h : Good S n) (hp : Gate S p) :
    Good (insert p S) (n + 1) := by
  obtain ⟨l, hl, hs⟩ := h
  let l' : ℕ → MvPolynomial V R := fun i => if i = n then p else l i
  have he (i : ℕ) (hi : i < n) : l' i = l i := by simp [l', ne_of_lt hi]
  have hn : l' n = p := by simp [l']
  have inc (k : ℕ) (hk : k ≤ n) : Seen l k ⊆ Seen l' k := by
    rintro q ⟨i, hi, eq⟩
    exact ⟨i, hi, (he i (hi.trans_le hk)).trans eq⟩
  refine ⟨l', ?_, ?_⟩
  · intro k hk
    by_cases hkn : k = n
    · subst k
      rw [hn]
      exact hp.mono (hs.trans (inc n le_rfl))
    · have hlt : k < n := by omega
      rw [he k hlt]
      exact (hl k hlt).mono (inc k hlt.le)
  · intro q hq
    rcases hq with rfl | hq
    · exact ⟨n, by omega, hn⟩
    · obtain ⟨i, hi, eq⟩ := hs hq
      exact ⟨i, by omega, (he i hi).trans eq⟩

theorem Good.pad {S : Set (MvPolynomial V R)} {n m} (h : Good S n) (hm : n ≤ m) :
    Good S m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => exact h
  | succ d ih =>
    have h' := ih.push (p := C (0 : R)) (Or.inr (Or.inl ⟨0, rfl⟩))
    exact h'.cut (by intro q hq; exact Or.inr hq)

theorem Good.batch {S : Set (MvPolynomial V R)} {k} (h : Good S k)
    (p : ℕ → MvPolynomial V R) (m d : ℕ)
    (step : ∀ i < m, ∀ {T : Set (MvPolynomial V R)} {t : ℕ},
      S ⊆ T → Good T t → Good (insert (p i) T) (t + d)) :
    Good (S ∪ {q | ∃ i < m, p i = q}) (k + m * d) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    let T := S ∪ {q | ∃ i < m, p i = q}
    have hT : Good T (k + m * d) := ih (fun i hi => step i (by omega))
    have hs : S ⊆ T := by intro q hq; exact Or.inl hq
    have h' := step m (by omega) hs hT
    rw [Nat.succ_mul, ← Nat.add_assoc]
    apply h'.cut
    rintro q (hq | ⟨i, hi, eq⟩)
    · exact Or.inr (Or.inl hq)
    · by_cases him : i = m
      · subst i
        exact Or.inl eq.symm
      · exact Or.inr (Or.inr ⟨i, by omega, eq⟩)

theorem Good.dot {S : Set (MvPolynomial V R)} {k} (h : Good S k)
    {ι : Type} (t : Finset ι) (u v : ι → MvPolynomial V R)
    (hu : ∀ i ∈ t, u i ∈ S) (hv : ∀ i ∈ t, v i ∈ S) :
    Good (insert (∑ i ∈ t, u i * v i) S) (k + 1 + 2 * t.card) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using h.push (p := (0 : MvPolynomial V R)) (Or.inr (Or.inl ⟨0, by simp⟩))
  | @insert i t hi ih =>
    let z := ∑ j ∈ t, u j * v j
    have hz : Good (insert z S) (k + 1 + 2 * t.card) :=
      ih (fun j hj => hu j (by simp [hj])) (fun j hj => hv j (by simp [hj]))
    have hprod := hz.push (p := u i * v i) (Or.inr (Or.inr (Or.inr
      ⟨u i, Or.inr (hu i (by simp)), v i, Or.inr (hv i (by simp)), rfl⟩)))
    have hsum := hprod.push (p := u i * v i + z) (Or.inr (Or.inr (Or.inl
      ⟨u i * v i, Or.inl rfl, z, Or.inr (Or.inl rfl), rfl⟩)))
    have H : Good (insert (u i * v i + z) S) (k + 1 + 2 * t.card + 1 + 1) := by
      apply hsum.cut
      rintro q (eq | hq)
      · exact Or.inl eq
      · exact Or.inr (Or.inr (Or.inr hq))
    simpa [z, hi, Nat.mul_add, Nat.add_assoc] using H

theorem computes_coeff {W : Type}
    (φ : MvPolynomial W R →+* Polynomial (MvPolynomial V R))
    (hx : ∀ (w : W) (j : ℕ), Gate ∅ ((φ (X w)).coeff j))
    (hc : ∀ (a : R) (j : ℕ), Gate ∅ ((φ (C a)).coeff j))
    {f : MvPolynomial W R} {s : ℕ} (hf : Computes f s) (r : ℕ) :
    Computes ((φ f).coeff r) (s * ((r + 1) * (1 + 2 * (r + 1)))) := by
  classical
  obtain ⟨l, hl, out, hout, eout⟩ := hf
  let B (k : ℕ) : Set (MvPolynomial V R) :=
    {q | ∃ i < k, ∃ j ≤ r, (φ (l i)).coeff j = q}
  let d := 1 + 2 * (r + 1)
  let b := (r + 1) * d
  have all : ∀ k ≤ s, Good (B k) (k * b) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.zero_mul]
      apply (good_empty (R := R) (V := V)).cut
      rintro q ⟨i, hi, _⟩
      omega
    | succ k ih =>
      intro hk
      have h := ih (by omega)
      let p (j : ℕ) := (φ (l k)).coeff j
      have step (j : ℕ) (hj : j < r + 1) {T : Set (MvPolynomial V R)} {t : ℕ}
          (ht : B k ⊆ T) (hT : Good T t) : Good (insert (p j) T) (t + d) := by
        have one (g : Gate T (p j)) : Good (insert (p j) T) (t + d) :=
          (hT.push g).pad (by dsimp [d]; omega)
        have prev (i u : ℕ) (hi : i < k) (hu : u ≤ r) : (φ (l i)).coeff u ∈ T :=
          ht ⟨i, hi, u, hu, rfl⟩
        rcases hl k (by omega) with ⟨w, hw⟩ | ⟨a, ha⟩ |
          ⟨i, hi, i', hi', he⟩ | ⟨i, hi, i', hi', he⟩
        · apply one
          simpa only [p, hw] using (hx w j).mono (Set.empty_subset T)
        · apply one
          simpa only [p, ha] using (hc a j).mono (Set.empty_subset T)
        · apply one
          exact Or.inr (Or.inr (Or.inl ⟨_, prev i j hi (by omega),
            _, prev i' j hi' (by omega), by simp [p, he]⟩))
        · have hab (a : ℕ × ℕ) (ha : a ∈ Finset.antidiagonal j) : a.1 + a.2 = j := by
            simpa using ha
          have hd := hT.dot (Finset.antidiagonal j)
            (fun a => (φ (l i)).coeff a.1) (fun a => (φ (l i')).coeff a.2)
            (fun a ha => prev i a.1 hi (by have := hab a ha; omega))
            (fun a ha => prev i' a.2 hi' (by have := hab a ha; omega))
          dsimp only [p]
          rw [he, map_mul, Polynomial.coeff_mul]
          apply hd.pad
          have hcard : (Finset.antidiagonal j).card = j + 1 := by simp
          dsimp [d]
          omega
      have h' := h.batch p (r + 1) d step
      rw [Nat.succ_mul]
      apply h'.cut
      rintro q ⟨i, hi, j, hj, eq⟩
      by_cases hik : i = k
      · subst i
        exact Or.inr ⟨j, by omega, eq⟩
      · exact Or.inl ⟨i, by omega, j, hj, eq⟩
  apply (all s le_rfl).computes
  exact ⟨out, hout, r, le_rfl, by rw [eout]⟩

noncomputable def splitT (R V : Type) [CommSemiring R] :
    MvPolynomial (V ⊕ Unit) R →+* Polynomial (MvPolynomial V R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : R →+* MvPolynomial V R))
    (Sum.elim (fun v => Polynomial.C (X v)) (fun _ => Polynomial.X))

theorem computes_diagonal_coeff {H : MvPolynomial (V ⊕ Unit) R} {s : ℕ}
    (hH : Computes H s) (r : ℕ) :
    Computes (((splitT R V) H).coeff r) (s * ((r + 1) * (1 + 2 * (r + 1)))) := by
  apply computes_coeff (splitT R V) ?_ ?_ hH r
  · rintro (v | u) j
    · by_cases hj : j = 0
      · subst j
        exact Or.inl ⟨v, by simp [splitT]⟩
      · exact Or.inr (Or.inl ⟨0, by simp [splitT, Polynomial.coeff_C, hj, Ne.symm hj]⟩)
    · by_cases hj : j = 1
      · subst j
        exact Or.inr (Or.inl ⟨1, by simp [splitT]⟩)
      · exact Or.inr (Or.inl ⟨0, by simp [splitT, Polynomial.coeff_X, hj, Ne.symm hj]⟩)
  · intro a j
    by_cases hj : j = 0
    · subst j
      exact Or.inr (Or.inl ⟨a, by simp [splitT]⟩)
    · exact Or.inr (Or.inl ⟨0, by simp [splitT, Polynomial.coeff_C, hj, Ne.symm hj]⟩)

end DiagonalCircuit
```
