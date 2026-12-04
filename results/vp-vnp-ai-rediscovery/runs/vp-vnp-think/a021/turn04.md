```lean
namespace PathTransfer

variable {R V : Type} [CommSemiring R]

def pathWeight {Q : Type} (A : ℕ → Q → Q → MvPolynomial V R) :
    (n : ℕ) → Q → (Fin n → Q) → MvPolynomial V R
  | 0, _, _ => 1
  | n + 1, i, e => A n i (e 0) * pathWeight A n (e 0) (fun j => e j.succ)

private def splitPath (Q : Type) (n : ℕ) :
    (Fin (n + 1) → Q) ≃ Q × (Fin n → Q) where
  toFun e := (e 0, fun j => e j.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv e := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  right_inv := by
    rintro ⟨q, e⟩
    apply Prod.ext
    · simp
    · funext j
      simp

private theorem sum_path_succ {Q : Type} [Fintype Q]
    (A : ℕ → Q → Q → MvPolynomial V R) (n : ℕ) (i : Q) :
    (∑ e : Fin (n + 1) → Q, pathWeight A (n + 1) i e) =
      ∑ j : Q, A n i j * ∑ e : Fin n → Q, pathWeight A n j e := by
  classical
  let G := fun z : Q × (Fin n → Q) => A n i z.1 * pathWeight A n z.1 z.2
  calc
    _ = ∑ z : Q × (Fin n → Q), G z := (splitPath Q n).sum_comp G
    _ = _ := by simp only [Fintype.sum_prod_type, G, Finset.mul_sum]

private def seen (l : ℕ → MvPolynomial V R) (k : ℕ) : Set (MvPolynomial V R) :=
  {p | ∃ i < k, l i = p}

private def Gate (S : Set (MvPolynomial V R)) (p : MvPolynomial V R) : Prop :=
  (∃ v : V, p = X v) ∨ (∃ c : R, p = C c) ∨
    (∃ a ∈ S, ∃ b ∈ S, p = a + b) ∨ (∃ a ∈ S, ∃ b ∈ S, p = a * b)

private theorem gateMono {S T : Set (MvPolynomial V R)} (h : S ⊆ T)
    {p : MvPolynomial V R} : Gate S p → Gate T p := by
  rintro (hx | hc | ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩)
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨a, h ha, b, h hb, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, h ha, b, h hb, he⟩))

private structure Tape (R V : Type) [CommSemiring R] where
  len : ℕ
  line : ℕ → MvPolynomial V R
  ok : ∀ k < len, Gate (seen line k) (line k)

private def Tape.vals (t : Tape R V) := seen t.line t.len

private theorem finish (t : Tape R V) {p : MvPolynomial V R} (h : p ∈ t.vals) :
    Computes p t.len := by
  refine ⟨t.line, ?_, h⟩
  intro k hk
  rcases t.ok k hk with hx | hc | ⟨a, ⟨i, hi, rfl⟩, b, ⟨j, hj, rfl⟩, he⟩ |
    ⟨a, ⟨i, hi, rfl⟩, b, ⟨j, hj, rfl⟩, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, he⟩))

private theorem appendBlock (t : Tape R V) (l : ℕ → MvPolynomial V R) (m : ℕ)
    (hl : ∀ k < m, Gate (t.vals ∪ seen l k) (l k)) :
    ∃ u : Tape R V, u.len = t.len + m ∧ t.vals ⊆ u.vals ∧ seen l m ⊆ u.vals := by
  let f := fun i => if i < t.len then t.line i else l (i - t.len)
  have left (i : ℕ) (hi : i < t.len) : f i = t.line i := by simp [f, hi]
  have right (i : ℕ) : f (t.len + i) = l i := by
    simp [f, show ¬ t.len + i < t.len by omega]
  have old {k : ℕ} (hk : k ≤ t.len) : seen t.line k ⊆ seen f k := by
    rintro x ⟨i, hi, hx⟩
    exact ⟨i, hi, (left i (lt_of_lt_of_le hi hk)).trans hx⟩
  have both (k : ℕ) : t.vals ∪ seen l k ⊆ seen f (t.len + k) := by
    rintro x (⟨i, hi, hx⟩ | ⟨i, hi, hx⟩)
    · exact ⟨i, by omega, (left i hi).trans hx⟩
    · exact ⟨t.len + i, by omega, (right i).trans hx⟩
  let u : Tape R V :=
    { len := t.len + m
      line := f
      ok := by
        intro k hk
        by_cases h : k < t.len
        · rw [left k h]
          exact gateMono (old h.le) (t.ok k h)
        · have he : t.len + (k - t.len) = k := by omega
          have hh := gateMono (both (k - t.len)) (hl (k - t.len) (by omega))
          rw [← right (k - t.len), he] at hh
          exact hh }
  exact ⟨u, rfl, fun _ hx => both m (Or.inl hx), fun _ hx => both m (Or.inr hx)⟩

private def New (t : Tape R V) (cost : ℕ) (p : MvPolynomial V R) : Prop :=
  ∃ u : Tape R V, u.len = t.len + cost ∧ t.vals ⊆ u.vals ∧ p ∈ u.vals

private theorem snoc (t : Tape R V) {p : MvPolynomial V R} (h : Gate t.vals p) :
    New t 1 p := by
  have hs (k : ℕ) (_ : k < 1) : Gate (t.vals ∪ seen (fun _ => p) k) p :=
    gateMono (fun _ hx => Or.inl hx) h
  obtain ⟨u, hu, htu, hpu⟩ := appendBlock t (fun _ => p) 1 hs
  exact ⟨u, hu, htu, hpu ⟨0, by decide, rfl⟩⟩

private theorem loadRun (t : Tape R V) {p : MvPolynomial V R} {s : ℕ}
    (h : Computes p s) : New t s p := by
  obtain ⟨l, hl, o, ho, hout⟩ := h
  have hs (k : ℕ) (hk : k < s) : Gate (t.vals ∪ seen l k) (l k) := by
    rcases hl k hk with hx | hc | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl
        ⟨l i, Or.inr ⟨i, hi, rfl⟩, l j, Or.inr ⟨j, hj, rfl⟩, he⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨l i, Or.inr ⟨i, hi, rfl⟩, l j, Or.inr ⟨j, hj, rfl⟩, he⟩))
  obtain ⟨u, hu, htu, hlu⟩ := appendBlock t l s hs
  exact ⟨u, hu, htu, hlu ⟨o, ho, hout⟩⟩

private theorem plus (t : Tape R V) {a b : MvPolynomial V R}
    (ha : a ∈ t.vals) (hb : b ∈ t.vals) : New t 1 (a + b) :=
  snoc t (Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩)))

private theorem times (t : Tape R V) {a b : MvPolynomial V R}
    (ha : a ∈ t.vals) (hb : b ∈ t.vals) : New t 1 (a * b) :=
  snoc t (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩)))

private theorem accumulate {I : Type} (t : Tape R V) (T : Finset I)
    (f : I → MvPolynomial V R) (c : ℕ)
    (put : ∀ i (v : Tape R V), t.vals ⊆ v.vals → New v c (f i)) :
    New t (1 + T.card * (c + 1)) (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h : Gate t.vals (0 : MvPolynomial V R) := Or.inr (Or.inl ⟨0, by simp⟩)
    simpa using snoc t h
  | @insert a T ha ih =>
    obtain ⟨u, hu, htu, hsum⟩ := ih
    obtain ⟨v, hv, huv, hval⟩ := put a u htu
    obtain ⟨z, hz, hvz, htotal⟩ := plus v hval (huv hsum)
    refine ⟨z, ?_, fun _ hx => hvz (huv (htu hx)), ?_⟩
    · simp [hz, hv, hu, ha] <;> ring
    · simpa [ha] using htotal

private theorem tabulate {I : Type} (t : Tape R V) (T : Finset I)
    (f : I → MvPolynomial V R) (c : ℕ)
    (put : ∀ i (v : Tape R V), t.vals ⊆ v.vals → New v c (f i)) :
    ∃ u : Tape R V, u.len = t.len + T.card * c ∧ t.vals ⊆ u.vals ∧
      ∀ i ∈ T, f i ∈ u.vals := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨t, by simp, fun _ hx => hx, by simp⟩
  | @insert a T ha ih =>
    obtain ⟨v, hv, htv, hold⟩ := ih
    obtain ⟨u, hu, hvu, hnew⟩ := put a v htv
    refine ⟨u, ?_, fun _ hx => hvu (htv hx), ?_⟩
    · simp [hu, hv, ha] <;> ring
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hnew
      · exact hvu (hold j hj)

theorem computes_path_sum {Q : Type} [Fintype Q]
    (A : ℕ → Q → Q → MvPolynomial V R) (n s : ℕ)
    (hA : ∀ k < n, ∀ i j, Computes (A k i j) s) (i : Q) :
    Computes (∑ e : Fin n → Q, pathWeight A n i e)
      (1 + n * (Fintype.card Q * (1 + Fintype.card Q * (s + 2)))) := by
  classical
  have allStates (m : ℕ) (h : ∀ k < m, ∀ i j, Computes (A k i j) s) :
      ∃ t : Tape R V,
        t.len = 1 + m * (Fintype.card Q * (1 + Fintype.card Q * (s + 2))) ∧
        ∀ j : Q, (∑ e : Fin m → Q, pathWeight A m j e) ∈ t.vals := by
    induction m with
    | zero =>
      let b : Tape R V :=
        ⟨1, fun _ => 1, fun _ _ => Or.inr (Or.inl ⟨1, by simp⟩)⟩
      refine ⟨b, by simp [b], fun j => ⟨0, Nat.zero_lt_one, ?_⟩⟩
      simp [b, pathWeight]
    | succ m ih =>
      obtain ⟨t, ht, hold⟩ := ih (fun k hk => h k (by omega))
      let S := fun j : Q => ∑ e : Fin m → Q, pathWeight A m j e
      let row := fun a : Q => ∑ j : Q, A m a j * S j
      have put (a : Q) (v : Tape R V) (htv : t.vals ⊆ v.vals) :
          New v (1 + Fintype.card Q * (s + 2)) (row a) := by
        have entry (j : Q) (u : Tape R V) (hvu : v.vals ⊆ u.vals) :
            New u (s + 1) (A m a j * S j) := by
          obtain ⟨w, hw, huw, hcoef⟩ := loadRun u (h m (by omega) a j)
          obtain ⟨z, hz, hwz, hzval⟩ := times w hcoef (huw (hvu (htv (hold j))))
          exact ⟨z, by rw [hz, hw, Nat.add_assoc], fun _ hx => hwz (huw hx), hzval⟩
        simpa [row, Nat.add_assoc] using
          accumulate v Finset.univ (fun j => A m a j * S j) (s + 1) entry
      obtain ⟨u, hu, _, hout⟩ := tabulate t Finset.univ row _ put
      refine ⟨u, ?_, ?_⟩
      · simp [hu, ht, Nat.succ_mul, Nat.add_assoc]
      · intro j
        rw [sum_path_succ]
        exact hout j (Finset.mem_univ _)
  obtain ⟨t, ht, hout⟩ := allStates n hA
  simpa only [ht] using finish t (hout i)

end PathTransfer
```
