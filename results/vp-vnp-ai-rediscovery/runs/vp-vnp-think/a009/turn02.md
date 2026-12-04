```lean
private def diagGate {R V : Type} [CommSemiring R]
    (l : ℕ → MvPolynomial V R) (k : ℕ) (p : MvPolynomial V R) : Prop :=
  (∃ v : V, p = X v) ∨ (∃ c : R, p = C c) ∨
  (∃ i < k, ∃ j < k, p = l i + l j) ∨ (∃ i < k, ∃ j < k, p = l i * l j)

private theorem diagGate_congr {R V : Type} [CommSemiring R]
    {l l' : ℕ → MvPolynomial V R} {k : ℕ} {p : MvPolynomial V R}
    (h : ∀ i < k, l' i = l i) (hp : diagGate l k p) : diagGate l' k p := by
  rcases hp with hx | hc | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simpa only [h i hi, h j hj] using he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simpa only [h i hi, h j hj] using he⟩))

private structure DiagTape (R V : Type) [CommSemiring R] where
  size : ℕ
  val : ℕ → MvPolynomial V R
  valid : ∀ k < size, diagGate val k (val k)

private def diagAvail {R V : Type} [CommSemiring R] (T : DiagTape R V) :
    Set (MvPolynomial V R) := {p | ∃ i < T.size, T.val i = p}

private theorem diagEmit {R V : Type} [CommSemiring R]
    (T : DiagTape R V) {p : MvPolynomial V R} (hp : diagGate T.val T.size p) :
    ∃ U : DiagTape R V, U.size = T.size + 1 ∧
      diagAvail T ⊆ diagAvail U ∧ p ∈ diagAvail U := by
  let l := fun i => if i < T.size then T.val i else p
  have hold : ∀ i < T.size, l i = T.val i := fun _ hi => if_pos hi
  have hlast : l T.size = p := if_neg (Nat.lt_irrefl _)
  let U : DiagTape R V := {
    size := T.size + 1
    val := l
    valid := by
      intro k hk
      by_cases h : k < T.size
      · rw [hold k h]
        exact diagGate_congr (fun i hi => hold i (hi.trans h)) (T.valid k h)
      · have he : k = T.size := by omega
        subst k
        rw [hlast]
        exact diagGate_congr hold hp }
  refine ⟨U, rfl, ?_, T.size, Nat.lt_succ_self _, hlast⟩
  rintro q ⟨i, hi, he⟩
  exact ⟨i, hi.trans (Nat.lt_succ_self _), (hold i hi).trans he⟩

private theorem diagAdd {R V : Type} [CommSemiring R] {T : DiagTape R V}
    {a b : MvPolynomial V R} (ha : a ∈ diagAvail T) (hb : b ∈ diagAvail T) :
    diagGate T.val T.size (a + b) := by
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩))

private theorem diagMul {R V : Type} [CommSemiring R] {T : DiagTape R V}
    {a b : MvPolynomial V R} (ha : a ∈ diagAvail T) (hb : b ∈ diagAvail T) :
    diagGate T.val T.size (a * b) := by
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩))

private theorem diagDot {R V J : Type} [CommSemiring R]
    (T : DiagTape R V) (t : Finset J) (a b : J → MvPolynomial V R)
    (ha : ∀ j ∈ t, a j ∈ diagAvail T) (hb : ∀ j ∈ t, b j ∈ diagAvail T) :
    ∃ U : DiagTape R V, U.size ≤ T.size + (1 + t.card * 2) ∧
      diagAvail T ⊆ diagAvail U ∧ (∑ j ∈ t, a j * b j) ∈ diagAvail U := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨U, hn, he, hz⟩ := diagEmit T (p := C (0 : R)) (Or.inr (Or.inl ⟨0, rfl⟩))
    exact ⟨U, by simp [hn], he, by simpa using hz⟩
  | @insert j t hj ih =>
    obtain ⟨U, hu, hTU, hs⟩ := ih
      (fun i hi => ha i (Finset.mem_insert.mpr (Or.inr hi)))
      (fun i hi => hb i (Finset.mem_insert.mpr (Or.inr hi)))
    obtain ⟨B, hB, hUB, hm⟩ := diagEmit U (diagMul
      (hTU (ha j (Finset.mem_insert_self _ _))) (hTU (hb j (Finset.mem_insert_self _ _))))
    obtain ⟨Q, hQ, hBQ, hq⟩ := diagEmit B (diagAdd hm (hUB hs))
    refine ⟨Q, ?_, hTU.trans (hUB.trans hBQ), ?_⟩
    · rw [Finset.card_insert_of_notMem hj]
      omega
    · simpa only [Finset.sum_insert hj] using hq

private theorem diagFinish {R V : Type} [CommSemiring R]
    (T : DiagTape R V) {s : ℕ} (hs : T.size ≤ s)
    {p : MvPolynomial V R} (hp : p ∈ diagAvail T) : Computes p s := by
  let l := fun i => if i < T.size then T.val i else C (0 : R)
  have hold : ∀ i < T.size, l i = T.val i := fun _ hi => if_pos hi
  obtain ⟨i, hi, he⟩ := hp
  refine ⟨l, ?_, i, hi.trans_le hs, (hold i hi).trans he⟩
  intro k hk
  change diagGate l k (l k)
  by_cases h : k < T.size
  · rw [hold k h]
    exact diagGate_congr (fun j hj => hold j (hj.trans h)) (T.valid k h)
  · exact Or.inr (Or.inl ⟨0, if_neg h⟩)

private theorem diagCoeffCircuit {R V W : Type} [CommSemiring R]
    (D : MvPolynomial W R →+* Polynomial (MvPolynomial V R))
    (dx : ∀ (w : W) (i : ℕ), (∃ v : V, (D (X w)).coeff i = X v) ∨
      (∃ c : R, (D (X w)).coeff i = C c))
    (dc : ∀ (a : R) (i : ℕ), ∃ c : R, (D (C a)).coeff i = C c)
    (d : ℕ) {p : MvPolynomial W R} {s : ℕ} (hp : Computes p s) :
    Computes ((D p).coeff d) (s * ((d + 1) * (1 + (d + 1) * 2))) := by
  classical
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let b := 1 + (d + 1) * 2
  let m := (d + 1) * b
  have build (n : ℕ) (hn : n ≤ s) :
      ∃ T : DiagTape R V, T.size ≤ n * m ∧
        ∀ a < n, ∀ i ≤ d, (D (l a)).coeff i ∈ diagAvail T := by
    induction n with
    | zero =>
      let T : DiagTape R V := {
        size := 0, val := fun _ => 0, valid := by intro j hj; omega }
      exact ⟨T, by simp [T], by intro a ha; omega⟩
    | succ n ih =>
      obtain ⟨T, hT, hs⟩ := ih (by omega)
      have step (i : ℕ) (hi : i ≤ d) (U : DiagTape R V) (hTU : diagAvail T ⊆ diagAvail U) :
          ∃ Q : DiagTape R V, Q.size ≤ U.size + b ∧
            diagAvail U ⊆ diagAvail Q ∧ (D (l n)).coeff i ∈ diagAvail Q := by
        have cheap (hg : diagGate U.val U.size ((D (l n)).coeff i)) :
            ∃ Q : DiagTape R V, Q.size ≤ U.size + b ∧
              diagAvail U ⊆ diagAvail Q ∧ (D (l n)).coeff i ∈ diagAvail Q := by
          obtain ⟨Q, hQ, he, hv⟩ := diagEmit U hg
          exact ⟨Q, by dsimp [b]; omega, he, hv⟩
        rcases hl n (by omega) with
          ⟨w, hw⟩ | ⟨c, hc⟩ | ⟨a, ha, z, hz, he⟩ | ⟨a, ha, z, hz, he⟩
        · apply cheap
          rw [hw]
          exact (dx w i).elim Or.inl (fun h => Or.inr (Or.inl h))
        · apply cheap
          rw [hc]
          exact Or.inr (Or.inl (dc c i))
        · apply cheap
          rw [he, map_add, Polynomial.coeff_add]
          exact diagAdd (hTU (hs a ha i hi)) (hTU (hs z hz i hi))
        · rw [he, map_mul, Polynomial.coeff_mul]
          have dot (t : Finset (ℕ × ℕ)) (ht : ∀ j ∈ t, j.1 + j.2 = i)
              (hc : t.card ≤ i + 1) :
              ∃ Q : DiagTape R V, Q.size ≤ U.size + b ∧
                diagAvail U ⊆ diagAvail Q ∧
                (∑ j ∈ t, (D (l a)).coeff j.1 * (D (l z)).coeff j.2) ∈ diagAvail Q := by
            have cut (j : ℕ × ℕ) (hj : j ∈ t) : j.1 ≤ d ∧ j.2 ≤ d := by
              have := ht j hj
              omega
            obtain ⟨Q, hQ, hUQ, hv⟩ := diagDot U t
              (fun j => (D (l a)).coeff j.1) (fun j => (D (l z)).coeff j.2)
              (fun j hj => hTU (hs a ha _ (cut j hj).1))
              (fun j hj => hTU (hs z hz _ (cut j hj).2))
            exact ⟨Q, by dsimp [b]; omega, hUQ, hv⟩
          apply dot
          · intro j hj
            first | simpa using hj | exact?
          · first | simp | exact?
      have row (t : ℕ) (ht : t ≤ d + 1) :
          ∃ U : DiagTape R V, U.size ≤ T.size + t * b ∧
            diagAvail T ⊆ diagAvail U ∧ ∀ i < t, (D (l n)).coeff i ∈ diagAvail U := by
        induction t with
        | zero => exact ⟨T, by simp, fun _ h => h, by intro i hi; omega⟩
        | succ t ih' =>
          obtain ⟨U, hU, hTU, hvals⟩ := ih' (by omega)
          obtain ⟨Q, hQ, hUQ, hq⟩ := step t (by omega) U hTU
          refine ⟨Q, ?_, hTU.trans hUQ, ?_⟩
          · rw [Nat.succ_mul]
            omega
          · intro i hi
            by_cases h : i < t
            · exact hUQ (hvals i h)
            · have he : i = t := by omega
              simpa only [he] using hq
      obtain ⟨U, hU, hTU, hvals⟩ := row (d + 1) le_rfl
      refine ⟨U, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact hU.trans (Nat.add_le_add_right hT _)
      · intro a ha i hi
        by_cases h : a < n
        · exact hTU (hs a h i hi)
        · have he : a = n := by omega
          subst a
          exact hvals i (by omega)
  obtain ⟨T, hT, hvals⟩ := build s le_rfl
  apply diagFinish T hT
  rw [← hout]
  exact hvals k hk d le_rfl

theorem computes_sum_of_single_boolean_interpolant {V : Type} {r s : ℕ}
    (f : (Fin r → Bool) → MvPolynomial V (ZMod 2))
    (h : Computes
      (∑ e : Fin r → Bool, rename (Sum.inl : V → V ⊕ Fin r) (f e) *
        ∏ i : Fin r, (X (Sum.inr i) + C (if e i then (0 : ZMod 2) else 1))) s) :
    Computes (∑ e, f e) (s * ((r + 1) * (1 + (r + 1) * 2))) := by
  classical
  let D : MvPolynomial (V ⊕ Fin r) (ZMod 2) →+* Polynomial (MvPolynomial V (ZMod 2)) :=
    MvPolynomial.eval₂Hom
      (Polynomial.C.comp (MvPolynomial.C : ZMod 2 →+* MvPolynomial V (ZMod 2)))
      (Sum.elim (fun v => Polynomial.C (X v)) (fun _ => Polynomial.X))
  have dx (w : V ⊕ Fin r) (n : ℕ) :
      (∃ v : V, (D (X w)).coeff n = X v) ∨
      (∃ c : ZMod 2, (D (X w)).coeff n = C c) := by
    cases w with
    | inl v =>
      cases n with
      | zero => exact Or.inl ⟨v, by simp [D]⟩
      | succ n => exact Or.inr ⟨0, by simp [D]⟩
    | inr i =>
      by_cases hn : n = 1
      · subst n
        exact Or.inr ⟨1, by simp [D]⟩
      · exact Or.inr ⟨0, by simp [D, Polynomial.coeff_X, Ne.symm hn]⟩
  have dc (a : ZMod 2) (n : ℕ) : ∃ c : ZMod 2, (D (C a)).coeff n = C c := by
    cases n with
    | zero => exact ⟨a, by simp [D]⟩
    | succ n => exact ⟨0, by simp [D]⟩
  have ren (p : MvPolynomial V (ZMod 2)) :
      D (rename (Sum.inl : V → V ⊕ Fin r) p) = Polynomial.C p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [D]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v hp =>
      have hx : D (rename (Sum.inl : V → V ⊕ Fin r) (X v)) = Polynomial.C (X v) := by
        simp [D]
      simp only [map_mul, hp, hx]
  let g (e : Fin r → Bool) (i : Fin r) : Polynomial (MvPolynomial V (ZMod 2)) :=
    Polynomial.X + Polynomial.C (C (if e i then (0 : ZMod 2) else 1))
  have fac (e : Fin r → Bool) (i : Fin r) :
      D (X (Sum.inr i) + C (if e i then (0 : ZMod 2) else 1)) = g e i := by
    cases hb : e i <;> simp [D, g, hb]
  have top (e : Fin r → Bool) : (∏ i, g e i).coeff r = 1 := by
    have hm (i : Fin r) : (g e i).Monic := Polynomial.monic_X_add_C _
    have hg (i : Fin r) : (g e i).natDegree = 1 := Polynomial.natDegree_X_add_C _
    have deg (t : Finset (Fin r)) :
        (∏ i ∈ t, g e i).natDegree = t.card ∧ (∏ i ∈ t, g e i).Monic := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih =>
        simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
        refine ⟨?_, (hm i).mul ih.2⟩
        rw [Polynomial.natDegree_mul (hm i).ne_zero ih.2.ne_zero, hg, ih.1]
        omega
    obtain ⟨hd, hmon⟩ := deg Finset.univ
    have hr : (∏ i, g e i).natDegree = r := by simpa using hd
    exact (congrArg (fun n => (∏ i, g e i).coeff n) hr.symm).trans hmon
  have sumc (t : Finset (Fin r → Bool)) :
      (∑ e ∈ t, Polynomial.C (f e) * ∏ i, g e i).coeff r = ∑ e ∈ t, f e := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert e t he ih =>
      simp only [Finset.sum_insert he, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        top, mul_one, ih]
  have result := diagCoeffCircuit D dx dc r h
  simpa only [map_sum, map_mul, ren, map_prod, fac, sumc] using result
```
