```lean
private def pkLegal {F U : Type} [CommSemiring F] (l : ℕ → MvPolynomial U F)
    (k : ℕ) (p : MvPolynomial U F) : Prop :=
  (∃ v, p = X v) ∨ (∃ c, p = C c) ∨
    (∃ i < k, ∃ j < k, p = l i + l j) ∨ (∃ i < k, ∃ j < k, p = l i * l j)

private theorem pkTransfer {F U : Type} [CommSemiring F] {l l' : ℕ → MvPolynomial U F}
    {k : ℕ} {p : MvPolynomial U F} (he : ∀ i < k, l' i = l i)
    (h : pkLegal l k p) : pkLegal l' k p := by
  rcases h with h | h | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simpa only [he i hi, he j hj] using h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simpa only [he i hi, he j hj] using h⟩))

private structure PkTape (F U : Type) [CommSemiring F] where
  len : ℕ
  l : ℕ → MvPolynomial U F
  ok : ∀ k < len, pkLegal l k (l k)

private def PkTape.Has {F U : Type} [CommSemiring F] (t : PkTape F U)
    (p : MvPolynomial U F) := ∃ i < t.len, t.l i = p

private def PkTape.Keeps {F U : Type} [CommSemiring F] (t u : PkTape F U) :=
  ∀ {p}, t.Has p → u.Has p

private def pkStep {F U : Type} [CommSemiring F] (t : PkTape F U)
    (n : ℕ) (p : MvPolynomial U F) :=
  ∃ u : PkTape F U, u.len ≤ t.len + n ∧ t.Keeps u ∧ u.Has p

private theorem pkOne {F U : Type} [CommSemiring F] {t : PkTape F U}
    {p : MvPolynomial U F} (hp : pkLegal t.l t.len p) : pkStep t 1 p := by
  let l' : ℕ → MvPolynomial U F := fun i => if i < t.len then t.l i else p
  have old (i : ℕ) (hi : i < t.len) : l' i = t.l i := if_pos hi
  have last : l' t.len = p := if_neg (Nat.lt_irrefl _)
  let u : PkTape F U := {
    len := t.len + 1
    l := l'
    ok := by
      intro k hk
      by_cases h : k < t.len
      · rw [old k h]
        exact pkTransfer (fun i hi => old i (hi.trans h)) (t.ok k h)
      · have he : k = t.len := by omega
        subst k
        rw [last]
        exact pkTransfer old hp }
  refine ⟨u, le_rfl, ?_, t.len, Nat.lt_succ_self _, last⟩
  rintro q ⟨i, hi, he⟩
  exact ⟨i, Nat.lt_succ_of_lt hi, (old i hi).trans he⟩

private theorem pkVar {F U : Type} [CommSemiring F] (t : PkTape F U) (x : U) :
    pkStep t 1 (X x) := pkOne (Or.inl ⟨x, rfl⟩)

private theorem pkConst {F U : Type} [CommSemiring F] (t : PkTape F U) (c : F) :
    pkStep t 1 (C c) := pkOne (Or.inr (Or.inl ⟨c, rfl⟩))

private theorem pkAdd {F U : Type} [CommSemiring F] (t : PkTape F U)
    {x y : MvPolynomial U F} (hx : t.Has x) (hy : t.Has y) : pkStep t 1 (x + y) := by
  obtain ⟨i, hi, hix⟩ := hx
  obtain ⟨j, hj, hjy⟩ := hy
  exact pkOne (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rw [hix, hjy]⟩)))

private theorem pkMul {F U : Type} [CommSemiring F] (t : PkTape F U)
    {x y : MvPolynomial U F} (hx : t.Has x) (hy : t.Has y) : pkStep t 1 (x * y) := by
  obtain ⟨i, hi, hix⟩ := hx
  obtain ⟨j, hj, hjy⟩ := hy
  exact pkOne (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rw [hix, hjy]⟩)))

private theorem pkRead {F U : Type} [CommSemiring F] {t : PkTape F U}
    {p : MvPolynomial U F} (hp : t.Has p) {s : ℕ} (hs : t.len ≤ s) : Computes p s := by
  let l' : ℕ → MvPolynomial U F := fun i => if i < t.len then t.l i else C (0 : F)
  have old (i : ℕ) (hi : i < t.len) : l' i = t.l i := if_pos hi
  obtain ⟨i, hi, he⟩ := hp
  refine ⟨l', ?_, i, hi.trans_le hs, (old i hi).trans he⟩
  intro k _
  change pkLegal l' k (l' k)
  by_cases hk : k < t.len
  · rw [old k hk]
    exact pkTransfer (fun j hj => old j (hj.trans hk)) (t.ok k hk)
  · exact Or.inr (Or.inl ⟨0, if_neg hk⟩)

private theorem pkEval {F V U : Type} [CommSemiring F] (t : PkTape F U)
    (u : V → MvPolynomial U F) (hu : ∀ x, t.Has (u x) ∨ ∃ y, u x = X y)
    {g : MvPolynomial V F} {s : ℕ} (hg : Computes g s) :
    pkStep t s (aeval u g) := by
  obtain ⟨l, hl, o, ho, hout⟩ := hg
  have builds (k : ℕ) (hk : k ≤ s) : ∃ v : PkTape F U,
      v.len ≤ t.len + k ∧ t.Keeps v ∧ ∀ i < k, v.Has (aeval u (l i)) := by
    induction k with
    | zero =>
      refine ⟨t, by omega, fun {_} h => h, ?_⟩
      intro i hi
      omega
    | succ k ih =>
      have hks : k < s := by omega
      obtain ⟨v, lv, ev, hv⟩ := ih hks.le
      have step : pkStep v 1 (aeval u (l k)) := by
        rcases hl k hks with ⟨x, hx⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
        · rw [hx, aeval_X]
          rcases hu x with h | ⟨y, hy⟩
          · exact ⟨v, by omega, fun {_} hh => hh, ev h⟩
          · rw [hy]
            exact pkVar v y
        · simpa [hc] using pkConst v c
        · rw [he, map_add]
          exact pkAdd v (hv i hi) (hv j hj)
        · rw [he, map_mul]
          exact pkMul v (hv i hi) (hv j hj)
      obtain ⟨w, lw, ew, hw⟩ := step
      refine ⟨w, by omega, fun {_} h => ew (ev h), ?_⟩
      intro i hi
      by_cases h : i < k
      · exact ew (hv i h)
      · have h' : i = k := by omega
        simpa only [h'] using hw
  obtain ⟨v, lv, ev, hv⟩ := builds s le_rfl
  exact ⟨v, lv, ev, hout ▸ hv o ho⟩

private theorem pkPowers {F U : Type} [CommSemiring F] (t : PkTape F U)
    {z : MvPolynomial U F} (h0 : t.Has 0) (h1 : t.Has 1) (hz : t.Has z) (d : ℕ) :
    ∃ v : PkTape F U, v.len ≤ t.len + 2*d ∧ t.Keeps v ∧
      v.Has (z^d) ∧ v.Has (∑ j ∈ Finset.range d, z^j) := by
  induction d with
  | zero =>
    exact ⟨t, by omega, fun {_} h => h, by simpa using h1, by simpa using h0⟩
  | succ k ih =>
    obtain ⟨u, lu, eu, hp, hs⟩ := ih
    obtain ⟨v, lv, ev, ha⟩ := pkAdd u hs hp
    obtain ⟨w, lw, ew, hm⟩ := pkMul v (ev hp) (ev (eu hz))
    exact ⟨w, by omega, fun {_} h => ew (ev (eu h)), by simpa only [pow_succ] using hm,
      by simpa only [Finset.sum_range_succ] using ew ha⟩

theorem computes_booleanSum_packed_input {F V : Type} [CommSemiring F]
    {r s : ℕ} (d : ℕ) {g : MvPolynomial (V ⊕ Fin r) F} (hg : Computes g s) :
    let b := 2*d + 2
    let T : MvPolynomial (Option V) F := X none
    let Y : ℕ → MvPolynomial (Option V) F := fun i => T ^ (b^i)
    let H : MvPolynomial (Option V) F → MvPolynomial (Option V) F :=
      fun z => (∑ j ∈ Finset.range d, z^j) + (z^d + z^d)
    Computes
      (aeval (Sum.elim (fun x : V => X (some x)) (fun i : Fin r => Y i.val)) g *
        ∏ i ∈ Finset.range r, H (Y i))
      (s + r*(2*d + 5) + 4) := by
  intro b T Y H
  let nil : PkTape F (Option V) := ⟨0, fun _ => 0, by intro k hk; omega⟩
  obtain ⟨a0, la0, _, hc0⟩ := pkConst nil (0 : F)
  obtain ⟨a1, la1, ea1, hc1⟩ := pkConst a0 (1 : F)
  obtain ⟨t, lt, et, hT⟩ := pkVar a1 (none : Option V)
  have linit : t.len ≤ 3 := by dsimp [nil] at la0; omega
  have h0 : t.Has 0 := et (ea1 (by simpa using hc0))
  have h1 : t.Has 1 := et (by simpa using hc1)
  have builds (i : ℕ) : ∃ u : PkTape F (Option V),
      u.len ≤ t.len + i*(2*d+5) ∧ t.Keeps u ∧ u.Has (Y i) ∧
      (∀ j < i, u.Has (Y j)) ∧ u.Has (∏ j ∈ Finset.range i, H (Y j)) := by
    induction i with
    | zero =>
      refine ⟨t, by simp, fun {_} h => h, ?_, ?_, by simpa using h1⟩
      · simpa [Y, T] using hT
      · intro j hj
        omega
    | succ i ih =>
      obtain ⟨u, lu, eu, hcur, hprev, hprod⟩ := ih
      obtain ⟨v, lv, ev, hp, hs⟩ := pkPowers u (eu h0) (eu h1) hcur d
      obtain ⟨a, la, ea, ha⟩ := pkAdd v hp hp
      obtain ⟨c, lc, ec, hc⟩ := pkAdd a (ea hs) ha
      obtain ⟨k, lk, ek, hk⟩ := pkMul c (ec (ea (ev hprod))) hc
      obtain ⟨w, lw, ew, hw⟩ := pkMul k (ek (ec (ea hp))) (ek (ec (ea (ev hcur))))
      obtain ⟨m, lm, em, hm⟩ := pkMul w hw hw
      have old : u.Keeps m := fun {_} h => em (ew (ek (ec (ea (ev h)))))
      refine ⟨m, ?_, fun {_} h => old (eu h), ?_, ?_, ?_⟩
      · rw [Nat.succ_mul]
        omega
      · have hn : Y (i+1) = (Y i ^ d * Y i) * (Y i ^ d * Y i) := by
          calc
            _ = Y i ^ b := by simp only [Y, pow_succ b i, pow_mul]
            _ = _ := by
              rw [show b = (d+1)+(d+1) by dsimp [b]; omega, pow_add, pow_succ]
        rw [hn]
        exact hm
      · intro j hj
        by_cases hji : j < i
        · exact old (hprev j hji)
        · have he : j = i := by omega
          subst j
          exact old hcur
      · simpa only [Finset.prod_range_succ, H] using em (ew hk)
  obtain ⟨v, lv, _, _, hall, hK⟩ := builds r
  let u : V ⊕ Fin r → MvPolynomial (Option V) F :=
    Sum.elim (fun x => X (some x)) (fun i => Y i.val)
  have hu : ∀ x, v.Has (u x) ∨ ∃ y, u x = X y := by
    rintro (x | i)
    · exact Or.inr ⟨some x, rfl⟩
    · exact Or.inl (hall i.val i.isLt)
  obtain ⟨q, lq, eq, hq⟩ := pkEval v u hu hg
  obtain ⟨w, lw, _, hw⟩ := pkMul q hq (eq hK)
  exact pkRead hw (by omega)
```
