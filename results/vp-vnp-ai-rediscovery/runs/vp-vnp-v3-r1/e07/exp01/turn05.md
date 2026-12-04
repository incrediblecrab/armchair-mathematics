```lean
abbrev TrInst (V : Type) (t : ℕ) := Option V ⊕ (Bool × Fin t × Fin t)

def trEval {R V : Type} [CommSemiring R] {t : ℕ} (u : TrInst V t)
    (a : R) (v : Fin t → MvPolynomial V R) : MvPolynomial V R :=
  match u with
  | .inl none => C a
  | .inl (some x) => X x
  | .inr (false,i,j) => v i + v j
  | .inr (true,i,j) => v i * v j

noncomputable def trRhs {R V : Type} [CommSemiring R] {t : ℕ} (u : TrInst V t)
    (a : R) (v : Fin t → (V →₀ ℕ) → R) (m : V →₀ ℕ) : R := by
  classical
  exact match u with
  | .inl none => if 0 = m then a else 0
  | .inl (some x) => if Finsupp.single x 1 = m then 1 else 0
  | .inr (false,i,j) => v i m + v j m
  | .inr (true,i,j) =>
    ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m, v i ab.1 * v j ab.2

theorem trEval_coeff {R V : Type} [CommSemiring R] {t : ℕ} (u : TrInst V t)
    (a : R) (v : Fin t → MvPolynomial V R) (m : V →₀ ℕ) :
    (trEval u a v).coeff m = trRhs u a (fun i n => (v i).coeff n) m := by
  classical
  rcases u with (_ | x) | ⟨b,i,j⟩
  · simp [trEval, trRhs, coeff_C]
  · simp [trEval, trRhs, coeff_X]
  · cases b <;> simp [trEval, trRhs, coeff_add, coeff_mul]

theorem trRhs_map {R S V : Type} [CommSemiring R] [CommSemiring S] {t : ℕ}
    (f : R →+* S) (u : TrInst V t) (a : R) (v : Fin t → (V →₀ ℕ) → R) (m : V →₀ ℕ) :
    f (trRhs u a v m) = trRhs u (f a) (fun i n => f (v i n)) m := by
  classical
  rcases u with (_ | x) | ⟨b,i,j⟩
  · simp [trRhs, apply_ite]
  · simp [trRhs, apply_ite]
  · cases b <;> simp [trRhs, map_sum]

theorem trRhs_congr {R V : Type} [CommSemiring R] {t : ℕ} (u : TrInst V t)
    (a : R) (v w : Fin t → (V →₀ ℕ) → R) (m : V →₀ ℕ)
    (h : ∀ i n, Finsupp.degree n ≤ Finsupp.degree m → v i n = w i n) :
    trRhs u a v m = trRhs u a w m := by
  classical
  rcases u with (_ | x) | ⟨b,i,j⟩
  · rfl
  · rfl
  · cases b with
    | false => simp [trRhs, h _ _ le_rfl]
    | true =>
      apply Finset.sum_congr rfl
      intro ab hab
      have he : ab.1 + ab.2 = m := by simpa using hab
      have hd : Finsupp.degree ab.1 + Finsupp.degree ab.2 = Finsupp.degree m := by
        simpa using congrArg (fun x : V →₀ ℕ => Finsupp.degree x) he
      rw [h i _ (by omega), h j _ (by omega)]

def trLegal {R V : Type} [CommSemiring R] (l : ℕ → MvPolynomial V R) (i : ℕ)
    (p : MvPolynomial V R) : Prop :=
  (∃ x, p = X x) ∨ (∃ a, p = C a) ∨ (∃ j < i, ∃ k < i, p = l j + l k) ∨
    (∃ j < i, ∃ k < i, p = l j * l k)

theorem trLegal_iff {R V : Type} [CommSemiring R] (l : ℕ → MvPolynomial V R)
    (i : ℕ) (p : MvPolynomial V R) :
    trLegal l i p ↔ ∃ a : R, ∃ u : TrInst V i, p = trEval u a (fun j => l j.val) := by
  constructor
  · rintro (⟨x,h⟩ | ⟨a,h⟩ | ⟨j,hj,k,hk,h⟩ | ⟨j,hj,k,hk,h⟩)
    · exact ⟨0, .inl (some x), h⟩
    · exact ⟨a, .inl none, h⟩
    · exact ⟨0, .inr (false,⟨j,hj⟩,⟨k,hk⟩), h⟩
    · exact ⟨0, .inr (true,⟨j,hj⟩,⟨k,hk⟩), h⟩
  · rintro ⟨a,u,h⟩
    rcases u with (_ | x) | ⟨b,j,k⟩
    · exact Or.inr (Or.inl ⟨a,h⟩)
    · exact Or.inl ⟨x,h⟩
    · cases b with
      | false => exact Or.inr (Or.inr (Or.inl ⟨j.val,j.isLt,k.val,k.isLt,h⟩))
      | true => exact Or.inr (Or.inr (Or.inr ⟨j.val,j.isLt,k.val,k.isLt,h⟩))

def trGate {R V : Type} [CommSemiring R] (u : ∀ i, TrInst V i) (a : ℕ → R)
    (i : ℕ) : MvPolynomial V R :=
  trEval (u i) (a i) (fun j => trGate u a j.val)
termination_by i
decreasing_by exact j.isLt

def trPrev {s : ℕ} (i : Fin s) (j : Fin i.val) : Fin s :=
  ⟨j.val,j.isLt.trans i.isLt⟩

def TrAccept {R V : Type} [CommSemiring R] (p : MvPolynomial V R) (s d : ℕ) : Prop :=
  ∃ (z : Fin s → (V →₀ ℕ) → R) (a : Fin s → R),
    (∀ i, ∃ u : TrInst V i.val, ∀ m, Finsupp.degree m ≤ d →
      z i m = trRhs u (a i) (fun j => z (trPrev i j)) m) ∧
    ∃ o, ∀ m, Finsupp.degree m ≤ d → z o m = p.coeff m

theorem trAccept_iff {R V : Type} [CommSemiring R] (p : MvPolynomial V R) (s d : ℕ) :
    TrAccept p s d ↔ ∃ q : MvPolynomial V R, Computes q s ∧
      ∀ m, Finsupp.degree m ≤ d → q.coeff m = p.coeff m := by
  classical
  constructor
  · rintro ⟨z,a,hs,o,ho⟩
    choose ops hops using hs
    let u (i : ℕ) : TrInst V i := if h : i < s then ops ⟨i,h⟩ else .inl none
    let sc (i : ℕ) : R := if h : i < s then a ⟨i,h⟩ else 0
    let l := trGate u sc
    have gate (i : Fin s) : l i.val = trEval (ops i) (a i) (fun j => l j.val) := by
      change trGate u sc i.val = _
      rw [trGate]
      simp [u, sc, i.isLt, l]
    have coeffOk (t : ℕ) (ht : t < s) : ∀ m, Finsupp.degree m ≤ d →
        (l t).coeff m = z ⟨t,ht⟩ m := by
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro m hm
        let i : Fin s := ⟨t,ht⟩
        change (l i.val).coeff m = z i m
        rw [gate i, trEval_coeff, hops i m hm]
        apply trRhs_congr
        intro j n hn
        exact ih j.val j.isLt (j.isLt.trans ht) n (hn.trans hm)
    refine ⟨l o.val, ⟨l, ?_, o.val, o.isLt, rfl⟩, fun m hm =>
      (coeffOk o.val o.isLt m hm).trans (ho m hm)⟩
    intro i hi
    exact (trLegal_iff l i (l i)).mpr ⟨a ⟨i,hi⟩, ops ⟨i,hi⟩, gate ⟨i,hi⟩⟩
  · rintro ⟨q, ⟨l,hl,o,ho,he⟩, hout⟩
    have spec (i : Fin s) := (trLegal_iff l i.val (l i.val)).mp (hl i.val i.isLt)
    choose a u hu using spec
    refine ⟨fun i m => (l i.val).coeff m, a, ?_, ⟨o,ho⟩, ?_⟩
    · intro i
      refine ⟨u i, fun m _ => ?_⟩
      exact (congrArg (fun v : MvPolynomial V R => v.coeff m) (hu i)).trans
        (trEval_coeff _ _ _ _)
    · intro m hm
      simpa only [he] using hout m hm
```
