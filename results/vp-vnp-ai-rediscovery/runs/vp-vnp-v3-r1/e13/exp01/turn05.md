```lean
namespace BudgetQE

inductive Gate (V : Type) (n : ℕ) where
  | var (v : V)
  | scalar
  | add (i j : Fin n)
  | mul (i j : Fin n)
  deriving Fintype

abbrev Shape (V : Type) (s : ℕ) := (i : Fin s) → Gate V i.val

def prior {s : ℕ} (i : Fin s) (j : Fin i.val) : Fin s :=
  ⟨j.val, j.isLt.trans i.isLt⟩

def Gate.act {V R : Type} [CommSemiring R] {n : ℕ}
    (g : Gate V n) (x : V → R) (c : R) (a : Fin n → R) : R :=
  match g with
  | .var v => x v
  | .scalar => c
  | .add i j => a i + a j
  | .mul i j => a i * a j

def run {V R : Type} [CommSemiring R] {s : ℕ}
    (x : V → R) (c : Fin s → R) (sh : Shape V s) (i : Fin s) : R :=
  (sh i).act x (c i) (fun j => run x c sh (prior i j))
termination_by i.val
decreasing_by exact j.isLt

theorem run_step {V R : Type} [CommSemiring R] {s : ℕ}
    (x : V → R) (c : Fin s → R) (sh : Shape V s) (i : Fin s) :
    run x c sh i = (sh i).act x (c i) (fun j => run x c sh (prior i j)) := by
  rw [run]

theorem run_unique {V R : Type} [CommSemiring R] {s : ℕ}
    (x : V → R) (c : Fin s → R) (sh : Shape V s) (l : Fin s → R)
    (hl : ∀ i, l i = (sh i).act x (c i) (fun j => l (prior i j))) (i : Fin s) :
    run x c sh i = l i := by
  calc
    _ = (sh i).act x (c i) (fun j => run x c sh (prior i j)) := run_step ..
    _ = (sh i).act x (c i) (fun j => l (prior i j)) :=
      congrArg ((sh i).act x (c i))
        (funext fun j => run_unique x c sh l hl (prior i j))
    _ = l i := (hl i).symm
termination_by i.val
decreasing_by exact j.isLt

theorem computes_iff_run {V F : Type} [CommSemiring F] {s : ℕ}
    (p : MvPolynomial V F) :
    Computes p s ↔ ∃ (sh : Shape V s) (o : Fin s) (c : Fin s → F),
      run X (fun i => C (c i)) sh o = p := by
  classical
  constructor
  · rintro ⟨l, hl, o, ho, hp⟩
    have hex (i : Fin s) : ∃ (g : Gate V i.val) (a : F),
        l i = g.act X (C a) (fun j => l j.val) := by
      rcases hl i.val i.isLt with ⟨v, h⟩ | ⟨a, h⟩ |
        ⟨j, hj, k, hk, h⟩ | ⟨j, hj, k, hk, h⟩
      · exact ⟨.var v, 0, h⟩
      · exact ⟨.scalar, a, h⟩
      · exact ⟨.add ⟨j, hj⟩ ⟨k, hk⟩, 0, h⟩
      · exact ⟨.mul ⟨j, hj⟩ ⟨k, hk⟩, 0, h⟩
    choose sh c hc using hex
    exact ⟨sh, ⟨o, ho⟩, c,
      (run_unique X (fun i => C (c i)) sh (fun i => l i.val) hc ⟨o, ho⟩).trans hp⟩
  · rintro ⟨sh, o, c, hp⟩
    let a := run (X : V → MvPolynomial V F) (fun i => C (c i)) sh
    let l (k : ℕ) := if h : k < s then a ⟨k, h⟩ else 0
    have hl (i : Fin s) : l i.val = a i := by simp [l, i.isLt]
    refine ⟨l, ?_, o.val, o.isLt, (hl o).trans hp⟩
    intro k hk
    let i : Fin s := ⟨k, hk⟩
    have ht : l k = (sh i).act X (C (c i)) (fun j => l j.val) := by
      calc
        _ = a i := hl i
        _ = (sh i).act X (C (c i)) (fun j => a (prior i j)) := run_step ..
        _ = _ := congrArg ((sh i).act X (C (c i)))
          (funext fun j => (hl (prior i j)).symm)
    cases h : sh i with
    | var v => exact Or.inl ⟨v, by simpa [h, Gate.act] using ht⟩
    | scalar => exact Or.inr (Or.inl ⟨c i, by simpa [h, Gate.act] using ht⟩)
    | add j z =>
      exact Or.inr (Or.inr (Or.inl
        ⟨j.val, j.isLt, z.val, z.isLt, by simpa [h, Gate.act] using ht⟩))
    | mul j z =>
      exact Or.inr (Or.inr (Or.inr
        ⟨j.val, j.isLt, z.val, z.isLt, by simpa [h, Gate.act] using ht⟩))

abbrev Params (n : ℕ) := MvPolynomial (Fin n) ℤ

noncomputable def assign {F : Type} [CommRing F] {n : ℕ} (a : Fin n → F) :
    Params n →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F) a

noncomputable def template {V : Type} {s : ℕ} (sh : Shape V s) (o : Fin s) :
    MvPolynomial V (Params s) := run X (fun i => C (X i)) sh o

theorem map_template {V F : Type} [CommRing F] {s : ℕ}
    (sh : Shape V s) (o : Fin s) (a : Fin s → F) :
    MvPolynomial.map (assign a) (template sh o) = run X (fun i => C (a i)) sh o := by
  symm
  apply run_unique X (fun i => C (a i)) sh
    (fun i => MvPolynomial.map (assign a) (template sh i)) _ o
  intro i
  unfold template
  rw [run_step]
  cases h : sh i <;> simp [Gate.act, assign]

theorem specialized_eq_iff {V F A B : Type} [DecidableEq V]
    [CommSemiring A] [CommSemiring B] [CommSemiring F] (u : A →+* F) (v : B →+* F)
    (p : MvPolynomial V A) (q : MvPolynomial V B) :
    MvPolynomial.map u p = MvPolynomial.map v q ↔
      ∀ d ∈ p.support ∪ q.support, u (p.coeff d) = v (q.coeff d) := by
  classical
  constructor
  · intro h d _
    simpa only [coeff_map] using congrArg (fun t : MvPolynomial V F => t.coeff d) h
  · intro h
    ext d
    rw [coeff_map, coeff_map]
    by_cases hd : d ∈ p.support ∪ q.support
    · exact h d hd
    · have hp : d ∉ p.support := fun hc => hd (Finset.mem_union_left _ hc)
      have hq : d ∉ q.support := fun hc => hd (Finset.mem_union_right _ hc)
      rw [MvPolynomial.notMem_support_iff.mp hp, MvPolynomial.notMem_support_iff.mp hq,
        map_zero, map_zero]

theorem specialized_degree_iff {V A F : Type} [CommSemiring A] [CommSemiring F]
    (u : A →+* F) (p : MvPolynomial V A) (m : ℕ) :
    (MvPolynomial.map u p).totalDegree ≤ m ↔
      ∀ d ∈ p.support, m < d.sum (fun _ n => n) → u (p.coeff d) = 0 := by
  classical
  constructor
  · intro h d _ hhi
    by_contra hn
    have hd : d ∈ (MvPolynomial.map u p).support :=
      MvPolynomial.mem_support_iff.mpr (by rwa [coeff_map])
    exact (Nat.not_le_of_lt hhi) ((MvPolynomial.le_totalDegree hd).trans h)
  · intro h
    apply Finset.sup_le
    intro d hd
    by_contra! hhi
    have hn := MvPolynomial.mem_support_iff.mp hd
    rw [coeff_map] at hn
    have horig : d ∈ p.support := MvPolynomial.mem_support_iff.mpr (fun hz => by
      simp [hz] at hn)
    exact hn (h d horig hhi)

noncomputable def bitSum {V A : Type} [CommSemiring A] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) A) : MvPolynomial V A :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p

theorem map_bitSum {V A F : Type} [CommSemiring A] [CommSemiring F]
    (u : A →+* F) {r : ℕ} (p : MvPolynomial (V ⊕ Fin r) A) :
    MvPolynomial.map u (bitSum p) = bitSum (MvPolynomial.map u p) := by
  classical
  unfold bitSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X]
    cases i with
    | inl v => simp
    | inr j => cases he : e j <;> simp [he]

def Fixed (F : Type) [CommRing F] (m s : ℕ) : Prop :=
  ∀ v r : ℕ, v + r ≤ m → ∀ p : MvPolynomial (Fin v ⊕ Fin r) F,
    p.totalDegree ≤ m → Computes p m → Computes (bitSum p) s

def Encoded (F : Type) [CommRing F] (m s : ℕ) : Prop :=
  ∀ v r : Fin (m+1), v.val + r.val ≤ m →
    ∀ (sh : Shape (Fin v.val ⊕ Fin r.val) m) (o : Fin m) (a : Fin m → F),
      (∀ d ∈ (template sh o).support, m < d.sum (fun _ k => k) →
        assign a ((template sh o).coeff d) = 0) →
      ∃ (th : Shape (Fin v.val) s) (i : Fin s) (b : Fin s → F),
        ∀ d ∈ (bitSum (template sh o)).support ∪ (template th i).support,
          assign a ((bitSum (template sh o)).coeff d) = assign b ((template th i).coeff d)

theorem fixed_iff_encoded (F : Type) [CommRing F] (m s : ℕ) :
    Fixed F m s ↔ Encoded F m s := by
  classical
  constructor
  · intro h v r hvr sh o a high
    let p := MvPolynomial.map (assign a) (template sh o)
    have hd : p.totalDegree ≤ m := (specialized_degree_iff ..).mpr high
    have hc : Computes p m :=
      (computes_iff_run p).mpr ⟨sh, o, a, (map_template sh o a).symm⟩
    obtain ⟨th, i, b, hout⟩ := (computes_iff_run _).mp (h v.val r.val hvr p hd hc)
    refine ⟨th, i, b, (specialized_eq_iff ..).mp ?_⟩
    rw [map_bitSum, map_template th i b]
    exact hout.symm
  · intro h v r hvr p hd hc
    obtain ⟨sh, o, a, ha⟩ := (computes_iff_run _).mp hc
    have hv : MvPolynomial.map (assign a) (template sh o) = p := (map_template ..).trans ha
    have high := (specialized_degree_iff (assign a) (template sh o) m).mp (hv ▸ hd)
    obtain ⟨th, i, b, he⟩ := h ⟨v, by omega⟩ ⟨r, by omega⟩ hvr sh o a high
    apply (computes_iff_run _).mpr
    refine ⟨th, i, b, ?_⟩
    have heq := (specialized_eq_iff (assign a) (assign b) (bitSum (template sh o))
      (template th i)).mpr he
    rw [map_bitSum, hv, map_template] at heq
    exact heq.symm

end BudgetQE
```
