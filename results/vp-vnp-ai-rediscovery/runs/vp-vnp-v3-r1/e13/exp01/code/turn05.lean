import Mathlib

open MvPolynomial

namespace Problem

def Computes {R : Type} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

structure Family (F : Type) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F

attribute [instance] Family.fin

def VP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}

def VNP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
      ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}

def P : Prop := ∀ (F : Type) [Field F], VP F ⊂ VNP F


-- from e01/library/l00
theorem computes_rename {R V W : Type} [CommSemiring R] (h : V → W)
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) : Computes (rename h p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => rename h (l i), ?_, k, hk, congrArg (rename h) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
  · exact Or.inl ⟨h v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hadd]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hmul]⟩))

-- from e01/library/l01
theorem eval_rename_inl_zero {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0))
      (rename (Sum.inl : V → V ⊕ Fin 0) p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all

-- from e01/library/l02
theorem eval_zero_as_rename {R V : Type} [CommSemiring R]
    (q : MvPolynomial (V ⊕ Fin 0) R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0)) q =
      rename (Sum.elim id Fin.elim0 : V ⊕ Fin 0 → V) q := by
  induction q using MvPolynomial.induction_on <;> simp_all
  case mul_X p v ih =>
    cases v with
    | inl j => rfl
    | inr i => exact Fin.elim0 i

-- from e01/library/l03
theorem vp_iff_zero_witness {F : Type} [CommSemiring F] (f : Family F) :
    f ∈ VP F ↔ ∃ g : ∀ n, MvPolynomial (f.vars n ⊕ Fin 0) F,
      ({ vars := fun n => f.vars n ⊕ Fin 0, poly := g } : Family F) ∈ VP F ∧
        ∀ n, f.poly n = ∑ e : Fin 0 → Bool,
          aeval (Sum.elim X fun i => if e i then 1 else 0) (g n) := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun n => rename (Sum.inl : f.vars n → f.vars n ⊕ Fin 0) (f.poly n), ?_, ?_⟩
    · refine ⟨a, fun n => ?_⟩
      obtain ⟨hv, hd, hs⟩ := ha n
      refine ⟨?_, ?_, computes_rename _ hs⟩
      · simpa using hv
      · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd
    · intro n
      simp only [eval_rename_inl_zero, Fintype.sum_unique]
  · rintro ⟨g, ⟨a, ha⟩, he⟩
    refine ⟨a, fun n => ?_⟩
    obtain ⟨hv, hd, hs⟩ := ha n
    have hn := he n
    simp only [eval_zero_as_rename, Fintype.sum_unique] at hn
    rw [hn]
    refine ⟨?_, ?_, computes_rename _ hs⟩
    · simpa using hv
    · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd

-- from e01/library/l04
theorem vp_subset_vnp (F : Type) [CommSemiring F] : VP F ⊆ VNP F := by
  intro f hf
  obtain ⟨g, hg, he⟩ := (vp_iff_zero_witness f).mp hf
  exact ⟨fun _ => 0, g, hg, he⟩

-- from e01/library/l05
theorem notP_iff_field_eq : ¬ P ↔ ∃ (F : Type) (_ : Field F), VP F = VNP F := by
  classical
  simp only [P, Classical.not_forall]
  constructor
  · rintro ⟨F, inst, hn⟩
    let : Field F := inst
    refine ⟨F, inst, Set.Subset.antisymm (vp_subset_vnp F) ?_⟩
    by_contra h
    exact hn ⟨vp_subset_vnp F, h⟩
  · rintro ⟨F, inst, he⟩
    let : Field F := inst
    refine ⟨F, inst, ?_⟩
    rw [he]
    exact fun h => h.2 (fun _ hx => hx)

-- from e01/library/l06
noncomputable def plugBits {V : Type} {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) →ₐ[ZMod 2] MvPolynomial V (ZMod 2) :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

-- from e01/library/l07
theorem plugBits_monomial_falseAt {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) (e : Fin r → Bool)
    (i : Fin r) (hi : d (.inr i) ≠ 0) (he : e i = false) :
    plugBits e (monomial d c) = 0 := by
  classical
  unfold plugBits
  rw [aeval_monomial]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
  simp [he, hi]

-- from e01/library/l08
theorem sum_plugBits_monomial {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) :
    (∑ e : Fin r → Bool, plugBits e (monomial d c)) =
      if ∀ i, d (.inr i) ≠ 0 then plugBits (fun _ => true) (monomial d c) else 0 := by
  classical
  by_cases hd : ∀ i, d (.inr i) ≠ 0
  · rw [if_pos hd]
    apply Finset.sum_eq_single (fun _ => true)
    · intro e _ he
      by_cases h : ∀ i, e i = true
      · exact (he (funext h)).elim
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact plugBits_monomial_falseAt d c e i (hd i) (by cases h' : e i <;> simp_all)
    · simp
  · rw [if_neg hd]
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    let flip (e : Fin r → Bool) := Function.update e i (!e i)
    apply Finset.sum_ninvolution flip
    · intro e
      have hsame : plugBits (flip e) (monomial d c) = plugBits e (monomial d c) := by
        unfold plugBits
        rw [aeval_monomial, aeval_monomial]
        congr 1
        apply Finset.prod_congr rfl
        rintro (v | j) hj
        · rfl
        · have hji : j ≠ i := by
            intro h
            subst j
            exact Finsupp.mem_support_iff.mp hj hi
          simp [flip, Function.update_of_ne hji]
      rw [hsame, CharTwo.add_self_eq_zero]
    · intro e _ h
      have hh := congrFun h i
      cases hb : e i <;> simp [flip, hb] at hh
    · simp
    · intro e
      funext j
      by_cases h : j = i
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne h]

-- from e01/library/l09
theorem sum_plugBits_eq_support_sum {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (∑ e : Fin r → Bool, plugBits e p) =
      ∑ d ∈ p.support, if ∀ i, d (.inr i) ≠ 0 then
        plugBits (fun _ => true) (monomial d (coeff d p)) else 0 := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support, plugBits e (monomial d (coeff d p)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (plugBits e) p.as_sum
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, plugBits e (monomial d (coeff d p)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => sum_plugBits_monomial d (coeff d p)

-- from e01/library/l10
theorem arity_le_exponent_sum {V : Type} {r : ℕ} (d : (V ⊕ Fin r) →₀ ℕ)
    (hd : ∀ i, d (.inr i) ≠ 0) : r ≤ d.sum (fun _ n => n) := by
  classical
  let t := Finset.univ.image (Sum.inr : Fin r → V ⊕ Fin r)
  have hc : t.card = r := by
    simp [t, Finset.card_image_of_injective _ Sum.inr_injective]
  have hs : t ⊆ d.support := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finsupp.mem_support_iff.mpr (hd i)
  calc
    r = t.card := hc.symm
    _ ≤ d.support.card := Finset.card_le_card hs
    _ = ∑ _v ∈ d.support, 1 := by simp
    _ ≤ ∑ v ∈ d.support, d v := Finset.sum_le_sum fun v hv =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    _ = d.sum (fun _ n => n) := rfl

-- from e01/library/l11
theorem sum_plugBits_zero_of_degree_lt {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : p.totalDegree < r) :
    (∑ e : Fin r → Bool, plugBits e p) = 0 := by
  classical
  rw [sum_plugBits_eq_support_sum]
  apply Finset.sum_eq_zero
  intro d hd
  apply if_neg
  intro hall
  exact (Nat.not_le_of_lt hp) ((arity_le_exponent_sum d hall).trans (le_totalDegree hd))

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



end Problem
