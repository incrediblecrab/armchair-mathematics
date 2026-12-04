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

namespace OctClause

abbrev Bits := Bool × Bool
abbrev Formula (n m : ℕ) := Fin m → Fin 3 → Fin n × Bool
abbrev Sel (n m : ℕ) := (Fin n → Bits) × (Fin m → Bits)

def bit : Bool → ℕ
  | false => 0
  | true => 1

def variableDigit (p : Bits) := bit p.1 + bit p.2
def choice (b : Bool) : Bits := (b, !b)
def slack (p : Bits) := bit p.1 + 2 * bit p.2

theorem variable_bound (p : Bits) : variableDigit p < 8 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

theorem variable_exact (p : Bits) : variableDigit p = 1 ↔ p = choice p.1 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

theorem choice_digit (b : Bool) : variableDigit (choice b) = 1 := by
  cases b <;> decide

theorem slack_bound (p : Bits) : slack p ≤ 3 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

def hit {n : ℕ} (v : Fin n → Bits) (l : Fin n × Bool) :=
  bit (if l.2 then (v l.1).1 else (v l.1).2)

def hits {n : ℕ} (c : Fin 3 → Fin n × Bool) (v : Fin n → Bits) :=
  hit v (c 0) + hit v (c 1) + hit v (c 2)

theorem hits_le {n : ℕ} (c : Fin 3 → Fin n × Bool) (v : Fin n → Bits) :
    hits c v ≤ 3 := by
  have hh (l : Fin n × Bool) : hit v l ≤ 1 := by
    unfold hit
    cases (if l.2 then (v l.1).1 else (v l.1).2) <;> decide
  unfold hits
  have := hh (c 0)
  have := hh (c 1)
  have := hh (c 2)
  omega

def completion : ℕ → Bits
  | 1 => (true, true)
  | 2 => (false, true)
  | _ => (true, false)

theorem clause_exact (h : ℕ) (hh : h ≤ 3) (p : Bits) :
    h + slack p = 4 ↔ 0 < h ∧ p = completion h := by
  obtain ⟨a,b⟩ := p
  interval_cases h <;> cases a <;> cases b <;> decide

def pack : {n : ℕ} → (Fin n → ℕ) → ℕ → ℕ
  | 0, _, z => z
  | n+1, a, z => a 0 + 8 * pack (fun i : Fin n => a i.succ) z

theorem pack_inj {n : ℕ} : ∀ (a b : Fin n → ℕ) (u v : ℕ),
    (∀ i, a i < 8) → (∀ i, b i < 8) →
    pack a u = pack b v → a = b ∧ u = v := by
  induction n with
  | zero =>
    intro a b u v _ _ h
    exact ⟨funext (fun i => Fin.elim0 i), h⟩
  | succ n ih =>
    intro a b u v ha hb h
    let x := pack (fun i : Fin n => a i.succ) u
    let y := pack (fun i : Fin n => b i.succ) v
    change a 0 + 8*x = b 0 + 8*y at h
    have ha0 := ha 0
    have hb0 := hb 0
    have ht : x = y := by rcases lt_trichotomy x y with h'|h'|h' <;> omega
    have h0 : a 0 = b 0 := by omega
    obtain ⟨hs,hu⟩ := ih _ _ u v (fun i => ha i.succ) (fun i => hb i.succ) ht
    exact ⟨funext (Fin.cases h0 (fun i => congrFun hs i)), hu⟩

def exponent {n m : ℕ} (C : Formula n m) (s : Sel n m) :=
  pack (fun i => variableDigit (s.1 i)) (pack (fun j => hits (C j) s.1 + slack (s.2 j)) 0)

def target (n m : ℕ) := pack (fun _ : Fin n => 1) (pack (fun _ : Fin m => 4) 0)

def good {n m : ℕ} (C : Formula n m) (a : Fin n → Bool) :=
  ∀ j, 0 < hits (C j) (fun i => choice (a i))

def read {n m : ℕ} (s : Sel n m) : Fin n → Bool := fun i => (s.1 i).1

def fill {n m : ℕ} (C : Formula n m) (a : Fin n → Bool) : Sel n m :=
  (fun i => choice (a i), fun j => completion (hits (C j) (fun i => choice (a i))))

theorem fill_eq {n m : ℕ} (C : Formula n m) (a : Fin n → Bool) (ha : good C a) :
    exponent C (fill C a) = target n m := by
  have hv : (fun i => variableDigit (choice (a i))) = (fun _ : Fin n => 1) :=
    funext fun i => choice_digit (a i)
  have hc : (fun j => hits (C j) (fun i => choice (a i)) +
      slack (completion (hits (C j) (fun i => choice (a i))))) = (fun _ : Fin m => 4) :=
    funext fun j => (clause_exact _ (hits_le _ _) _).2 ⟨ha j,rfl⟩
  unfold exponent target fill
  simp only [hv,hc]

theorem decode {n m : ℕ} (C : Formula n m) (s : Sel n m)
    (h : exponent C s = target n m) : good C (read s) ∧ s = fill C (read s) := by
  obtain ⟨hv,hc⟩ := pack_inj (fun i => variableDigit (s.1 i)) (fun _ => 1) _ _
    (fun i => variable_bound (s.1 i)) (fun _ => by decide) h
  have hb (j : Fin m) : hits (C j) s.1 + slack (s.2 j) < 8 := by
    have := hits_le (C j) s.1
    have := slack_bound (s.2 j)
    omega
  obtain ⟨hd,_⟩ := pack_inj _ (fun _ => 4) 0 0 hb (fun _ => by decide) hc
  have hvar : s.1 = fun i => choice (read s i) :=
    funext fun i => (variable_exact _).1 (congrFun hv i)
  have hcl (j : Fin m) := (clause_exact _ (hits_le (C j) s.1) (s.2 j)).1 (congrFun hd j)
  refine ⟨fun j => ?_, Prod.ext hvar (funext fun j => ?_)⟩
  · change 0 < hits (C j) (fun i => choice (read s i))
    rw [← hvar]
    exact (hcl j).1
  · change s.2 j = completion (hits (C j) (fun i => choice (read s i)))
    rw [← hvar]
    exact (hcl j).2

def bij {n m : ℕ} (C : Formula n m) :
    {s : Sel n m // exponent C s = target n m} ≃ {a : Fin n → Bool // good C a} where
  toFun s := ⟨read s.1, (decode C s.1 s.2).1⟩
  invFun a := ⟨fill C a.1, fill_eq C a.1 a.2⟩
  left_inv s := Subtype.ext (decode C s.1 s.2).2.symm
  right_inv _ := Subtype.ext rfl

open Classical in
theorem weighted {n m : ℕ} (C : Formula n m) {A : Type} [AddCommMonoid A]
    (w : Sel n m → A) :
    (∑ s : {s : Sel n m // exponent C s = target n m}, w s.1) =
      ∑ a : {a : Fin n → Bool // good C a}, w (fill C a.1) := by
  classical
  exact ((bij C).symm.sum_comp (fun s => w s.1)).symm

end OctClause



end Problem
