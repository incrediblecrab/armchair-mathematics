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

namespace WireCost

variable {V : Type}
abbrev Poly (V : Type) := MvPolynomial V (ZMod 2)

inductive Gate (S : Set (Poly V)) : Poly V → Prop where
  | var (v : V) : Gate S (X v)
  | const (a : ZMod 2) : Gate S (C a)
  | add {p q} : p ∈ S → q ∈ S → Gate S (p + q)
  | mul {p q} : p ∈ S → q ∈ S → Gate S (p * q)

theorem Gate.mono {S T : Set (Poly V)} (hst : S ⊆ T) {p} (h : Gate S p) :
    Gate T p := by
  cases h with
  | var v => exact .var v
  | const a => exact .const a
  | add hp hq => exact .add (hst hp) (hst hq)
  | mul hp hq => exact .mul (hst hp) (hst hq)

def seen (l : ℕ → Poly V) (n : ℕ) : Set (Poly V) :=
  {p | ∃ j < n, l j = p}

def Pool (n : ℕ) (S : Set (Poly V)) : Prop :=
  ∃ l : ℕ → Poly V, (∀ i < n, Gate (seen l i) (l i)) ∧ S ⊆ seen l n

theorem Pool.shrink {n} {S T : Set (Poly V)} (h : Pool n S) (ht : T ⊆ S) :
    Pool n T := by
  obtain ⟨l, hl, hs⟩ := h
  exact ⟨l, hl, ht.trans hs⟩

theorem Pool.append {n} {S : Set (Poly V)} {p} (h : Pool n S) (hg : Gate S p) :
    Pool (n+1) (insert p S) := by
  classical
  obtain ⟨l, hl, hs⟩ := h
  let l' : ℕ → Poly V := fun j => if j < n then l j else p
  have keep (i : ℕ) (hi : i ≤ n) : seen l i ⊆ seen l' i := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, hj, if_pos (hj.trans_le hi)⟩
  refine ⟨l', ?_, ?_⟩
  · intro j hj
    by_cases hjn : j < n
    · simpa only [l', if_pos hjn] using (hl j hjn).mono (keep j hjn.le)
    · have he : j = n := by omega
      subst j
      simpa only [l', lt_irrefl, if_false] using hg.mono (hs.trans (keep n le_rfl))
  · intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨n, by omega, if_neg (Nat.lt_irrefl _)⟩
    · obtain ⟨j, hj, hjq⟩ := keep n le_rfl (hs hq)
      exact ⟨j, by omega, hjq⟩

theorem Pool.pad {s t} {S : Set (Poly V)} (h : Pool s S) (hle : s ≤ t) :
    Pool t S := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    exact (ih.append (.const 0)).shrink (Set.subset_insert _ _)

theorem Pool.computes {n} {S : Set (Poly V)} (h : Pool n S) {p} (hp : p ∈ S) :
    Computes p n := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, ?_, hs hp⟩
  intro i hi
  generalize he : l i = q at *
  have hg : Gate (seen l i) q := he ▸ hl i hi
  cases hg with
  | var v => exact Or.inl ⟨v, rfl⟩
  | const a => exact Or.inr (Or.inl ⟨a, rfl⟩)
  | add ha hb =>
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact Or.inr (Or.inr (Or.inl ⟨u, hu, v, hv, rfl⟩))
  | mul ha hb =>
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact Or.inr (Or.inr (Or.inr ⟨u, hu, v, hv, rfl⟩))

def Build (cost : ℕ) (S T : Set (Poly V)) : Prop :=
  ∀ (n : ℕ) (B : Set (Poly V)), S ⊆ B → Pool n B → Pool (n+cost) (B ∪ T)

theorem Build.cheap {S T : Set (Poly V)} (ht : T ⊆ S) : Build 0 S T := by
  intro n B hB hn
  exact hn.shrink (Set.union_subset (fun _ hx => hx) (ht.trans hB))

theorem Build.gate {S : Set (Poly V)} {p} (hg : Gate S p) :
    Build 1 S {p} := by
  intro n B hB hn
  apply (hn.append (hg.mono hB)).shrink
  rintro q (hq | hq)
  · exact Set.mem_insert_of_mem _ hq
  · exact Set.mem_insert_iff.mpr (Or.inl hq)

theorem Build.adjust {s t} {S T S' T' : Set (Poly V)} (h : Build s S T)
    (hc : s ≤ t) (hs : S ⊆ S') (ht : T' ⊆ T) : Build t S' T' := by
  intro n B hB hn
  exact ((h n B (hs.trans hB) hn).shrink (Set.union_subset_union_right B ht)).pad
    (Nat.add_le_add_left hc n)

theorem Build.seq {a b} {S T U : Set (Poly V)} (h : Build a S T)
    (g : Build b (S ∪ T) U) : Build (a+b) S (T ∪ U) := by
  intro n B hB hn
  simpa only [Nat.add_assoc, Set.union_assoc] using
    g (n+a) (B ∪ T) (Set.union_subset_union_left T hB) (h n B hB hn)

theorem Build.both {a b} {S T U : Set (Poly V)} (h : Build a S T)
    (g : Build b S U) : Build (a+b) S (T ∪ U) :=
  h.seq (g.adjust le_rfl Set.subset_union_left (fun _ hx => hx))

theorem Build.bin {a b} {S : Set (Poly V)} {p q z : Poly V}
    (h : Build a S {p}) (g : Build b S {q})
    (op : ∀ B : Set (Poly V), p ∈ B → q ∈ B → Gate B z) :
    Build (a+b+1) S {z} := by
  have hh := h.both g
  have hpq : Gate (S ∪ ({p} ∪ {q})) z :=
    op _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  exact (hh.seq (Build.gate hpq)).adjust le_rfl (fun _ hx => hx) Set.subset_union_right

theorem Build.collect {I : Type} {S : Set (Poly V)} (t : Finset I)
    (p : I → Poly V) (c : ℕ) (h : ∀ i ∈ t, Build c S {p i}) :
    Build (t.card*c) S (p '' (↑t : Set I)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    apply Build.adjust (Build.cheap (S := S) (T := ∅) (by simp)) (by simp)
      (fun _ hx => hx)
    simp
  | @insert i t hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    apply (h₁.both h₂).adjust (by simp [hi, Nat.succ_mul, Nat.add_comm]) (fun _ hx => hx)
    rintro _ ⟨j, hj, rfl⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inl rfl
    · exact Or.inr ⟨_, hj, rfl⟩

theorem Build.sum {I : Type} {S : Set (Poly V)} (t : Finset I)
    (p : I → Poly V) (c : ℕ) (h : ∀ i ∈ t, Build c S {p i}) :
    Build (1+t.card*(c+1)) S {∑ i ∈ t, p i} := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using (Build.gate (Gate.const (V := V) (S := S) 0))
  | @insert i t hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hg := h₁.bin h₂ (fun _ hp hq => Gate.add hp hq)
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul]
    exact hg.adjust (by omega) (fun _ hx => hx) (fun _ hx => hx)

end WireCost

namespace WireContract

abbrev Row (R : Type) (K n : ℕ) := Fin n → Fin K → R

def merge {β : Type} {n : ℕ} (f : β → β → β) (z : Fin (n+2) → β) :
    Fin (n+1) → β :=
  Fin.cons (f (z 0) (z (Fin.succ 0))) (fun j => z j.succ.succ)

def split {R : Type} [Zero R] [One R] {K n : ℕ} (red : ℕ → Fin K) (h : Fin K)
    (u : Row R K (n+1)) : Row R K (n+2) :=
  Fin.cons (fun i => if h = i then 1 else 0)
    (Fin.cons (fun j => u 0 (red (h.val + j.val))) (fun j => u j.succ))

def blend {R : Type} [CommSemiring R] {K : ℕ} (red : ℕ → Fin K)
    (v w : Fin K → R) (i : Fin K) : R :=
  ∑ j ∈ Finset.range (i.val+1),
    (i.val.choose j : R) * (v (red j) * w (red (i.val-j)))

inductive Tape : ℕ → Type where
  | out : Tape 1
  | perm {n} (e : Fin n ≃ Fin n) (t : Tape n) : Tape n
  | copy {n} (t : Tape (n+2)) : Tape (n+1)
  | plus {n} (t : Tape (n+1)) : Tape (n+2)
  | times {n} (t : Tape (n+1)) : Tape (n+2)

def Tape.contract {R : Type} [CommSemiring R] {K : ℕ} (red : ℕ → Fin K) (one : Fin K) :
    {n : ℕ} → Tape n → Row R K n → R
  | _, .out, u => u 0 one
  | _, .perm e t, u => t.contract red one (fun j => u (e j))
  | _, .copy t, u => ∑ h : Fin K, t.contract red one (split red h u)
  | _, .plus t, u => t.contract red one (merge (blend red) u)
  | _, .times t, u => t.contract red one (merge (· * ·) u)

open WireCost
abbrev Series (V : Type) := Polynomial (Poly V)
variable {V : Type} {K n B : ℕ}

private theorem coeffsum {I : Type} (s : Finset I) (f : I → Series V) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

def readout (B : ℕ) (p : Series V) := ∑ j ∈ Finset.range B, p.coeff j

private theorem readout_sum {I : Type} (s : Finset I) (f : I → Series V) :
    readout B (∑ i ∈ s, f i) = ∑ i ∈ s, readout B (f i) := by
  simp only [readout, coeffsum]
  exact Finset.sum_comm

def Holds (S : Set (Poly V)) (B : ℕ) (u : Row (Series V) K n) : Prop :=
  ∀ w i j, j < B → (u w i).coeff j ∈ S

private def mc (B : ℕ) := 1 + B*2
private def ac (K B : ℕ) := 1 + K*((1+mc B+1)+1)

private theorem mul_entry {S : Set (Poly V)} (p q : Series V) (j : ℕ) (hj : j < B)
    (hp : ∀ a < B, p.coeff a ∈ S) (hq : ∀ a < B, q.coeff a ∈ S) :
    Build (mc B) S {(p*q).coeff j} := by
  classical
  rw [Polynomial.coeff_mul]
  have card : (Finset.antidiagonal j).card = j+1 := by simp
  apply (Build.sum (Finset.antidiagonal j)
    (fun ab : ℕ × ℕ => p.coeff ab.1 * q.coeff ab.2) 1 ?_).adjust
      (by rw [card]; dsimp [mc]; omega) (fun _ hx => hx) (fun _ hx => hx)
  intro ab hab
  have he : ab.1 + ab.2 = j := Finset.mem_antidiagonal.mp hab
  exact Build.gate (.mul (hp _ (by omega)) (hq _ (by omega)))

private theorem add_entry {S : Set (Poly V)} (red : ℕ → Fin K) (v w : Fin K → Series V)
    (i : Fin K) (j : ℕ) (hj : j < B)
    (hv : ∀ i a, a < B → (v i).coeff a ∈ S) (hw : ∀ i a, a < B → (w i).coeff a ∈ S) :
    Build (ac K B) S {(blend red v w i).coeff j} := by
  classical
  rw [blend, coeffsum]
  have h (a : ℕ) : Build (1+mc B+1) S
      {((i.val.choose a : Series V) * (v (red a) * w (red (i.val-a)))).coeff j} := by
    let c := i.val.choose a
    have hc : (i.val.choose a : Series V) = Polynomial.C (c : Poly V) := by simp [c]
    rw [hc, Polynomial.coeff_C_mul]
    have hconst : Build 1 S {(c : Poly V)} := by
      simpa using (Build.gate (Gate.const (S := S) (c : ZMod 2)))
    exact hconst.bin (mul_entry _ _ j hj (hv _) (hw _)) (fun _ hp hq => .mul hp hq)
  apply (Build.sum _ _ _ (fun a _ => h a)).adjust ?_ (fun _ hx => hx) (fun _ hx => hx)
  simp only [Finset.card_range, ac]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _

private def cells (B : ℕ) (v : Fin K → Series V) : Set (Poly V) :=
  Set.range fun ij : Fin K × Fin B => (v ij.1).coeff ij.2.val

private theorem advance {S : Set (Poly V)} (v : Fin K → Series V) (u : Row (Series V) K n)
    (h0 : (0 : Poly V) ∈ S) (h1 : (1 : Poly V) ∈ S) (hu : Holds S B u)
    {c rest : ℕ} {p : Poly V}
    (h : ∀ i (j : Fin B), Build c S {(v i).coeff j.val})
    (next : ∀ (U : Set (Poly V)), 0 ∈ U → 1 ∈ U →
      Holds U B (Fin.cons v u) → Build rest U {p}) :
    Build ((K*B)*c+rest) S {p} := by
  classical
  have hc : Build ((K*B)*c) S (cells B v) := by
    simpa [cells] using Build.collect (Finset.univ : Finset (Fin K × Fin B))
      (fun ij => (v ij.1).coeff ij.2.val) c (fun ij _ => h ij.1 ij.2)
  have hn := next (S ∪ cells B v) (Or.inl h0) (Or.inl h1) (by
    intro w i j hj
    refine Fin.cases ?_ (fun b => ?_) w
    · exact Or.inr ⟨(i,⟨j,hj⟩),rfl⟩
    · exact Or.inl (hu b i j hj))
  exact (hc.seq hn).adjust le_rfl (fun _ hx => hx) Set.subset_union_right

def Tape.gas (K B : ℕ) : {n : ℕ} → Tape n → ℕ
  | _, .out => 1+B
  | _, .perm _ t => t.gas K B
  | _, .copy t => 1+K*(t.gas K B+1)
  | _, .plus t => (K*B)*ac K B + t.gas K B
  | _, .times t => (K*B)*mc B + t.gas K B

theorem Tape.contract_build (red : ℕ → Fin K) (one : Fin K) (t : Tape n) (B : ℕ) :
    ∀ (u : Row (Series V) K n) (S : Set (Poly V)), 0 ∈ S → 1 ∈ S → Holds S B u →
      Build (t.gas K B) S {readout B (t.contract red one u)} := by
  classical
  induction t with
  | out =>
    intro u S _ _ hu
    simpa [Tape.gas, Tape.contract, readout] using Build.sum (Finset.range B)
      (fun j => (u 0 one).coeff j) 0 (fun j hj =>
        Build.cheap (Set.singleton_subset_iff.mpr (hu 0 one j (Finset.mem_range.mp hj))))
  | perm e t ih =>
    intro u S h0 h1 hu
    exact ih _ S h0 h1 (fun w => hu (e w))
  | copy t ih =>
    intro u S h0 h1 hu
    rw [Tape.contract, readout_sum]
    have hh (h : Fin K) : Holds S B (split red h u) := by
      intro w i j hj
      refine Fin.cases ?_ (fun w => ?_) w
      · change ((if h = i then (1 : Series V) else 0).coeff j) ∈ S
        by_cases he : h = i <;> by_cases hjz : j = 0 <;>
          simp [he, hjz, Polynomial.coeff_one, h0, h1]
      · refine Fin.cases ?_ (fun b => ?_) w
        · exact hu 0 _ j hj
        · exact hu b.succ _ j hj
    simpa [Tape.gas] using Build.sum Finset.univ
      (fun h => readout B (t.contract red one (split red h u))) (t.gas K B)
      (fun h _ => ih _ S h0 h1 (hh h))
  | plus t ih =>
    intro u S h0 h1 hu
    apply advance (blend red (u 0) (u (Fin.succ 0))) (fun j => u j.succ.succ) h0 h1
      (fun w => hu w.succ.succ)
    · intro i j
      exact add_entry red _ _ i j.val j.isLt (hu 0) (hu (Fin.succ 0))
    · exact ih _
  | times t ih =>
    intro u S h0 h1 hu
    apply advance ((u 0) * (u (Fin.succ 0))) (fun j => u j.succ.succ) h0 h1
      (fun w => hu w.succ.succ)
    · intro i j
      exact mul_entry _ _ j.val j.isLt (hu 0 i) (hu (Fin.succ 0) i)
    · exact ih _

theorem Tape.contract_computes (red : ℕ → Fin K) (one : Fin K) (t : Tape n)
    (u : Row (Series V) K n) (S : Set (Poly V)) {s : ℕ} (pool : Pool s S)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (hu : Holds S B u) :
    Computes (readout B (t.contract red one u)) (s+t.gas K B) :=
  ((t.contract_build red one B u S h0 h1 hu) s S (fun _ hx => hx) pool).computes
    (Or.inr rfl)

end WireContract



end Problem
