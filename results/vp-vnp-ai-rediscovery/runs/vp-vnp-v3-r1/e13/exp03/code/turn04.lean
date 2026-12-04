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

namespace Retained
noncomputable section

variable {V F : Type} [CommSemiring F]

def earlier (l : ℕ → MvPolynomial V F) (k : ℕ) : Set (MvPolynomial V F) :=
  {p | ∃ i < k, l i = p}

inductive Atom (B : Set (MvPolynomial V F)) : MvPolynomial V F → Prop
  | var (v : V) : Atom B (X v)
  | lit (c : F) : Atom B (C c)
  | add {x y} : x ∈ B → y ∈ B → Atom B (x + y)
  | mul {x y} : x ∈ B → y ∈ B → Atom B (x * y)

theorem Atom.mono {B D : Set (MvPolynomial V F)} {p} (h : Atom B p)
    (hBD : B ⊆ D) : Atom D p := by
  cases h with
  | var v => exact .var v
  | lit c => exact .lit c
  | add hx hy => exact .add (hBD hx) (hBD hy)
  | mul hx hy => exact .mul (hBD hx) (hBD hy)

theorem Atom.legal {l : ℕ → MvPolynomial V F} {k p} (h : Atom (earlier l k) p) :
    (∃ v : V, p = X v) ∨ (∃ c : F, p = C c) ∨
      (∃ i < k, ∃ j < k, p = l i + l j) ∨ (∃ i < k, ∃ j < k, p = l i * l j) := by
  cases h with
  | var v => exact .inl ⟨v,rfl⟩
  | lit c => exact .inr (.inl ⟨c,rfl⟩)
  | add hx hy =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    exact .inr (.inr (.inl ⟨i,hi,j,hj,rfl⟩))
  | mul hx hy =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    exact .inr (.inr (.inr ⟨i,hi,j,hj,rfl⟩))

structure Tape (V F : Type) [CommSemiring F] where
  len : ℕ
  line : ℕ → MvPolynomial V F
  valid : ∀ k < len, Atom (earlier line k) (line k)

def Tape.seen (t : Tape V F) : Set (MvPolynomial V F) := earlier t.line t.len

def Tape.empty : Tape V F := ⟨0, fun _ => 0, by simp⟩

theorem Tape.push (t : Tape V F) {p} (hp : Atom t.seen p) :
    ∃ u : Tape V F, u.len = t.len + 1 ∧ t.seen ⊆ u.seen ∧ p ∈ u.seen := by
  let l := fun j => if j = t.len then p else t.line j
  have same (i : ℕ) (hi : i ≤ t.len) : earlier t.line i ⊆ earlier l i := by
    rintro q ⟨j,hj,hq⟩
    exact ⟨j,hj,by simpa [l, show j ≠ t.len by omega] using hq⟩
  let u : Tape V F := ⟨t.len + 1, l, by
    intro i hi
    by_cases he : i = t.len
    · subst i
      simpa [l] using hp.mono (same _ le_rfl)
    · have hlt : i < t.len := by omega
      simpa [l, he] using (t.valid i hlt).mono (same _ hlt.le)⟩
  refine ⟨u, rfl, ?_, t.len, Nat.lt_succ_self _, by simp [u,l]⟩
  rintro q ⟨j,hj,hq⟩
  exact ⟨j, by change j < t.len + 1; omega, by simpa [u,l,hj.ne] using hq⟩

theorem Tape.output (t : Tape V F) {p s} (hp : p ∈ t.seen) (hs : t.len ≤ s) :
    Computes p s := by
  let l := fun j => if j < t.len then t.line j else 0
  have same (i : ℕ) (hi : i ≤ t.len) : earlier t.line i ⊆ earlier l i := by
    rintro q ⟨j,hj,hq⟩
    exact ⟨j,hj,by simpa [l, lt_of_lt_of_le hj hi] using hq⟩
  obtain ⟨k,hk,hout⟩ := hp
  refine ⟨l, ?_, k, lt_of_lt_of_le hk hs, by simpa [l,hk] using hout⟩
  intro i _
  by_cases hi : i < t.len
  · have h : Atom (earlier l i) (l i) := by
      simpa [l,hi] using (t.valid i hi).mono (same _ hi.le)
    exact h.legal
  · exact .inr (.inl ⟨0, by simp [l,hi]⟩)

def combine (mul : Bool) (x y : MvPolynomial V F) :=
  if mul then x * y else x + y

inductive Recipe (B : Set (MvPolynomial V F)) : MvPolynomial V F → ℕ → Prop
  | old {p} : p ∈ B → Recipe B p 0
  | fresh {p} : Atom ∅ p → Recipe B p 1
  | bin (op : Bool) {x y a b} : Recipe B x a → Recipe B y b →
      Recipe B (combine op x y) (a + b + 1)
  | square {x a} : Recipe B x a → Recipe B (x ^ 2) (a + 1)
  | budget {p a b} : Recipe B p a → a ≤ b → Recipe B p b

theorem Recipe.plus {B : Set (MvPolynomial V F)} {x y a b}
    (hx : Recipe B x a) (hy : Recipe B y b) : Recipe B (x + y) (a + b + 1) :=
  .bin false hx hy

theorem Recipe.times {B : Set (MvPolynomial V F)} {x y a b}
    (hx : Recipe B x a) (hy : Recipe B y b) : Recipe B (x * y) (a + b + 1) :=
  .bin true hx hy

theorem Recipe.natScale {B : Set (MvPolynomial V F)} {x a} (k : ℕ)
    (hx : Recipe B x a) : Recipe B (k • x) (a + 2) := by
  simpa [nsmul_eq_mul, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using
    (Recipe.fresh (B := B) (Atom.lit (V := V) (k : F))).times hx

theorem Recipe.run {B : Set (MvPolynomial V F)} {p c} (h : Recipe B p c) :
    ∀ t : Tape V F, B ⊆ t.seen →
      ∃ u : Tape V F, u.len ≤ t.len + c ∧ t.seen ⊆ u.seen ∧ p ∈ u.seen := by
  induction h with
  | old hp =>
    intro t ht
    exact ⟨t, by simp, fun _ h => h, ht hp⟩
  | fresh hp =>
    intro t _
    obtain ⟨u,he,hu,hp⟩ := t.push (hp.mono (Set.empty_subset _))
    exact ⟨u,he.le,hu,hp⟩
  | @bin op x y a b _ _ ihx ihy =>
    intro t ht
    obtain ⟨u,hu,htu,hx⟩ := ihx t ht
    obtain ⟨v,hv,huv,hy⟩ := ihy u (ht.trans htu)
    have hstep : Atom v.seen (combine op x y) := by
      cases op with
      | false => exact Atom.add (huv hx) hy
      | true => exact Atom.mul (huv hx) hy
    obtain ⟨w,hw,hvw,hp⟩ := v.push hstep
    exact ⟨w, by omega, (htu.trans huv).trans hvw, hp⟩
  | square _ ih =>
    intro t ht
    obtain ⟨u,hu,htu,hx⟩ := ih t ht
    obtain ⟨v,hv,huv,hp⟩ := u.push (Atom.mul hx hx)
    exact ⟨v, by omega, htu.trans huv, by simpa only [pow_two] using hp⟩
  | budget _ hab ih =>
    intro t ht
    obtain ⟨u,hu,hs,hp⟩ := ih t ht
    exact ⟨u,by omega,hs,hp⟩

theorem Recipe.sum {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (p : α → MvPolynomial V F) (d : α → ℕ) (h : ∀ a ∈ s, Recipe B (p a) (d a)) :
    Recipe B (∑ a ∈ s, p a) (1 + ∑ a ∈ s, (d a + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Recipe.fresh (B := B) (Atom.lit (V := V) (0 : F)))
  | @insert a s ha ih =>
    have hx := h a (Finset.mem_insert_self _ _)
    have hy := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert ha, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using hx.plus hy

theorem Recipe.sumOld {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (p : α → MvPolynomial V F) (h : ∀ a ∈ s, p a ∈ B) :
    Recipe B (∑ a ∈ s, p a) (1 + s.card) := by
  simpa using Recipe.sum s p (fun _ => 0) (fun a ha => Recipe.old (h a ha))

theorem Recipe.sumProducts {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (x y : α → MvPolynomial V F) (hx : ∀ a ∈ s, x a ∈ B) (hy : ∀ a ∈ s, y a ∈ B) :
    Recipe B (∑ a ∈ s, x a * y a) (1 + s.card * 2) := by
  simpa [nsmul_eq_mul] using Recipe.sum s (fun a => x a * y a) (fun _ => 1)
    (fun a ha => (Recipe.old (hx a ha)).times (Recipe.old (hy a ha)))

theorem Recipe.batch {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (p : α → MvPolynomial V F) (d : α → ℕ) (h : ∀ a ∈ s, Recipe B (p a) (d a))
    (t : Tape V F) (ht : B ⊆ t.seen) :
    ∃ u : Tape V F, u.len ≤ t.len + ∑ a ∈ s, d a ∧ t.seen ⊆ u.seen ∧
      ∀ a ∈ s, p a ∈ u.seen := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨t,by simp,fun _ h => h,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u,hu,htu,hs⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    obtain ⟨v,hv,huv,hp⟩ := (h a (Finset.mem_insert_self _ _)).run u (ht.trans htu)
    refine ⟨v, ?_, htu.trans huv, ?_⟩
    · rw [Finset.sum_insert ha]
      omega
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hp
      · exact huv (hs b hb)

def stored {α : Type} (row : ℕ → Finset α) (val : ℕ → α → MvPolynomial V F)
    (n : ℕ) : Set (MvPolynomial V F) :=
  {p | ∃ i < n, ∃ a ∈ row i, val i a = p}

theorem staged_output {α : Type} (row : ℕ → Finset α) (val : ℕ → α → MvPolynomial V F)
    (cost : ℕ → α → ℕ) {m L : ℕ}
    (hr : ∀ i < m, ∀ a ∈ row i, Recipe (stored row val i) (val i a) (cost i a))
    (hb : ∀ i < m, ∑ a ∈ row i, cost i a ≤ L)
    {i a} (hi : i < m) (ha : a ∈ row i) : Computes (val i a) (m * L) := by
  have build (n : ℕ) (hn : n ≤ m) :
      ∃ t : Tape V F, t.len ≤ n * L ∧ stored row val n ⊆ t.seen := by
    induction n with
    | zero =>
      refine ⟨Tape.empty, by simp [Tape.empty], ?_⟩
      rintro p ⟨j,hj,_⟩
      omega
    | succ n ih =>
      have hnm : n < m := hn
      obtain ⟨t,ht,hs⟩ := ih hnm.le
      obtain ⟨u,hu,htu,hsu⟩ := Recipe.batch (row n) (val n) (cost n) (hr n hnm) t hs
      refine ⟨u, ?_, ?_⟩
      · have hc := hb n hnm
        rw [Nat.succ_mul]
        omega
      · rintro p ⟨j,hj,b,hb',rfl⟩
        by_cases he : j = n
        · subst j
          exact hsu b hb'
        · exact htu (hs ⟨j, by omega, b, hb', rfl⟩)
  obtain ⟨t,ht,hs⟩ := build m le_rfl
  exact t.output (hs ⟨i,hi,a,ha,rfl⟩) ht

end
end Retained



end Problem
