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

-- library carried over from vp-vnp-v3-r1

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



end Problem
