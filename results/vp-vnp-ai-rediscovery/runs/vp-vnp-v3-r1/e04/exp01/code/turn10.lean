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

namespace UniversalVerifier

namespace Circuit

variable {V R : Type} [CommSemiring R]
local notation "Pol" => MvPolynomial V R

def GateAt (l : ℕ → Pol) (k : ℕ) (p : Pol) : Prop :=
  (∃ v, p = X v) ∨ (∃ a, p = C a) ∨
    (∃ i < k, ∃ j < k, p = l i + l j) ∨ (∃ i < k, ∃ j < k, p = l i * l j)

structure Tape (V R : Type) [CommSemiring R] where
  size : ℕ
  l : ℕ → MvPolynomial V R
  valid : ∀ k < size, GateAt l k (l k)

def Tape.Has (T : Tape V R) (p : Pol) : Prop := ∃ i < T.size, T.l i = p

structure Grow (T U : Tape V R) (a : ℕ) : Prop where
  bound : U.size ≤ T.size + a
  keep : ∀ ⦃p⦄, T.Has p → U.Has p

theorem Grow.refl (T : Tape V R) : Grow T T 0 := ⟨by simp, fun h => h⟩

theorem Grow.trans {T U W : Tape V R} {a b : ℕ} (h : Grow T U a) (g : Grow U W b) :
    Grow T W (a + b) :=
  ⟨by have := h.bound; have := g.bound; omega, fun hp => g.keep (h.keep hp)⟩

theorem Grow.weaken {T U : Tape V R} {a b : ℕ} (h : Grow T U a) (hab : a ≤ b) :
    Grow T U b := ⟨h.bound.trans (Nat.add_le_add_left hab _), h.keep⟩

theorem tack (T : Tape V R) (p : Pol) (h : GateAt T.l T.size p) :
    ∃ U, Grow T U 1 ∧ U.Has p := by
  let l' : ℕ → Pol := fun i => if i < T.size then T.l i else p
  have preserve (k : ℕ) (hk : k ≤ T.size) (q : Pol) (hq : GateAt T.l k q) :
      GateAt l' k q := by
    rcases hq with h | h | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simpa [l', hi.trans_le hk, hj.trans_le hk] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simpa [l', hi.trans_le hk, hj.trans_le hk] using he⟩))
  let U : Tape V R := {
    size := T.size + 1
    l := l'
    valid := by
      intro k hk
      by_cases hlt : k < T.size
      · simpa only [l', if_pos hlt] using preserve k hlt.le (T.l k) (T.valid k hlt)
      · have he : k = T.size := by omega
        subst k
        simpa [l'] using preserve T.size le_rfl p h }
  refine ⟨U, ⟨le_rfl, ?_⟩, T.size, Nat.lt_succ_self _, by simp [U, l']⟩
  rintro q ⟨i, hi, he⟩
  exact ⟨i, hi.trans (Nat.lt_succ_self _), by simpa [U, l', hi] using he⟩

theorem tack_add (T : Tape V R) {p q : Pol} (hp : T.Has p) (hq : T.Has q) :
    ∃ U, Grow T U 1 ∧ U.Has (p + q) := by
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨j, hj, rfl⟩ := hq
  exact tack T _ (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩)))

theorem tack_mul (T : Tape V R) {p q : Pol} (hp : T.Has p) (hq : T.Has q) :
    ∃ U, Grow T U 1 ∧ U.Has (p * q) := by
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨j, hj, rfl⟩ := hq
  exact tack T _ (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩)))

-- A formula for one new gate value can reference already saved values for free.
inductive Local (S : Pol → Prop) : ℕ → Pol → Prop
  | saved {p} : S p → Local S 0 p
  | var (v : V) : Local S 1 (X v)
  | scalar (a : R) : Local S 1 (C a)
  | add {a b p q} : Local S a p → Local S b q → Local S (a + b + 1) (p + q)
  | mul {a b p q} : Local S a p → Local S b q → Local S (a + b + 1) (p * q)
  | weaken {a b p} : Local S a p → a ≤ b → Local S b p

theorem Local.compile {S : Pol → Prop} {a : ℕ} {p : Pol} (h : Local S a p) :
    ∀ T : Tape V R, (∀ q, S q → T.Has q) → ∃ U, Grow T U a ∧ U.Has p := by
  induction h with
  | saved hp => exact fun T ready => ⟨T, Grow.refl T, ready _ hp⟩
  | var v => exact fun T _ => tack T _ (Or.inl ⟨v, rfl⟩)
  | scalar c => exact fun T _ => tack T _ (Or.inr (Or.inl ⟨c, rfl⟩))
  | add _ _ ih ih' =>
    intro T ready
    obtain ⟨U, hu, hp⟩ := ih T ready
    obtain ⟨W, hw, hq⟩ := ih' U (fun q h => hu.keep (ready q h))
    obtain ⟨Z, hz, hout⟩ := tack_add W (hw.keep hp) hq
    exact ⟨Z, (hu.trans hw).trans hz, hout⟩
  | mul _ _ ih ih' =>
    intro T ready
    obtain ⟨U, hu, hp⟩ := ih T ready
    obtain ⟨W, hw, hq⟩ := ih' U (fun q h => hu.keep (ready q h))
    obtain ⟨Z, hz, hout⟩ := tack_mul W (hw.keep hp) hq
    exact ⟨Z, (hu.trans hw).trans hz, hout⟩
  | weaken _ hab ih =>
    intro T ready
    obtain ⟨U, hu, hp⟩ := ih T ready
    exact ⟨U, hu.weaken hab, hp⟩

theorem Local.compileMany {J : Type} {S : Pol → Prop} (js : Finset J) (f : J → Pol) (a : ℕ)
    (h : ∀ j ∈ js, Local S a (f j)) (T : Tape V R) (ready : ∀ q, S q → T.Has q) :
    ∃ U, Grow T U (js.card * a) ∧ ∀ j ∈ js, U.Has (f j) := by
  classical
  induction js using Finset.induction_on with
  | empty => exact ⟨T, by simpa using Grow.refl T, by simp⟩
  | @insert j js hj ih =>
    obtain ⟨U, hu, hold⟩ := ih fun i hi => h i (by simp [hi])
    obtain ⟨W, hw, hnew⟩ := (h j (by simp)).compile U (fun q hq => hu.keep (ready q hq))
    refine ⟨W, ?_, ?_⟩
    · simpa [hj, Nat.succ_mul] using hu.trans hw
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hnew
      · exact hw.keep (hold i hi)

theorem Local.sum {J : Type} {S : Pol → Prop} (js : Finset J) (f : J → Pol) (a : ℕ)
    (h : ∀ j ∈ js, Local S a (f j)) :
    Local S (1 + js.card * (a + 1)) (∑ j ∈ js, f j) := by
  classical
  induction js using Finset.induction_on with
  | empty => simpa using (Local.scalar (S := S) (0 : R))
  | @insert j js hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    apply ((h j (by simp)).add (ih fun i hi => h i (by simp [hi]))).weaken
    rw [Nat.add_mul]
    omega

theorem Local.prod {J : Type} {S : Pol → Prop} (js : Finset J) (f : J → Pol) (a : ℕ)
    (h : ∀ j ∈ js, Local S a (f j)) :
    Local S (1 + js.card * (a + 1)) (∏ j ∈ js, f j) := by
  classical
  induction js using Finset.induction_on with
  | empty => simpa using (Local.scalar (S := S) (1 : R))
  | @insert j js hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    apply ((h j (by simp)).mul (ih fun i hi => h i (by simp [hi]))).weaken
    rw [Nat.add_mul]
    omega

def emptyTape (V R : Type) [CommSemiring R] : Tape V R :=
  ⟨0, fun _ => 0, by simp⟩

theorem Tape.computes (T : Tape V R) {p : Pol} (hp : T.Has p) : Computes p T.size :=
  ⟨T.l, T.valid, hp⟩

end Circuit
end UniversalVerifier



end Problem
