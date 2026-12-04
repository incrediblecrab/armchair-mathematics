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

namespace ML
noncomputable section

variable {R V W : Type} {r : ℕ}

inductive Gate [CommSemiring R] (seen : MvPolynomial V R → Prop) : MvPolynomial V R → Prop
  | var (v : V) : Gate seen (X v)
  | lit (c : R) : Gate seen (C c)
  | add {p q} : seen p → seen q → Gate seen (p + q)
  | mul {p q} : seen p → seen q → Gate seen (p * q)

theorem Gate.mono [CommSemiring R] {A B : MvPolynomial V R → Prop}
    (h : ∀ p, A p → B p) {p} (hp : Gate A p) : Gate B p := by
  cases hp with
  | var v => exact .var v
  | lit c => exact .lit c
  | add ha hb => exact .add (h _ ha) (h _ hb)
  | mul ha hb => exact .mul (h _ ha) (h _ hb)

structure Tape (R V : Type) [CommSemiring R] where
  len : ℕ
  line : ℕ → MvPolynomial V R
  valid : ∀ i < len, Gate (fun p => ∃ j < i, line j = p) (line i)

namespace Tape
variable [CommSemiring R]

def Has (T : Tape R V) (p : MvPolynomial V R) : Prop := ∃ i < T.len, T.line i = p
def Keeps (T U : Tape R V) : Prop := ∀ p, T.Has p → U.Has p

theorem keeps_refl (T : Tape R V) : T.Keeps T := fun _ h => h

theorem Keeps.trans {T U Z : Tape R V} (h : T.Keeps U) (k : U.Keeps Z) :
    T.Keeps Z := fun _ a => k _ (h _ a)

def empty : Tape R V where
  len := 0
  line := fun _ => 0
  valid := by omega

def push (T : Tape R V) (p : MvPolynomial V R) (hp : Gate T.Has p) : Tape R V where
  len := T.len + 1
  line := fun i => if i < T.len then T.line i else p
  valid := by
    intro i hi
    by_cases h : i < T.len
    · rw [if_pos h]
      apply Gate.mono _ (T.valid i h)
      rintro q ⟨j, hj, hq⟩
      exact ⟨j, hj, by simpa [hj.trans h] using hq⟩
    · have he : i = T.len := by omega
      subst i
      rw [if_neg (Nat.lt_irrefl _)]
      apply Gate.mono _ hp
      rintro q ⟨j, hj, hq⟩
      exact ⟨j, hj, by simpa [hj] using hq⟩

theorem one_step (T : Tape R V) (p) (hp : Gate T.Has p) :
    ∃ U, T.Keeps U ∧ U.len = T.len + 1 ∧ U.Has p := by
  refine ⟨T.push p hp, ?_, rfl, T.len, Nat.lt_succ_self _, by simp [push]⟩
  rintro q ⟨i, hi, hq⟩
  exact ⟨i, Nat.lt_succ_of_lt hi, by simpa [push, hi] using hq⟩

theorem ofComputes {p : MvPolynomial V R} {s : ℕ} (h : Computes p s) :
    ∃ T : Tape R V, T.len = s ∧ T.Has p := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  have valid : ∀ i < s, Gate (fun q => ∃ j < i, l j = q) (l i) := by
    intro i hi
    rcases hl i hi with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩
    · rw [hv]; exact .var v
    · rw [hc]; exact .lit c
    · rw [he]; exact .add ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    · rw [he]; exact .mul ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  exact ⟨⟨s, l, valid⟩, rfl, k, hk, hout⟩

theorem computes {T : Tape R V} {p s} (hs : T.len ≤ s) (hp : T.Has p) : Computes p s := by
  let l := fun i => if i < T.len then T.line i else C (0 : R)
  obtain ⟨k, hk, hout⟩ := hp
  refine ⟨l, ?_, k, hk.trans_le hs, by simpa [l, hk] using hout⟩
  intro i _
  by_cases hi : i < T.len
  · have hg : Gate (fun q => ∃ j < i, l j = q) (l i) := by
      change Gate _ (if i < T.len then T.line i else _)
      rw [if_pos hi]
      apply Gate.mono _ (T.valid i hi)
      rintro q ⟨j, hj, hq⟩
      exact ⟨j, hj, by simpa [l, hj.trans hi] using hq⟩
    generalize he : l i = w at hg
    cases hg with
    | var v => exact Or.inl ⟨v, rfl⟩
    | lit c => exact Or.inr (Or.inl ⟨c, rfl⟩)
    | add h₁ h₂ =>
      obtain ⟨a, ha, rfl⟩ := h₁
      obtain ⟨b, hb, rfl⟩ := h₂
      exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩))
    | mul h₁ h₂ =>
      obtain ⟨a, ha, rfl⟩ := h₁
      obtain ⟨b, hb, rfl⟩ := h₂
      exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [l, hi]⟩)

theorem dot (T : Tape R V) (a b : ℕ → MvPolynomial V R) (n : ℕ)
    (ha : ∀ i < n, T.Has (a i)) (hb : ∀ i < n, T.Has (b i)) :
    ∃ U, T.Keeps U ∧ U.len ≤ T.len + 2*n + 1 ∧
      U.Has (∑ i ∈ Finset.range n, a i * b i) := by
  induction n with
  | zero =>
    obtain ⟨U, h, hlen, hp⟩ := T.one_step (C 0) (.lit 0)
    exact ⟨U, h, by omega, by simpa using hp⟩
  | succ n ih =>
    obtain ⟨U, hTU, hU, hsum⟩ := ih (fun i h => ha i (Nat.lt_succ_of_lt h))
      (fun i h => hb i (Nat.lt_succ_of_lt h))
    obtain ⟨Z, hUZ, hZ, hprod⟩ := U.one_step _ (.mul (hTU _ (ha n (Nat.lt_succ_self n)))
      (hTU _ (hb n (Nat.lt_succ_self n))))
    obtain ⟨D, hZD, hD, hout⟩ := Z.one_step _ (.add (hUZ _ hsum) hprod)
    exact ⟨D, (hTU.trans hUZ).trans hZD, by omega,
      by simpa only [Finset.sum_range_succ] using hout⟩

theorem collect (T : Tape R V) (out : ℕ → MvPolynomial V R) (d cost : ℕ)
    (step : ∀ U, T.Keeps U → ∀ j < d, ∃ Z, U.Keeps Z ∧ Z.len ≤ U.len + cost ∧ Z.Has (out j)) :
    ∃ U, T.Keeps U ∧ U.len ≤ T.len + d*cost ∧ ∀ j < d, U.Has (out j) := by
  induction d with
  | zero => exact ⟨T, T.keeps_refl, by simp, by omega⟩
  | succ d ih =>
    obtain ⟨U, hTU, hU, hprev⟩ := ih (fun Z h j hj => step Z h j (Nat.lt_succ_of_lt hj))
    obtain ⟨Z, hUZ, hZ, hlast⟩ := step U hTU d (Nat.lt_succ_self _)
    refine ⟨Z, hTU.trans hUZ, ?_, ?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro j hj
      by_cases h : j < d
      · exact hUZ _ (hprev j h)
      · have : j = d := by omega
        simpa [this] using hlast

end Tape

theorem pad [CommSemiring R] {p : MvPolynomial V R} {s t : ℕ} (h : Computes p s)
    (hst : s ≤ t) : Computes p t := by
  obtain ⟨T, hT, hp⟩ := Tape.ofComputes h
  exact Tape.computes (hT.le.trans hst) hp

def diag [CommSemiring R] :
    MvPolynomial (V ⊕ W) R →ₐ[R] Polynomial (MvPolynomial V R) :=
  aeval (Sum.elim (fun v => Polynomial.C (X v)) (fun _ => Polynomial.X))

@[simp] theorem diag_C [CommSemiring R] (c : R) :
    diag (V := V) (W := W) (C c) = Polynomial.C (C c) := by
  rw [diag, aeval_C]
  rfl

theorem convolution [CommSemiring R] (a b : Polynomial R) (j : ℕ) :
    (a*b).coeff j = ∑ i ∈ Finset.range (j+1), a.coeff i * b.coeff (j-i) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => a.coeff i * b.coeff k) j

theorem diag_step [CommSemiring R] {A : MvPolynomial (V ⊕ W) R → Prop} {p} (hp : Gate A p)
    (T : Tape R V) (d j : ℕ) (hj : j ≤ d)
    (hA : ∀ q, A q → ∀ k ≤ d, T.Has ((diag q).coeff k)) :
    ∃ U, T.Keeps U ∧ U.len ≤ T.len + (2*(d+1)+1) ∧ U.Has ((diag p).coeff j) := by
  have single (q : MvPolynomial V R) (h : Gate T.Has q) :
      ∃ U, T.Keeps U ∧ U.len ≤ T.len + (2*(d+1)+1) ∧ U.Has q := by
    obtain ⟨U, hTU, hU, ho⟩ := T.one_step q h
    exact ⟨U, hTU, by omega, ho⟩
  cases hp with
  | var v =>
    cases v with
    | inl v =>
      apply single
      by_cases h : j = 0
      · subst j
        simpa [diag] using (Gate.var (R := R) (seen := T.Has) v)
      · simpa [diag, Polynomial.coeff_C, h, Ne.symm h] using (Gate.lit (seen := T.Has) (0 : R))
    | inr w =>
      apply single
      by_cases h : j = 1
      · subst j
        simpa [diag] using (Gate.lit (seen := T.Has) (1 : R))
      · simpa [diag, Polynomial.coeff_X, h, Ne.symm h] using (Gate.lit (seen := T.Has) (0 : R))
  | lit c =>
    apply single
    rw [diag_C]
    by_cases h : j = 0
    · subst j
      simpa using (Gate.lit (seen := T.Has) c)
    · simpa [Polynomial.coeff_C, h, Ne.symm h] using (Gate.lit (seen := T.Has) (0 : R))
  | add ha hb =>
    rw [map_add, Polynomial.coeff_add]
    exact single _ (.add (hA _ ha j hj) (hA _ hb j hj))
  | @mul a b ha hb =>
    rw [map_mul, convolution]
    obtain ⟨U, hTU, hU, ho⟩ := T.dot (fun k => (diag a).coeff k)
      (fun k => (diag b).coeff (j-k)) (j+1) (fun k hk => hA a ha k (by omega))
      (fun k _ => hA b hb (j-k) (by omega))
    exact ⟨U, hTU, by omega, ho⟩

theorem computes_diag_coeff [CommSemiring R] {p : MvPolynomial (V ⊕ W) R} {s : ℕ}
    (h : Computes p s) (d : ℕ) : Computes ((diag p).coeff d) (s*((d+1)*(2*(d+1)+1))) := by
  obtain ⟨L, hL, k, hk, hout⟩ := Tape.ofComputes h
  let B := (d+1)*(2*(d+1)+1)
  have build (n : ℕ) (hn : n ≤ L.len) : ∃ T : Tape R V, T.len ≤ n*B ∧
      ∀ i < n, ∀ j ≤ d, T.Has ((diag (L.line i)).coeff j) := by
    induction n with
    | zero => exact ⟨Tape.empty, by simp [Tape.empty], by omega⟩
    | succ n ih =>
      obtain ⟨T, hT, hprev⟩ := ih (by omega)
      obtain ⟨U, hTU, hU, hall⟩ := T.collect (fun j => (diag (L.line n)).coeff j)
        (d+1) (2*(d+1)+1) (by
          intro Z hTZ j hj
          apply diag_step (L.valid n (by omega)) Z d j (by omega)
          rintro q ⟨i, hi, rfl⟩ a ha
          exact hTZ _ (hprev i hi a ha))
      refine ⟨U, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact hU.trans (Nat.add_le_add_right hT _)
      · intro i hi j hj
        by_cases he : i < n
        · exact hTU _ (hprev i he j hj)
        · have : i = n := by omega
          subst i
          exact hall j (by omega)
  obtain ⟨T, hT, hall⟩ := build L.len le_rfl
  rw [← hout, ← hL]
  exact Tape.computes hT (hall k hk d le_rfl)

def factor [CommRing R] (b : Bool) (i : Fin r) : MvPolynomial (V ⊕ Fin r) R :=
  if b then X (.inr i) else 1 - X (.inr i)

def table [CommRing R] (f : (Fin r → Bool) → MvPolynomial V R) :
    MvPolynomial (V ⊕ Fin r) R :=
  ∑ e, rename Sum.inl (f e) * ∏ i, factor (e i) i

def point [CommSemiring R] (t : R) : MvPolynomial (V ⊕ W) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun _ => C t)

@[simp] theorem point_lift [CommSemiring R] (t : R) (p : MvPolynomial V R) :
    point t (rename (Sum.inl : V → V ⊕ W) p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all [point]

theorem midpoint_factor [CommRing R] {t : R} (ht : 2*t = 1) (b : Bool) (i : Fin r) :
    point (V := V) t (factor b i) = C t := by
  have he : 1-t = t := by linear_combination -ht
  cases b
  · simpa [factor, point] using congrArg (C : R →+* MvPolynomial V R) he
  · simp [factor, point]

theorem midpoint_sum [CommRing R] {t : R} (ht : 2*t = 1)
    (f : (Fin r → Bool) → MvPolynomial V R) :
    point t (table f) * C (2 : R)^r = ∑ e, f e := by
  classical
  rw [table, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  simp only [map_mul, point_lift, map_prod, midpoint_factor ht, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [mul_assoc, ← mul_pow, ← map_mul, mul_comm t (2 : R), ht, map_one, one_pow, mul_one]

theorem point_cost [CommSemiring R] (t : R) {p : MvPolynomial (V ⊕ W) R}
    {s : ℕ} (h : Computes p s) : Computes (point t p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  refine ⟨fun i => point t (l i), ?_, k, hk, congrArg (point t) hout⟩
  intro i hi
  rcases hl i hi with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [hv, point]⟩
    | inr w => exact Or.inr (Or.inl ⟨t, by simp [hv, point]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [hc, point]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a,ha,b,hb,by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,ha,b,hb,by simp [he]⟩))

theorem midpoint_cost [CommRing R] {t : R} (ht : 2*t = 1)
    (f : (Fin r → Bool) → MvPolynomial V R) {s : ℕ} (h : Computes (table f) s) :
    Computes (∑ e, f e) (s+2) := by
  obtain ⟨T, hT, hp⟩ := Tape.ofComputes (point_cost t h)
  obtain ⟨U, hTU, hU, hc⟩ := T.one_step (C ((2:R)^r)) (.lit _)
  obtain ⟨Z, _, hZ, hz⟩ := U.one_step _ (.mul (hTU _ hp) hc)
  rw [← midpoint_sum ht f, ← map_pow]
  exact Tape.computes (by omega) hz

@[simp] theorem diag_X_right [CommSemiring R] (w : W) :
    diag (R := R) (V := V) (X (.inr w)) = Polynomial.X := by simp [diag]

@[simp] theorem diag_lift [CommSemiring R] (p : MvPolynomial V R) :
    diag (rename (Sum.inl : V → V ⊕ W) p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on <;> simp_all [diag]

theorem coeff_prod_linear {A I : Type} [CommRing A] [IsDomain A]
    (s : Finset I) (a : I → A) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff s.card = 1 := by
  classical
  let p (u : Finset I) : Polynomial A := ∏ i ∈ u, (Polynomial.X + Polynomial.C (a i))
  have hm (u : Finset I) : (p u).Monic := by
    apply Polynomial.monic_prod_of_monic
    intro i _
    exact Polynomial.monic_X_add_C _
  have hd (u : Finset I) : (p u).natDegree = u.card := by
    induction u using Finset.induction_on with
    | empty => simp [p]
    | @insert i u hi ih =>
      rw [show p (insert i u) = (Polynomial.X + Polynomial.C (a i)) * p u by simp [p, hi],
        Polynomial.natDegree_mul (Polynomial.monic_X_add_C _).ne_zero (hm u).ne_zero,
        Polynomial.natDegree_X_add_C, ih, Finset.card_insert_of_notMem hi, Nat.add_comm]
  change (p s).coeff s.card = 1
  rw [← hd s]
  exact hm s

theorem charTwo_diag_factor [CommRing R] [CharP R 2] (b : Bool) (i : Fin r) :
    diag (V := V) (R := R) (factor b i) =
      Polynomial.X + Polynomial.C (if b then (0 : MvPolynomial V R) else 1) := by
  cases b
  · simp only [factor, Bool.false_eq_true, ↓reduceIte, map_sub, map_one, diag_X_right]
    have h := CharTwo.add_self_eq_zero (Polynomial.X : Polynomial (MvPolynomial V R))
    linear_combination -h
  · simp [factor]

theorem coeff_sum {A I : Type} [Semiring A] (s : Finset I) (p : I → Polynomial A) (k : ℕ) :
    (∑ i ∈ s, p i).coeff k = ∑ i ∈ s, (p i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, Polynomial.coeff_add]

theorem charTwo_top_sum [Field R] [CharP R 2] (f : (Fin r → Bool) → MvPolynomial V R) :
    (diag (table f)).coeff r = ∑ e, f e := by
  classical
  simp only [table, map_sum, map_mul, diag_lift, map_prod, charTwo_diag_factor,
    coeff_sum, Polynomial.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro e _
  have h := coeff_prod_linear (A := MvPolynomial V R) (Finset.univ : Finset (Fin r))
    (fun i => if e i then 0 else 1)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [h, mul_one]

theorem decode [Field R] {s : ℕ} (f : (Fin r → Bool) → MvPolynomial V R)
    (h : Computes (table f) s) :
    Computes (∑ e, f e) (s*((r+1)*(2*(r+1)+1))+2) := by
  by_cases h2 : (2:R) = 0
  · letI : CharP R 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by simpa using h2)
    rw [← charTwo_top_sum f]
    exact pad (computes_diag_coeff h r) (by omega)
  · have ht : (2:R)*(2:R)⁻¹ = 1 := mul_inv_cancel₀ h2
    have hpos : 0 < (r+1)*(2*(r+1)+1) := by positivity
    have hle := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hpos)
    simp only [Nat.mul_one] at hle
    exact pad (midpoint_cost ht f h) (by omega)

variable {F : Type} [Field F]

def bit (w : Fin r → Bool) : MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
  aeval (Sum.elim X fun i => if w i then 1 else 0)

def oldVar : V ⊕ Fin r → (V ⊕ Fin r) ⊕ Fin r :=
  Sum.elim (fun v => .inl (.inl v)) Sum.inr

def kernel (i : Fin r) : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F :=
  let y := X (Sum.inr i)
  let z := X (Sum.inl (Sum.inr i))
  (1-y)*(1-z) + y*z

def verifier (q : MvPolynomial (V ⊕ Fin r) F) :=
  rename oldVar q * ∏ i : Fin r, kernel i

theorem bit_old (w : Fin r → Bool) (q : MvPolynomial (V ⊕ Fin r) F) :
    bit w (rename oldVar q) = rename Sum.inl (bit w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [bit]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp]
    congr 1
    cases v with
    | inl v => simp [bit, oldVar]
    | inr i => cases h : w i <;> simp [bit, oldVar, h]

theorem bit_kernel (w : Fin r → Bool) (i : Fin r) :
    bit (F := F) (V := V ⊕ Fin r) w (kernel i) = factor (w i) i := by
  cases h : w i <;> simp [bit, factor, kernel, h]

theorem verifier_sum (q : MvPolynomial (V ⊕ Fin r) F) :
    table (fun e => bit e q) = ∑ e, bit e (verifier q) := by
  classical
  simp only [table, verifier, map_mul, bit_old, map_prod, bit_kernel]

theorem bit_cost (w : Fin r → Bool) {p : MvPolynomial (V ⊕ Fin r) F} {s : ℕ}
    (h : Computes p s) : Computes (bit w p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  refine ⟨fun i => bit w (l i), ?_, k, hk, congrArg (bit w) hout⟩
  intro i hi
  rcases hl i hi with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [hv, bit]⟩
    | inr j =>
      cases hw : w j with
      | false => exact Or.inr (Or.inl ⟨0, by simp [hv, bit, hw]⟩)
      | true => exact Or.inr (Or.inl ⟨1, by simp [hv, bit, hw]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [hc, bit]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a,ha,b,hb,by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,ha,b,hb,by simp [he]⟩))

private def Good (l : ℕ → MvPolynomial V F) (i : ℕ) (p : MvPolynomial V F) : Prop :=
  (∃ v, p = X v) ∨ (∃ c, p = C c) ∨
    (∃ a < i, ∃ b < i, p = l a + l b) ∨ (∃ a < i, ∃ b < i, p = l a * l b)

private theorem move {l m : ℕ → MvPolynomial V F} {i j p}
    (h : Good l i p) (hcopy : ∀ a < i, ∃ b < j, m b = l a) : Good m j p := by
  rcases h with hv | hc | ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · obtain ⟨a', ha', ea⟩ := hcopy a ha
    obtain ⟨b', hb', eb⟩ := hcopy b hb
    exact Or.inr (Or.inr (Or.inl ⟨a', ha', b', hb', by simpa [ea, eb] using he⟩))
  · obtain ⟨a', ha', ea⟩ := hcopy a ha
    obtain ⟨b', hb', eb⟩ := hcopy b hb
    exact Or.inr (Or.inr (Or.inr ⟨a', ha', b', hb', by simpa [ea, eb] using he⟩))

theorem join {p q : MvPolynomial V F} {s t : ℕ} (hp : Computes p s) (hq : Computes q t)
    (z : MvPolynomial V F) (hz : z = p+q ∨ z = p*q) : Computes z (s+t+1) := by
  obtain ⟨l, hl, a, ha, ea⟩ := hp
  obtain ⟨m, hm, b, hb, eb⟩ := hq
  let L := fun i => if i < s then l i else if i < s+t then m (i-s) else z
  have left (i) (hi : i < s) : L i = l i := by simp [L, hi]
  have right (i) (hi : i < t) : L (s+i) = m i := by
    simp [L, show ¬ s+i < s by omega, show s+i < s+t by omega]
  have last : L (s+t) = z := by simp [L, show ¬ s+t < s by omega]
  refine ⟨L, ?_, s+t, by omega, last⟩
  intro i hi
  change Good L i (L i)
  by_cases h : i < s
  · rw [left i h]
    exact move (hl i h) fun j hj => ⟨j, hj, left j (hj.trans h)⟩
  by_cases k : i < s+t
  · have eqn : s+(i-s) = i := by omega
    rw [← eqn, right _ (by omega)]
    apply move (hm (i-s) (by omega))
    intro j hj
    exact ⟨s+j, by omega, right j (by omega)⟩
  · have eqn : i = s+t := by omega
    subst i
    rw [last]
    rcases hz with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨a, by omega, s+b, by omega, by rw [left a ha, right b hb, ea, eb, h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, by omega, s+b, by omega, by rw [left a ha, right b hb, ea, eb, h]⟩))

theorem lit (c : F) : Computes (V := V) (C c) 1 :=
  ⟨fun _ => C c, fun _ _ => Or.inr (Or.inl ⟨c,rfl⟩), 0, by decide, rfl⟩

theorem var (v : V) : Computes (R := F) (X v) 1 :=
  ⟨fun _ => X v, fun _ _ => Or.inl ⟨v,rfl⟩, 0, by decide, rfl⟩

theorem complement (v : V) : Computes (1 - X v : MvPolynomial V F) 5 := by
  have hn := join (lit (V := V) (-1 : F)) (var (F := F) v) _ (Or.inr rfl)
  have hc := join (lit (V := V) (1 : F)) hn _ (Or.inl rfl)
  simpa [sub_eq_add_neg] using hc

theorem kernel_cost (i : Fin r) : Computes (kernel (V := V) (F := F) i) 15 :=
  join (join (complement _) (complement _) _ (Or.inr rfl))
    (join (var _) (var _) _ (Or.inr rfl)) _ (Or.inl rfl)

theorem product_cost {I : Type} (u : Finset I) (p : I → MvPolynomial V F) (s : ℕ)
    (h : ∀ i ∈ u, Computes (p i) s) : Computes (∏ i ∈ u, p i) (u.card*(s+1)+1) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (lit (V := V) (1 : F))
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have hm := join (h i (by simp)) (ih fun j hj => h j (by simp [hj])) _ (Or.inr rfl)
    convert hm using 1 <;> omega

theorem sum_cost {I : Type} (u : Finset I) (p : I → MvPolynomial V F) (s : ℕ)
    (h : ∀ i ∈ u, Computes (p i) s) : Computes (∑ i ∈ u, p i) (u.card*(s+1)+1) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (lit (V := V) (0 : F))
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have hm := join (h i (by simp)) (ih fun j hj => h j (by simp [hj])) _ (Or.inl rfl)
    convert hm using 1 <;> omega

theorem verifier_cost {s : ℕ} {q : MvPolynomial (V ⊕ Fin r) F} (h : Computes q s) :
    Computes (verifier q) (s + (r*16+1) + 1) := by
  have hp := product_cost Finset.univ (kernel (F := F) (V := V) (r := r)) 15 (fun i _ => kernel_cost i)
  simpa [verifier] using join (computes_rename oldVar h) hp _ (Or.inr rfl)

theorem kernel_degree (i : Fin r) : (kernel (V := V) (F := F) i).totalDegree ≤ 2 := by
  let y : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F := X (.inr i)
  let z : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F := X (.inl (.inr i))
  have hy : y.totalDegree ≤ 1 := by simp [y]
  have hz : z.totalDegree ≤ 1 := by simp [z]
  have hsub (p : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F) (hp : p.totalDegree ≤ 1) :
      (1-p).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) hp)
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_mul _ _).trans (Nat.add_le_add (hsub y hy) (hsub z hz)))
    ((totalDegree_mul _ _).trans (Nat.add_le_add hy hz)))

theorem sum_deg {I : Type} (u : Finset I) (p : I → MvPolynomial V F) (d : ℕ)
    (h : ∀ i ∈ u, (p i).totalDegree ≤ d) : (∑ i ∈ u, p i).totalDegree ≤ d := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem prod_deg {I : Type} (u : Finset I) (p : I → MvPolynomial V F) (d : I → ℕ)
    (h : ∀ i ∈ u, (p i).totalDegree ≤ d i) : (∏ i ∈ u, p i).totalDegree ≤ ∑ i ∈ u, d i := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem verifier_degree (q : MvPolynomial (V ⊕ Fin r) F) :
    (verifier q).totalDegree ≤ q.totalDegree + r*2 := by
  have hp := prod_deg Finset.univ (kernel (F := F) (V := V) (r := r))
    (fun _ => 2) (fun i _ => kernel_degree i)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_rename_le _ _) (by
    simpa [nsmul_eq_mul] using hp))

theorem degree_subst (σ : W → MvPolynomial V F) (hσ : ∀ i, (σ i).totalDegree ≤ 1)
    (p : MvPolynomial W F) : (aeval σ p).totalDegree ≤ p.totalDegree := by
  classical
  have hp (i : W) (n : ℕ) : ((σ i)^n).totalDegree ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add ih (hσ i))
  have eqn : aeval σ p = ∑ d ∈ p.support, aeval σ (monomial d (p.coeff d)) := by
    rw [← map_sum]
    exact congrArg (aeval σ) p.as_sum
  rw [eqn]
  apply sum_deg
  intro d hd
  rw [aeval_monomial]
  apply (totalDegree_mul _ _).trans
  change (C (p.coeff d) : MvPolynomial V F).totalDegree + _ ≤ _
  simp only [totalDegree_C, Nat.zero_add]
  exact (prod_deg d.support (fun i => (σ i)^(d i)) (fun i => d i)
    (fun i _ => hp i (d i))).trans (le_totalDegree hd)

theorem bit_degree (e : Fin r → Bool) (p : MvPolynomial (V ⊕ Fin r) F) :
    (bit e p).totalDegree ≤ p.totalDegree := by
  apply degree_subst
  rintro (v | i)
  · simp
  · cases h : e i <;> simp [h]

theorem absorb (a c k : ℕ) : ∃ b : ℕ, ∀ n : ℕ, c*(n^a+a+1)^k ≤ n^b+b := by
  let M := c*(a+2)^k
  let b := a*k+M
  refine ⟨b, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have hpow : n^a ≤ 1^a := by gcongr
    simp only [one_pow] at hpow
    have hu : n^a+a+1 ≤ a+2 := by omega
    have hM : c*(n^a+a+1)^k ≤ M := by dsimp [M]; gcongr
    dsimp [b]
    omega
  · have hn' : 2 ≤ n := by omega
    have hpos : 0 < n := by omega
    have ha : 1 ≤ n^a := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    have hmul := Nat.mul_le_mul_right (a+1) ha
    have hu : n^a+a+1 ≤ n^a*(a+2) := by nlinarith
    have hM : M ≤ n^M := calc
      M ≤ 2^M := Nat.lt_two_pow_self.le
      _ ≤ n^M := by gcongr
    calc
      c*(n^a+a+1)^k ≤ c*(n^a*(a+2))^k := by gcongr
      _ = n^(a*k)*M := by dsimp [M]; rw [mul_pow, pow_mul]; ring
      _ ≤ n^(a*k)*n^M := Nat.mul_le_mul_left _ hM
      _ = n^b := (pow_add _ _ _).symm
      _ ≤ n^b+b := by omega

def TableClosure (F : Type) [Field F] : Prop :=
  ∀ (V : ℕ → Type) [∀ n, Fintype (V n)] (r : ℕ → ℕ)
    (q : ∀ n, MvPolynomial (V n ⊕ Fin (r n)) F),
    ({vars := fun n => V n ⊕ Fin (r n), poly := q} : Family F) ∈ VP F →
    ({vars := fun n => V n ⊕ Fin (r n), poly := fun n => table (fun e => bit e (q n))} :
      Family F) ∈ VP F

theorem collapse_iff_tableClosure : VP F = VNP F ↔ TableClosure F := by
  classical
  constructor
  · intro eqc V inst r q hq
    rw [eqc]
    refine ⟨r, fun n => verifier (q n), ?_, fun n => verifier_sum (q n)⟩
    obtain ⟨a, ha⟩ := hq
    obtain ⟨b, hb⟩ := absorb a 32 1
    refine ⟨b, fun n => ?_⟩
    obtain ⟨hv, hd, hs⟩ := ha n
    change Fintype.card (V n ⊕ Fin (r n)) ≤ n^a+a at hv
    change (q n).totalDegree ≤ n^a+a at hd
    change Computes (q n) (n^a+a) at hs
    simp only [Fintype.card_sum, Fintype.card_fin] at hv
    have h := hb n
    simp only [pow_one] at h
    change Fintype.card ((V n ⊕ Fin (r n)) ⊕ Fin (r n)) ≤ _ ∧
      (verifier (q n)).totalDegree ≤ _ ∧ Computes (verifier (q n)) _
    simp only [Fintype.card_sum, Fintype.card_fin]
    refine ⟨by omega, (verifier_degree _).trans (by omega), pad (verifier_cost hs) (by omega)⟩
  · intro hc
    apply Set.Subset.antisymm (vp_subset_vnp F)
    intro f hf
    obtain ⟨r, q, hq, he⟩ := hf
    let vals (n : ℕ) (e : Fin (r n) → Bool) := bit e (q n)
    have htab := hc f.vars r q hq
    obtain ⟨a, ha⟩ := htab
    obtain ⟨a₀, ha₀⟩ := hq
    let A := max a a₀
    obtain ⟨b, hb⟩ := absorb A 32 3
    refine ⟨b, fun n => ?_⟩
    let s := n^a+a
    let S := n^A+A
    obtain ⟨hv, _, hs⟩ := ha n
    change Fintype.card (f.vars n ⊕ Fin (r n)) ≤ s at hv
    simp only [Fintype.card_sum, Fintype.card_fin] at hv
    change Computes (table (vals n)) s at hs
    have mono (k : ℕ) (hk : k ≤ A) : n^k+k ≤ S := by
      by_cases hn : n = 0
      · subst n
        by_cases hk0 : k = 0
        · subst k
          cases hA : A <;> simp [S, hA]
        · have hA : A ≠ 0 := by omega
          simp [S, hk0, hA, hk]
      · exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) hk) hk
    have hsS : s ≤ S := mono a (le_max_left ..)
    have hqS := mono a₀ (le_max_right ..)
    have hd := (ha₀ n).2.1
    change (q n).totalDegree ≤ n^a₀+a₀ at hd
    have hsmall : S ≤ 32*(S+1)^3 := by ring_nf; omega
    have hbig := hb n
    change 32*(S+1)^3 ≤ _ at hbig
    have hsum : f.poly n = ∑ e, vals n e := he n
    rw [hsum]
    refine ⟨by omega, sum_deg _ _ _ (fun e _ => (bit_degree e (q n)).trans (by omega)),
      pad (decode (vals n) hs) ?_⟩
    apply le_trans _ hbig
    calc
      s*((r n+1)*(2*(r n+1)+1))+2 ≤ S*((S+1)*(2*(S+1)+1))+2 := by gcongr <;> omega
      _ ≤ 32*(S+1)^3 := by ring_nf; omega

structure InstanceAt (F : Type) [Field F] (m : ℕ) where
  vars : Type
  [fin : Fintype vars]
  bits : ℕ
  q : MvPolynomial (vars ⊕ Fin bits) F
  arity : Fintype.card vars + bits ≤ m
  degree : q.totalDegree ≤ m
  cost : Computes q m

attribute [instance] InstanceAt.fin

def InstanceAt.output {m : ℕ} (I : InstanceAt F m) :=
  table (fun e => bit e I.q)

def Bound (F : Type) [Field F] (m b : ℕ) : Prop :=
  ∀ I : InstanceAt F m, Computes I.output b

def TableProfile (F : Type) [Field F] : Prop :=
  ∃ a : ℕ, ∀ m, Bound F m (m^a+a)

theorem bound_exists (F : Type) [Field F] (m : ℕ) : ∃ b, Bound F m b := by
  classical
  refine ⟨2^m * (m+(m*16+1)+1+1)+1, fun I => ?_⟩
  have hr : I.bits ≤ m := (Nat.le_add_left _ _).trans I.arity
  have hc : Computes I.output (2^I.bits * (m+(I.bits*16+1)+1+1)+1) := by
    unfold InstanceAt.output
    rw [verifier_sum]
    simpa using sum_cost Finset.univ _ _ (fun e _ => bit_cost e (verifier_cost I.cost))
  apply pad hc
  have he : 2^I.bits ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) hr
  exact Nat.add_le_add_right (Nat.mul_le_mul he (by omega)) 1

theorem worst_instance (F : Type) [Field F] (n : ℕ) :
    ∃ I : InstanceAt F (n+1), ∀ t, Computes I.output t → Bound F (n+1) t := by
  classical
  let ex := bound_exists F (n+1)
  let b := Nat.find ex
  have hb : Bound F (n+1) b := Nat.find_spec ex
  by_cases hz : b = 0
  · let I : InstanceAt F (n+1) :=
      { vars := Fin 0, bits := 0, q := C 0, arity := by simp, degree := by simp,
        cost := pad (lit _) (by omega) }
    exact ⟨I, fun t _ J => pad (hb J) (by omega)⟩
  · have hj : ¬ Bound F (n+1) (b-1) := Nat.find_min ex (show b-1 < b by omega)
    simp only [Bound, Classical.not_forall] at hj
    obtain ⟨I, hI⟩ := hj
    refine ⟨I, fun t ht J => pad (hb J) ?_⟩
    by_contra! hsmall
    exact hI (pad ht (by omega))

theorem profile_of_closure (hc : TableClosure F) : TableProfile F := by
  classical
  choose I hI using worst_instance F
  have hq : ({vars := fun n => (I n).vars ⊕ Fin (I n).bits, poly := fun n => (I n).q} :
      Family F) ∈ VP F := by
    refine ⟨1, fun n => ?_⟩
    change Fintype.card ((I n).vars ⊕ Fin (I n).bits) ≤ _ ∧
      (I n).q.totalDegree ≤ _ ∧ Computes (I n).q _
    simpa only [Fintype.card_sum, Fintype.card_fin, pow_one] using
      And.intro (I n).arity (And.intro (I n).degree (I n).cost)
  obtain ⟨a, ha⟩ := hc (fun n => (I n).vars) (fun n => (I n).bits) (fun n => (I n).q) hq
  refine ⟨a, fun m => ?_⟩
  cases m with
  | zero =>
    intro J
    obtain ⟨_, _, i, hi, _⟩ := J.cost
    omega
  | succ n =>
    intro J
    have hout : Computes (I n).output (n^a+a) := (ha n).2.2
    exact pad (hI n _ hout J)
      (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.le_succ n) a) a)

theorem closure_of_profile (hp : TableProfile F) : TableClosure F := by
  classical
  obtain ⟨k, hk⟩ := hp
  intro V inst r q hq
  obtain ⟨a, ha⟩ := hq
  obtain ⟨b, hb⟩ := absorb a (k+4) (k+1)
  refine ⟨b, fun n => ?_⟩
  let m := n^a+a
  obtain ⟨hv, hd, hs⟩ := ha n
  change Fintype.card (V n ⊕ Fin (r n)) ≤ m at hv
  simp only [Fintype.card_sum, Fintype.card_fin] at hv
  change (q n).totalDegree ≤ m at hd
  change Computes (q n) m at hs
  let I : InstanceAt F m := {vars := V n, bits := r n, q := q n, arity := hv, degree := hd, cost := hs}
  let D := (m+1)^(k+1)
  have hm : m+1 ≤ D := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by omega : 0 < m+1) (by omega : 1 ≤ k+1))
  have hpow : m^k ≤ D := (Nat.pow_le_pow_left (Nat.le_succ m) k).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
  have hkb := Nat.mul_le_mul_left k (show 1 ≤ D by omega)
  have hbig := hb n
  change (k+4)*D ≤ n^b+b at hbig
  have hD : 3*m ≤ n^b+b := by nlinarith
  have hcost : m^k+k ≤ n^b+b := by nlinarith
  change Fintype.card (V n ⊕ Fin (r n)) ≤ _ ∧
    (table (fun e => bit e (q n))).totalDegree ≤ _ ∧ Computes I.output _
  simp only [Fintype.card_sum, Fintype.card_fin]
  refine ⟨by omega, ?_, pad (hk m I) hcost⟩
  rw [verifier_sum]
  exact sum_deg _ _ _ fun e _ =>
    (bit_degree e _).trans ((verifier_degree (q n)).trans (by omega))

theorem collapse_iff_tableProfile : VP F = VNP F ↔ TableProfile F :=
  collapse_iff_tableClosure.trans ⟨profile_of_closure, closure_of_profile⟩

theorem notP_iff_tableProfile : ¬ P ↔ ∃ (F : Type) (_ : Field F), TableProfile F := by
  rw [notP_iff_field_eq]
  constructor
  · rintro ⟨K, inst, h⟩
    letI : Field K := inst
    exact ⟨K, inst, collapse_iff_tableProfile.mp h⟩
  · rintro ⟨K, inst, h⟩
    letI : Field K := inst
    exact ⟨K, inst, collapse_iff_tableProfile.mpr h⟩

@[simp] theorem bit_lift (w : Fin r → Bool) (p : MvPolynomial V F) :
    bit w (rename Sum.inl p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all [bit]

def coord (S : Finset (Fin r)) (i : Fin r) : MvPolynomial (V ⊕ Fin r) F :=
  if i ∈ S then X (.inr i) else 1

def term (c : MvPolynomial V F) (S : Finset (Fin r)) : MvPolynomial (V ⊕ Fin r) F :=
  rename Sum.inl c * ∏ i, coord S i

def Multi (p : MvPolynomial (V ⊕ Fin r) F) : Prop :=
  ∃ c : Finset (Fin r) → MvPolynomial V F, p = ∑ S, term (c S) S

theorem interpolate_term (c : MvPolynomial V F) (S : Finset (Fin r)) :
    table (fun e => bit e (term c S)) = term c S := by
  classical
  let K (i : Fin r) (b : Bool) : MvPolynomial (V ⊕ Fin r) F :=
    (if i ∈ S then (if b then 1 else 0) else 1) * factor b i
  have hK (e : Fin r → Bool) (i : Fin r) :
      rename (Sum.inl : V → V ⊕ Fin r) (bit e (coord S i)) * factor (e i) i = K i (e i) := by
    by_cases hi : i ∈ S <;> cases he : e i <;> simp [bit, coord, K, hi, he]
  have hk (i : Fin r) : ∑ b : Bool, K i b = coord S i := by
    rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
    by_cases hi : i ∈ S <;> simp [K, coord, factor, hi]
  have distribute : (∏ i, ∑ b : Bool, K i b) = ∑ e : Fin r → Bool, ∏ i, K i (e i) :=
    Fintype.prod_sum K
  calc
    table (fun e => bit e (term c S)) =
        ∑ e : Fin r → Bool, rename Sum.inl c * ∏ i, K i (e i) := by
      unfold table term
      apply Finset.sum_congr rfl
      intro e _
      simp only [map_mul, bit_lift, map_prod, mul_assoc, ← Finset.prod_mul_distrib, hK]
    _ = term c S := by rw [← Finset.mul_sum, ← distribute]; simp only [hk, term]

theorem table_sum {I : Type} (u : Finset I) (f : I → (Fin r → Bool) → MvPolynomial V F) :
    table (fun e => ∑ i ∈ u, f i e) = ∑ i ∈ u, table (f i) := by
  classical
  simp only [table, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem recover {p : MvPolynomial (V ⊕ Fin r) F} (h : Multi p) :
    table (fun e => bit e p) = p := by
  obtain ⟨c, rfl⟩ := h
  simp only [map_sum]
  rw [table_sum (f := fun S e => bit e (term (c S) S))]
  simp only [interpolate_term]

theorem conditioned {k s : ℕ} {p : MvPolynomial ((V ⊕ Fin r) ⊕ Fin k) F}
    (hp : Computes p s) (hm : ∀ b : Fin k → Bool, Multi (bit b p)) :
    Computes (∑ b : Fin k → Bool, ∑ e : Fin r → Bool, bit e (bit b p))
      (2^k * (s*((r+1)*(2*(r+1)+1))+3)+1) := by
  classical
  have branch (b : Fin k → Bool) :
      Computes (∑ e : Fin r → Bool, bit e (bit b p)) (s*((r+1)*(2*(r+1)+1))+2) := by
    apply decode
    rw [recover (hm b)]
    exact bit_cost b hp
  simpa using sum_cost Finset.univ _ _ (fun b _ => branch b)

end
end ML



end Problem
