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

theorem keeps_push (T : Tape R V) (p) (hp : Gate T.Has p) : T.Keeps (T.push p hp) := by
  rintro q ⟨i, hi, hq⟩
  exact ⟨i, Nat.lt_succ_of_lt hi, by simpa [push, hi] using hq⟩

theorem has_push (T : Tape R V) (p) (hp : Gate T.Has p) : (T.push p hp).Has p :=
  ⟨T.len, Nat.lt_succ_self _, by simp [push]⟩

theorem one_step (T : Tape R V) (p) (hp : Gate T.Has p) :
    ∃ U, T.Keeps U ∧ U.len = T.len + 1 ∧ U.Has p :=
  ⟨_, T.keeps_push p hp, rfl, T.has_push p hp⟩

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
    obtain ⟨T, hT, hp⟩ := Tape.ofComputes (computes_diag_coeff h r)
    rw [← charTwo_top_sum f]
    exact Tape.computes (by omega) hp
  · have ht : (2:R)*(2:R)⁻¹ = 1 := mul_inv_cancel₀ h2
    obtain ⟨T, hT, hp⟩ := Tape.ofComputes (midpoint_cost ht f h)
    have hpos : 0 < (r+1)*(2*(r+1)+1) := by positivity
    have hle := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hpos)
    simp only [Nat.mul_one] at hle
    exact Tape.computes (by omega) hp

end
end ML



end Problem
