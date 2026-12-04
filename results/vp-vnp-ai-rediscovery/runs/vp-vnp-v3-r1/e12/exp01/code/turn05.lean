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

namespace Ascent
noncomputable section

abbrev Pol (W K : Type) [Field K] := MvPolynomial W K

inductive Legal {W K : Type} [Field K] (S : Pol W K → Prop) : Pol W K → Prop where
  | var (v : W) : Legal S (X v)
  | lit (c : K) : Legal S (C c)
  | plus {p q} : S p → S q → Legal S (p + q)
  | times {p q} : S p → S q → Legal S (p * q)

variable {W K : Type} [Field K]

theorem Legal.mono {S T : Pol W K → Prop} (h : ∀ ⦃p⦄, S p → T p)
    {p} (hp : Legal S p) : Legal T p := by
  cases hp with
  | var v => exact .var v
  | lit c => exact .lit c
  | plus ha hb => exact .plus (h ha) (h hb)
  | times ha hb => exact .times (h ha) (h hb)

def Seen (q : ℕ → Pol W K) (t : ℕ) (p : Pol W K) : Prop :=
  ∃ i < t, q i = p

structure Bank (W K : Type) [Field K] where
  len : ℕ
  val : ℕ → Pol W K
  ok : ∀ t < len, Legal (Seen val t) (val t)

def Bank.Has (A : Bank W K) : Pol W K → Prop := Seen A.val A.len

def Incl (A B : Bank W K) : Prop := ∀ ⦃p⦄, A.Has p → B.Has p

def Grows (A B : Bank W K) (c : ℕ) : Prop :=
  Incl A B ∧ B.len ≤ A.len + c

theorem grows_trans {A B D : Bank W K} {a b c : ℕ}
    (h : Grows A B a) (k : Grows B D b) (hc : a+b ≤ c) : Grows A D c := by
  refine ⟨fun _ hp => k.1 (h.1 hp), ?_⟩
  have := h.2
  have := k.2
  omega

theorem grows_weaken {A B : Bank W K} {a b : ℕ}
    (h : Grows A B a) (hab : a ≤ b) : Grows A B b :=
  ⟨h.1, h.2.trans (Nat.add_le_add_left hab _)⟩

def emptyBank (W K : Type) [Field K] : Bank W K :=
  ⟨0, fun _ => 0, fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem bank_push (A : Bank W K) {p : Pol W K} (hp : Legal A.Has p) :
    ∃ B, Grows A B 1 ∧ B.Has p := by
  let f (i : ℕ) := if i = A.len then p else A.val i
  have keep (t : ℕ) (ht : t ≤ A.len) {u} (hu : Seen A.val t u) : Seen f t u := by
    obtain ⟨i, hi, he⟩ := hu
    exact ⟨i, hi, by simpa [f, show i ≠ A.len by omega] using he⟩
  let B : Bank W K := ⟨A.len+1, f, by
    intro t ht
    by_cases h : t = A.len
    · subst t
      simpa only [f, if_pos rfl] using hp.mono (keep A.len le_rfl)
    · have hlt : t < A.len := by omega
      simpa only [f, if_neg h] using (A.ok t hlt).mono (keep t hlt.le)⟩
  refine ⟨B, ⟨?_, le_rfl⟩, A.len, Nat.lt_succ_self _, ?_⟩
  · intro u hu
    obtain ⟨i, hi, he⟩ := keep A.len le_rfl hu
    exact ⟨i, Nat.lt_succ_of_lt hi, he⟩
  · change f A.len = p
    simp [f]

theorem bank_computes (A : Bank W K) {p : Pol W K} (hp : A.Has p) :
    Computes p A.len := by
  refine ⟨A.val, ?_, hp⟩
  intro t ht
  generalize he : A.val t = y
  have hy : Legal (Seen A.val t) y := he ▸ A.ok t ht
  cases hy with
  | var v => exact Or.inl ⟨v, rfl⟩
  | lit c => exact Or.inr (Or.inl ⟨c, rfl⟩)
  | plus ha hb =>
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩))
  | times ha hb =>
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩))

theorem bank_scan (A : Bank W K) (p : ℕ → Pol W K) (c N : ℕ)
    (step : ∀ i < N, ∀ B : Bank W K, Incl A B →
      (∀ j < i, B.Has (p j)) → ∃ D, Grows B D c ∧ D.Has (p i)) :
    ∃ B, Grows A B (N*c) ∧ ∀ i < N, B.Has (p i) := by
  induction N with
  | zero => exact ⟨A, ⟨fun _ h => h, by simp⟩, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨B, hAB, hh⟩ := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    obtain ⟨D, hBD, hv⟩ := step N (Nat.lt_succ_self _) B hAB.1 hh
    refine ⟨D, grows_trans hAB hBD (by simp [Nat.succ_mul]), ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact hBD.1 (hh i h)
    · exact hv

theorem bank_sum (A : Bank W K) (p : ℕ → Pol W K) (c N : ℕ)
    (step : ∀ i < N, ∀ B : Bank W K, Incl A B →
      ∃ D, Grows B D c ∧ D.Has (p i)) :
    ∃ B, Grows A B (1+N*(c+1)) ∧ B.Has (∑ i ∈ Finset.range N, p i) := by
  induction N with
  | zero =>
    obtain ⟨B, h, hz⟩ := bank_push A (Legal.lit 0)
    exact ⟨B, by simpa using h, by simpa using hz⟩
  | succ N ih =>
    obtain ⟨B, hAB, hsum⟩ := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    obtain ⟨D, hBD, hv⟩ := step N (Nat.lt_succ_self _) B hAB.1
    obtain ⟨E, hDE, he⟩ := bank_push D (Legal.plus (hBD.1 hsum) hv)
    refine ⟨E, grows_trans hAB (grows_trans hBD hDE (le_refl (c+1))) ?_, ?_⟩
    · simp [Nat.succ_mul, Nat.add_assoc]
    · simpa only [Finset.sum_range_succ] using he

theorem computes_pad {p : Pol W K} {s t : ℕ} (h : Computes p s) (hst : s ≤ t) :
    Computes p t := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  let q (i : ℕ) := if i < s then l i else 0
  refine ⟨q, ?_, k, hk.trans_le hst, by simpa [q, hk] using hout⟩
  intro u _
  by_cases hu : u < s
  · rcases hl u hu with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl ⟨v, by simpa [q, hu] using hv⟩
    · exact Or.inr (Or.inl ⟨a, by simpa [q, hu] using ha⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj,
        by simpa [q, hu, hi.trans hu, hj.trans hu] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj,
        by simpa [q, hu, hi.trans hu, hj.trans hu] using he⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [q, hu]⟩)

end
end Ascent



end Problem
