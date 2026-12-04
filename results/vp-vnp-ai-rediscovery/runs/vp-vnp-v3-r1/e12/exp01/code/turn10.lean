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

inductive Op (V L : Type) (t : ℕ) where
  | var (v : V)
  | lit (c : L)
  | add (i j : Fin t)
  | mul (i j : Fin t)

def Op.denote {V L : Type} [Field L] {t : ℕ}
    (q : ℕ → Pol V L) : Op V L t → Pol V L
  | .var v => X v
  | .lit c => C c
  | .add i j => q i + q j
  | .mul i j => q i * q j

theorem encode {V L : Type} [Field L] {p : Pol V L} {s : ℕ}
    (hp : Computes p s) :
    ∃ (q : ℕ → Pol V L) (op : (t : ℕ) → Op V L t),
      (∀ t < s, q t = (op t).denote q) ∧ ∃ k < s, q k = p := by
  classical
  obtain ⟨q, hq, hout⟩ := hp
  have hex (t : ℕ) : ∃ o : Op V L t, t < s → q t = o.denote q := by
    by_cases h : t < s
    · rcases hq t h with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
      · exact ⟨.var v, fun _ => hv⟩
      · exact ⟨.lit c, fun _ => hc⟩
      · exact ⟨.add ⟨i, hi⟩ ⟨j, hj⟩, fun _ => ha⟩
      · exact ⟨.mul ⟨i, hi⟩ ⟨j, hj⟩, fun _ => hm⟩
    · exact ⟨.lit 0, fun ht => (h ht).elim⟩
  exact ⟨q, fun t => (hex t).choose, fun t => (hex t).choose_spec, hout⟩

variable {V W K L : Type} [Field K]

def row {t : ℕ} (z : W) (x : V → W) (o : Op V L t)
    (u : Fin t → ℕ → Pol W K) : ℕ → Pol W K
  | 0 => X z
  | j+1 => match o with
    | .var v => if j = 0 then X (x v) else 0
    | .lit _ => 0
    | .add i k => u i (j+1) + u k (j+1)
    | .mul i k => ∑ a ∈ Finset.range (j+2), u i a * u k (j+1-a)

def piece (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (t : ℕ) : ℕ → Pol W K :=
  row (z t) x (op t) (fun i => piece z x op i.val)
termination_by t
decreasing_by exact i.isLt

theorem split_bound {a b j i k t : ℕ} (hab : a+b = j)
    (hj : 0 < j) (hi : i < t) (hk : k < t) :
    max 1 (a*(i+1)) + max 1 (b*(k+1)) ≤ j*(t+1) := by
  have h₁ := Nat.mul_le_mul_left a (show i+1 ≤ t by omega)
  have h₂ := Nat.mul_le_mul_left b (show k+1 ≤ t by omega)
  have h₃ : 2 ≤ j*(t+1) := calc
    2 = 1*2 := rfl
    _ ≤ _ := Nat.mul_le_mul hj (by omega)
  have h₄ : j*(t+1) = a*t + b*t + j := by
    rw [Nat.mul_add, Nat.mul_one, ← hab, Nat.add_mul]
  simp only [max_def]
  split_ifs <;> omega

theorem degree_sum_le {ι : Type} (S : Finset ι) (f : ι → Pol W K)
    (B : ℕ) (h : ∀ a ∈ S, (f a).totalDegree ≤ B) :
    (∑ a ∈ S, f a).totalDegree ≤ B :=
  (totalDegree_finsetSum S f).trans (Finset.sup_le h)

theorem piece_degree (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (t j : ℕ) :
    (piece (K := K) z x op t j).totalDegree ≤ max 1 (j*(t+1)) := by
  induction t using Nat.strong_induction_on generalizing j with
  | ind t ih =>
    rw [piece]
    cases j with
    | zero => simp [row]
    | succ j =>
      have hb (i : Fin t) :
          max 1 ((j+1)*(i.val+1)) ≤ max 1 ((j+1)*(t+1)) :=
        max_le_max_left _ (Nat.mul_le_mul_left _ (by have := i.isLt; omega))
      cases ho : op t with
      | var v =>
        by_cases hj : j = 0 <;> simp [row, hj]
      | lit c => simp [row]
      | add i k =>
        exact (totalDegree_add _ _).trans (max_le
          ((ih i i.isLt _).trans (hb i)) ((ih k k.isLt _).trans (hb k)))
      | mul i k =>
        apply degree_sum_le
        intro a ha
        have ha' := Finset.mem_range.mp ha
        exact (totalDegree_mul _ _).trans <| (Nat.add_le_add
          (ih i i.isLt _) (ih k k.isLt _)).trans <|
          (split_bound (show a+(j+1-a) = j+1 by omega)
            (by omega) i.isLt k.isLt).trans (le_max_right _ _)

inductive Legal {W K : Type} [Field K] (S : Pol W K → Prop) : Pol W K → Prop where
  | var (v : W) : Legal S (X v)
  | lit (c : K) : Legal S (C c)
  | plus {p q} : S p → S q → Legal S (p + q)
  | times {p q} : S p → S q → Legal S (p * q)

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
      have hf : f A.len = p := by simp [f]
      rw [hf]
      exact Legal.mono (S := A.Has) (T := Seen f A.len)
        (fun ⦃_⦄ hu => keep A.len le_rfl hu) hp
    · have hlt : t < A.len := by omega
      have hf : f t = A.val t := by simp [f, h]
      rw [hf]
      exact Legal.mono (S := Seen A.val t) (T := Seen f t)
        (fun ⦃_⦄ hu => keep t hlt.le hu) (A.ok t hlt)⟩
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

def slotCost (d : ℕ) := 1+(d+1)*2

theorem bank_slot (A : Bank W K) {t : ℕ} (z : W) (x : V → W)
    (o : Op V L t) (u : Fin t → ℕ → Pol W K) (d j : ℕ) (hj : j ≤ d)
    (hu : ∀ i a, a ≤ d → A.Has (u i a)) :
    ∃ B, Grows A B (slotCost d) ∧ B.Has (row z x o u j) := by
  have single {p : Pol W K} (h : Legal A.Has p) :
      ∃ B, Grows A B (slotCost d) ∧ B.Has p := by
    obtain ⟨B, hB, hp⟩ := bank_push A h
    exact ⟨B, grows_weaken hB (by unfold slotCost; omega), hp⟩
  cases j with
  | zero => exact single (.var z)
  | succ j =>
    cases o with
    | var v =>
      by_cases h : j = 0
      · simpa [row, h] using single (.var (x v))
      · simpa [row, h] using single (.lit 0)
    | lit c => simpa [row] using single (.lit 0)
    | add i k => exact single (.plus (hu i _ hj) (hu k _ hj))
    | mul i k =>
      obtain ⟨B, hB, hsum⟩ := bank_sum A (fun a => u i a * u k (j+1-a)) 1 (j+2)
        (fun a ha D hAD => bank_push D (.times
          (hAD (hu i a (by omega))) (hAD (hu k (j+1-a) (by omega)))))
      exact ⟨B, grows_weaken hB (by unfold slotCost; omega), hsum⟩

theorem bank_pieces (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (d n : ℕ) : ∃ B : Bank W K,
    B.len ≤ n*((d+1)*slotCost d) ∧ ∀ t < n, ∀ j ≤ d, B.Has (piece z x op t j) := by
  induction n with
  | zero => exact ⟨emptyBank W K, by simp [emptyBank], fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨A, hlen, hold⟩ := ih
    obtain ⟨B, hAB, hnew⟩ := bank_scan A (piece z x op n) (slotCost d) (d+1) (by
      intro j hj D hAD _
      rw [piece]
      exact bank_slot D (z n) x (op n) _ d j (by omega)
        (fun i a ha => hAD (hold i i.isLt a ha)))
    refine ⟨B, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact hAB.2.trans (Nat.add_le_add_right hlen _)
    · intro t ht j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
      · exact hAB.1 (hold t h j hj)
      · exact hnew j (by omega)

def tapeCost (s d : ℕ) := s*((d+1)*slotCost d) + (1+(d+1))

theorem pieces_circuit (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (s d k : ℕ) (hk : k < s) : ∃ m ≤ tapeCost s d,
    Computes (∑ j ∈ Finset.range (d+1), piece (K := K) z x op k j) m := by
  obtain ⟨A, ha, hp⟩ := bank_pieces (K := K) z x op d s
  obtain ⟨B, hB, hsum⟩ := bank_sum A (piece z x op k) 0 (d+1) (by
    intro j hj D hAD
    exact ⟨D, ⟨fun _ h => h, by simp⟩, hAD (hp k hk j (by omega))⟩)
  refine ⟨B.len, ?_, bank_computes B hsum⟩
  simpa [tapeCost] using hB.2.trans (Nat.add_le_add_right ha _)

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

variable [Field L]

def stretch : Pol V L →+* Polynomial (Pol V L) :=
  eval₂Hom (Polynomial.C.comp (MvPolynomial.C : L →+* Pol V L))
    (fun v => Polynomial.C (X v) * Polynomial.X)

theorem stretch_coeff_zero (p : Pol V L) :
    (stretch p).coeff 0 = C (constantCoeff p) := by
  have h : Polynomial.constantCoeff.comp (stretch (V := V) (L := L)) =
      MvPolynomial.C.comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [stretch]
  exact DFunLike.congr_fun h p

theorem stretch_eval_one (p : Pol V L) :
    Polynomial.eval 1 (stretch p) = p := by
  have h : (Polynomial.evalRingHom 1).comp (stretch (V := V) (L := L)) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [stretch]
  exact DFunLike.congr_fun h p

theorem piece_spec
    (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (q : ℕ → Pol V L) (s : ℕ)
    (hq : ∀ t < s, q t = (op t).denote q)
    (ψ : Pol W K →+* Pol V L)
    (hz : ∀ t < s, ψ (X (z t)) = C (constantCoeff (q t)))
    (hx : ∀ v, ψ (X (x v)) = X v)
    (t j : ℕ) (ht : t < s) :
    ψ (piece z x op t j) = (stretch (q t)).coeff j := by
  induction t using Nat.strong_induction_on generalizing j with
  | ind t ih =>
    rw [piece]
    cases j with
    | zero => exact (hz t ht).trans (stretch_coeff_zero _).symm
    | succ j =>
      have aux (i : Fin t) (b : ℕ) :
          ψ (piece z x op i.val b) = (stretch (q i)).coeff b := by
        apply ih i i.isLt
        exact lt_trans i.isLt ht
      have he := hq t ht
      cases ho : op t with
      | var v =>
        rw [ho] at he
        change q t = X v at he
        by_cases hj : j = 0 <;> simp [row, he, stretch, hx, hj, Polynomial.coeff_C]
      | lit c =>
        rw [ho] at he
        change q t = C c at he
        simp [row, he, stretch]
      | add i k =>
        rw [ho] at he
        change q t = q i + q k at he
        simp [row, he, aux]
      | mul i k =>
        rw [ho] at he
        change q t = q i * q k at he
        simp only [row, map_sum, map_mul, aux, he, Polynomial.coeff_mul]
        exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => (stretch (q i)).coeff a * (stretch (q k)).coeff b) (j+1)).symm

theorem stretch_natDegree (p : Pol V L) :
    (stretch p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [stretch, eval₂Hom_monomial]
  apply Polynomial.natDegree_mul_le.trans
  simp only [RingHom.comp_apply, Polynomial.natDegree_C, zero_add]
  change (∏ v ∈ d.support, (Polynomial.C (X v : Pol V L) * Polynomial.X) ^ d v).natDegree ≤ _
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ v ∈ d.support, d v := by
      apply Finset.sum_le_sum
      intro v _
      apply Polynomial.natDegree_pow_le.trans
      have h : (Polynomial.C (X v : Pol V L) * Polynomial.X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d v) h
    _ ≤ p.totalDegree := le_totalDegree hd

theorem reconstruct (p : Pol V L) (d : ℕ) (hd : p.totalDegree ≤ d) :
    ∑ j ∈ Finset.range (d+1), (stretch p).coeff j = p := by
  have hn := (stretch_natDegree p).trans hd
  calc
    _ = ∑ j ∈ Finset.range ((stretch p).natDegree+1), (stretch p).coeff j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
      intro j _ hj
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      simp only [Finset.mem_range] at hj
      omega
    _ = p := by simpa [Polynomial.eval_eq_sum_range] using stretch_eval_one p

theorem computes_project (ψ : Pol W K →+* Pol V L)
    (hx : ∀ w, (∃ v, ψ (X w) = X v) ∨ ∃ c, ψ (X w) = C c)
    (hc : ∀ a, ∃ c, ψ (C a) = C c)
    {p : Pol W K} {s : ℕ} (hp : Computes p s) : Computes (ψ p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => ψ (l i), ?_, k, hk, congrArg ψ hout⟩
  intro t ht
  rcases hl t ht with ⟨w, hw⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · rcases hx w with ⟨v, hv⟩ | ⟨c, hc'⟩
    · exact Or.inl ⟨v, (congrArg ψ hw).trans hv⟩
    · exact Or.inr (Or.inl ⟨c, (congrArg ψ hw).trans hc'⟩)
  · obtain ⟨c, hc'⟩ := hc a
    exact Or.inr (Or.inl ⟨c, (congrArg ψ ha).trans hc'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [he]⟩))

theorem projection_degree (h : K →+* L) (ρ : W → Pol V L)
    (hρ : ∀ w, (ρ w).totalDegree ≤ 1) (p : Pol W K) :
    (eval₂Hom (C.comp h) ρ p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro d hd
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.comp_apply, totalDegree_C, zero_add]
  apply (totalDegree_finsetProd d.support _).trans
  calc
    _ ≤ ∑ v ∈ d.support, d v := by
      apply Finset.sum_le_sum
      intro v _
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d v) (hρ v))
    _ ≤ p.totalDegree := le_totalDegree hd

variable [Algebra K L] {s r : ℕ}

def specialize (θ : Fin s → L) : Pol (V ⊕ Fin s) K →+* Pol V L :=
  eval₂Hom (C.comp (algebraMap K L)) (Sum.elim X fun i => C (θ i))

def specializeFull (θ : Fin s → L) :
    Pol ((V ⊕ Fin s) ⊕ Fin r) K →+* Pol (V ⊕ Fin r) L :=
  eval₂Hom (C.comp (algebraMap K L))
    (Sum.elim (Sum.elim (fun v => X (.inl v)) (fun i => C (θ i))) (fun b => X (.inr b)))

def bits (R : Type) [Field R] {U : Type} (e : Fin r → Bool) :
    Pol (U ⊕ Fin r) R →ₐ[R] Pol U R :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

theorem specialize_bits_comm (θ : Fin s → L) (e : Fin r → Bool) :
    (specialize (V := V) (K := K) θ).comp (bits K e).toRingHom =
      (bits L e).toRingHom.comp (specializeFull θ) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [bits, specialize, specializeFull]
  · rintro ((v | i) | b)
    · simp [bits, specialize, specializeFull]
    · simp [bits, specialize, specializeFull]
    · cases h : e b <;> simp [bits, specialize, specializeFull, h]

theorem specialize_boolean_sum (θ : Fin s → L)
    (p : Pol ((V ⊕ Fin s) ⊕ Fin r) K) :
    specialize θ (∑ e : Fin r → Bool, bits K e p) =
      ∑ e : Fin r → Bool, bits L e (specializeFull θ p) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun e _ => DFunLike.congr_fun (specialize_bits_comm θ e) p

theorem specialize_degree (θ : Fin s → L) (p : Pol (V ⊕ Fin s) K) :
    (specialize θ p).totalDegree ≤ p.totalDegree := by
  apply projection_degree
  rintro (v | i) <;> simp

theorem specialize_computes (θ : Fin s → L) {p : Pol (V ⊕ Fin s) K}
    {m : ℕ} (hp : Computes p m) : Computes (specialize θ p) m := by
  apply computes_project _ _ _ hp
  · rintro (v | i)
    · exact Or.inl ⟨v, by simp [specialize]⟩
    · exact Or.inr ⟨θ i, by simp [specialize]⟩
  · intro a
    exact ⟨algebraMap K L a, by simp [specialize]⟩

theorem lift_instance (p : Pol (V ⊕ Fin r) L) (d : ℕ) (hd : p.totalDegree ≤ d)
    (hp : Computes p s) :
    ∃ (θ : Fin s → L) (G : Pol ((V ⊕ Fin s) ⊕ Fin r) K),
      specializeFull θ G = p ∧ G.totalDegree ≤ max 1 (d*s) ∧
        ∃ m ≤ tapeCost s d, Computes G m := by
  classical
  obtain ⟨q, op, hq, k, hk, hout⟩ := encode hp
  let θ (i : Fin s) := constantCoeff (q i)
  let z (t : ℕ) : (V ⊕ Fin s) ⊕ Fin r :=
    .inl (.inr (if h : t < s then ⟨t, h⟩ else ⟨k, hk⟩))
  let x : V ⊕ Fin r → (V ⊕ Fin s) ⊕ Fin r :=
    Sum.elim (fun v => .inl (.inl v)) Sum.inr
  let ψ := specializeFull (K := K) (V := V) (r := r) θ
  have hz (t : ℕ) (ht : t < s) : ψ (X (z t)) = C (constantCoeff (q t)) := by
    simp [ψ, z, ht, specializeFull, θ]
  have hx (v : V ⊕ Fin r) : ψ (X (x v)) = X v := by
    cases v <;> simp [ψ, x, specializeFull]
  refine ⟨θ, ∑ j ∈ Finset.range (d+1), piece z x op k j, ?_, ?_,
    pieces_circuit z x op s d k hk⟩
  · rw [map_sum]
    calc
      _ = ∑ j ∈ Finset.range (d+1), (stretch (q k)).coeff j :=
        Finset.sum_congr rfl fun j _ => piece_spec z x op q s hq ψ hz hx k j hk
      _ = p := by rw [hout]; exact reconstruct p d hd
  · apply degree_sum_le
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact (piece_degree z x op k j).trans
      (max_le_max_left 1 (Nat.mul_le_mul (by omega) hk))

theorem budget_envelope (m : ℕ) :
    m+m ≤ 8*(m+1)^3 ∧ max 1 (m*m) ≤ 8*(m+1)^3 ∧ tapeCost m m ≤ 8*(m+1)^3 := by
  refine ⟨?_, max_le ?_ ?_, ?_⟩
  all_goals try unfold tapeCost slotCost
  all_goals ring_nf <;> omega

theorem succ_le_two_pow (a : ℕ) : a+1 ≤ 2^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

theorem polynomial_envelope (a c k : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, c*(n^a+a+1)^k ≤ n^A+A := by
  let A := c*(a+2)^k + (c+(a+1)*k)
  refine ⟨A, fun n => ?_⟩
  by_cases hn : 2 ≤ n
  · have hb (b : ℕ) : b+1 ≤ n^b :=
      (succ_le_two_pow b).trans (Nat.pow_le_pow_left hn b)
    have hm : n^a+a+1 ≤ n^(a+1) := calc
      _ ≤ n^a*2 := by have := hb a; omega
      _ ≤ n^a*n := Nat.mul_le_mul_left _ hn
      _ = _ := (pow_succ n a).symm
    have hc : c ≤ n^c := by have := hb c; omega
    calc
      _ ≤ n^c*(n^(a+1))^k := Nat.mul_le_mul hc (Nat.pow_le_pow_left hm k)
      _ = n^(c+(a+1)*k) := by rw [pow_add n c, pow_mul n (a+1) k]
      _ ≤ n^A := Nat.pow_le_pow_right (by omega) (by dsimp [A]; omega)
      _ ≤ _ := Nat.le_add_right _ _
  · have hsmall : n^a ≤ 1 := by
      simpa using Nat.pow_le_pow_left (show n ≤ 1 by omega) a
    calc
      _ ≤ c*(a+2)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ A := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_add_left _ _

theorem collapse_ascent (hK : VP K = VNP K) : VP L = VNP L := by
  classical
  apply Set.Subset.antisymm (vp_subset_vnp L)
  rintro f ⟨r, g, ⟨a, ha⟩, he⟩
  let m (n : ℕ) := n^a+a
  have lifts (n : ℕ) := lift_instance (K := K) (g n) (m n) (ha n).2.1 (ha n).2.2
  choose θ G h using lifts
  let B : Family K := {
    vars := fun n => f.vars n ⊕ Fin (m n)
    poly := fun n => ∑ e : Fin (r n) → Bool, bits K e (G n) }
  have hB : B ∈ VNP K := by
    obtain ⟨A, hA⟩ := polynomial_envelope a 8 3
    refine ⟨r, G, ⟨A, fun n => ?_⟩, fun _ => rfl⟩
    have hv : Fintype.card (f.vars n ⊕ Fin (r n)) ≤ m n := (ha n).1
    have hv' : Fintype.card (f.vars n) + r n ≤ m n := by simpa using hv
    have hv'' : Fintype.card ((f.vars n ⊕ Fin (m n)) ⊕ Fin (r n)) ≤ m n+m n := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    obtain ⟨j, hj, hc⟩ := (h n).2.2
    obtain ⟨h₁, h₂, h₃⟩ := budget_envelope (m n)
    exact ⟨hv''.trans (h₁.trans (hA n)), (h n).2.1.trans (h₂.trans (hA n)),
      computes_pad hc (hj.trans (h₃.trans (hA n)))⟩
  have hB' : B ∈ VP K := by rw [hK]; exact hB
  obtain ⟨b, hb⟩ := hB'
  refine ⟨b, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := hb n
  have hs : specialize (θ n) (B.poly n) = f.poly n := by
    change specialize (θ n) (∑ e : Fin (r n) → Bool, bits K e (G n)) = f.poly n
    rw [specialize_boolean_sum, (h n).1]
    exact (he n).symm
  have hv' : Fintype.card (f.vars n) + m n ≤ n^b+b := by simpa [B] using hv
  refine ⟨by omega, ?_, ?_⟩
  · rw [← hs]
    exact (specialize_degree _ _).trans hd
  · rw [← hs]
    exact specialize_computes _ hc

end
end Ascent

#check Ascent.collapse_ascent



end Problem
