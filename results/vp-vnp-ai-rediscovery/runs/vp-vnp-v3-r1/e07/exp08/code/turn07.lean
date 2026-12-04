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

noncomputable section
open Classical

def fcLit {A : Type} [CommRing A] (b : Bool) (x : A) : A := if b then x else 1 - x

def fcBit {A : Type} [CommRing A] (b : Bool) : A := if b then 1 else 0

def fcHit {A : Type} [CommRing A] {n : ℕ}
    (s : Finset (Fin n)) (b : Fin n → Bool) (y : Fin n → A) : A :=
  ∏ i ∈ s, fcLit (b i) (y i)

def fcRest {A : Type} [CommRing A] {n : ℕ}
    (s : Finset (Fin n)) (x y : Fin n → A) : A :=
  ∏ i ∈ Finset.univ \ s, (y i * x i + (1 - y i) * (1 - x i))

def fcScan {A J : Type} [CommRing A] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (y : Fin n → A) : List J → A
  | [] => 0
  | j :: js =>
    fcHit (s j) (b j) y * (u j * fcRest (s j) x y) +
      (1 - fcHit (s j) (b j) y) * fcScan s b x u y js

def fcH (R : Type) [CommRing R] {J : Type} {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool) (js : List J) :
    MvPolynomial (Fin n ⊕ J) R :=
  ∑ e : Fin n → Bool, fcScan s b (fun i => X (.inl i)) (fun j => X (.inr j))
    (fun i => fcBit (e i)) js

def fcPass {J : Type} {n : ℕ} (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (js : List J) (e : Fin n → Bool) : Prop :=
  ∀ j ∈ js, ¬ (∀ i ∈ s j, e i = b j i)

theorem fcHit_bits {A : Type} [CommRing A] {n : ℕ}
    (s : Finset (Fin n)) (b e : Fin n → Bool) :
    fcHit s b (fun i => (fcBit (e i) : A)) =
      if ∀ i ∈ s, e i = b i then 1 else 0 := by
  classical
  by_cases h : ∀ i ∈ s, e i = b i
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i hi
    change fcLit (b i) (fcBit (e i) : A) = 1
    rw [h i hi]
    cases b i <;> simp [fcLit, fcBit]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, hne⟩ := h
    apply Finset.prod_eq_zero hi
    change fcLit (b i) (fcBit (e i) : A) = 0
    cases he : e i <;> cases hb : b i <;> simp_all [fcLit, fcBit]

theorem fcLit_map {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (b : Bool) (x : A) : φ (fcLit b x) = fcLit b (φ x) := by
  cases b <;> simp [fcLit]

theorem fcScan_map {A B J : Type} [CommRing A] [CommRing B] (φ : A →+* B) {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (y : Fin n → A) (js : List J) :
    φ (fcScan s b x u y js) =
      fcScan s b (fun i => φ (x i)) (fun j => φ (u j)) (fun i => φ (y i)) js := by
  induction js with
  | nil => simp [fcScan]
  | cons j js ih =>
    simp only [fcScan, fcHit, fcRest, map_add, map_mul, map_prod, fcLit_map,
      map_sub, map_one, ih]

theorem fcScan_last {A J : Type} [CommRing A] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (e : Fin n → Bool) (js : List J) (last : J)
    (ho : u last = 1) (hz : ∀ j ∈ js, u j = 0) :
    fcScan s b x u (fun i => fcBit (e i)) (js ++ [last]) =
      if fcPass s b js e ∧ (∀ i ∈ s last, e i = b last i) then
        fcRest (s last) x (fun i => fcBit (e i)) else 0 := by
  induction js with
  | nil =>
    have hp : fcPass s b [] e := by simp [fcPass]
    simp only [List.nil_append, fcScan, fcHit_bits, ho, one_mul, mul_zero, add_zero]
    by_cases he : ∀ i ∈ s last, e i = b last i
    · rw [if_pos he, if_pos ⟨hp, he⟩, one_mul]
    · have hn : ¬ (fcPass s b [] e ∧ ∀ i ∈ s last, e i = b last i) := fun h => he h.2
      rw [if_neg he, if_neg hn, zero_mul]
  | cons j js ih =>
    have hiff : fcPass s b (j :: js) e ↔
        (¬ (∀ i ∈ s j, e i = b j i)) ∧ fcPass s b js e := by simp [fcPass]
    rw [List.cons_append, fcScan, fcHit_bits, hz j (by simp)]
    by_cases hj : ∀ i ∈ s j, e i = b j i
    · have hn : ¬ (fcPass s b (j :: js) e ∧ ∀ i ∈ s last, e i = b last i) :=
        fun h => (hiff.mp h.1).1 hj
      rw [if_pos hj, if_neg hn]
      simp
    · rw [if_neg hj]
      simp only [zero_mul, sub_zero, one_mul, zero_add]
      rw [ih (fun k hk => hz k (List.mem_cons_of_mem _ hk))]
      simp [hiff, hj]

theorem fcH_last {R A J : Type} [CommRing R] [CommRing A] [Algebra R A]
    [DecidableEq J] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (js : List J) (last : J) (hfresh : last ∉ js) :
    aeval (Sum.elim x (fun j => if j = last then (1 : A) else 0))
        (fcH R s b (js ++ [last])) =
      ∑ e : Fin n → Bool, if fcPass s b js e ∧ (∀ i ∈ s last, e i = b last i) then
        fcRest (s last) x (fun i => fcBit (e i)) else 0 := by
  let U : J → A := fun j => if j = last then 1 else 0
  let φ : MvPolynomial (Fin n ⊕ J) R →ₐ[R] A := aeval (Sum.elim x U)
  change φ (fcH R s b (js ++ [last])) = _
  unfold fcH
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = fcScan s b x U (fun i => fcBit (e i)) (js ++ [last]) := by
      simpa [φ, fcBit, apply_ite] using fcScan_map φ.toRingHom s b
        (fun i => X (.inl i)) (fun j => X (.inr j)) (fun i => fcBit (e i)) (js ++ [last])
    _ = _ := by
      apply fcScan_last s b x U e js last (by simp [U])
      intro j hj
      have hne : j ≠ last := by
        intro he
        exact hfresh (he ▸ hj)
      simp [U, hne]

def fcPHPprefix {I : Type} (e : Option I → I → Bool) : Prop :=
  (∀ i : I, ∃ j, e (some i) j = true) ∧
  (∀ (r r' : Option I) (j : I), e r j = true → e r' j = true → r = r')

def fcPHPmatch {I : Type} [DecidableEq I] (p : Equiv.Perm I) :
    Option I → I → Bool
  | none, _ => false
  | some i, j => decide (p i = j)

theorem fcPHPmatch_ok {I : Type} [DecidableEq I] (p : Equiv.Perm I) :
    fcPHPprefix (fcPHPmatch p) := by
  constructor
  · intro i
    exact ⟨p i, by simp [fcPHPmatch]⟩
  · intro r r' j hr hr'
    cases r with
    | none => simp [fcPHPmatch] at hr
    | some i =>
      cases r' with
      | none => simp [fcPHPmatch] at hr'
      | some i' =>
        have h : p i = j := of_decide_eq_true hr
        have h' : p i' = j := of_decide_eq_true hr'
        exact congrArg some (p.injective (h.trans h'.symm))

theorem fcPHPmatch_injective {I : Type} [DecidableEq I] :
    Function.Injective (fcPHPmatch (I := I)) := by
  intro p q hpq
  ext i
  have h : fcPHPmatch q (some i) (p i) = true := by
    rw [← hpq]
    simp [fcPHPmatch]
  exact (of_decide_eq_true h).symm

theorem fcPHPprefix_match {I : Type} [Fintype I] [DecidableEq I]
    (e : Option I → I → Bool) (h : fcPHPprefix e) :
    ∃ p : Equiv.Perm I, e = fcPHPmatch p := by
  let w (i : I) := Classical.choose (h.1 i)
  have hw (i : I) : e (some i) (w i) = true := Classical.choose_spec (h.1 i)
  have hi : Function.Injective w := by
    intro i k he
    exact Option.some.inj (h.2 (some i) (some k) (w k) (he ▸ hw i) (hw k))
  let p := Equiv.ofBijective w ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  have hp (i : I) : e (some i) (p i) = true := hw i
  refine ⟨p, ?_⟩
  funext r j
  obtain ⟨i, rfl⟩ := p.surjective j
  have hc : e r (p i) = true → r = some i := fun he => h.2 r (some i) (p i) he (hp i)
  cases r with
  | none =>
    change e none (p i) = false
    cases he : e none (p i) with
    | false => rfl
    | true => cases hc he
  | some k =>
    by_cases hk : k = i
    · rw [hk]
      calc
        e (some i) (p i) = true := hp i
        _ = fcPHPmatch p (some i) (p i) := by simp [fcPHPmatch]
    · have hne : p k ≠ p i := fun hki => hk (p.injective hki)
      have hn : e (some k) (p i) ≠ true := fun he => hk (Option.some.inj (hc he))
      cases he : e (some k) (p i) <;> simp_all [fcPHPmatch]

theorem fcPHP_final {I : Type} [Fintype I] [DecidableEq I]
    (e : Option I → I → Bool) (h : fcPHPprefix e) : ∀ j, e none j = false := by
  obtain ⟨p, rfl⟩ := fcPHPprefix_match e h
  intro j
  rfl

theorem fcPHP_sum {I A : Type} [Fintype I] [DecidableEq I] [AddCommMonoid A]
    (W : (Option I → I → Bool) → A) :
    (∑ e : Option I → I → Bool, if fcPHPprefix e then W e else 0) =
      ∑ p : Equiv.Perm I, W (fcPHPmatch p) := by
  have h (e : Option I → I → Bool) :
      (if fcPHPprefix e then W e else 0) =
        ∑ p : Equiv.Perm I, if e = fcPHPmatch p then W e else 0 := by
    by_cases he : fcPHPprefix e
    · obtain ⟨p, rfl⟩ := fcPHPprefix_match e he
      simp [fcPHPmatch_ok, fcPHPmatch_injective.eq_iff]
    · have hn (p : Equiv.Perm I) : e ≠ fcPHPmatch p := fun hp =>
        he (hp ▸ fcPHPmatch_ok p)
      simp [he, hn]
  calc
    _ = ∑ e, ∑ p : Equiv.Perm I, if e = fcPHPmatch p then W e else 0 :=
      Finset.sum_congr rfl fun e _ => h e
    _ = ∑ p : Equiv.Perm I, ∑ e, if e = fcPHPmatch p then W e else 0 := Finset.sum_comm
    _ = _ := by simp

def fcPHProw {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (x : I → I → A) (i j : I) : A :=
  x i j * ∏ k ∈ Finset.univ.erase j, (1 - x i k)

def fcPHPTail {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (x : I → I → A) : A :=
  ∑ e : Option I → I → Bool, if fcPHPprefix e ∧ (∀ j, e none j = false) then
    ∏ i : I, ∏ j : I, (if e (some i) j then x i j else 1 - x i j) else 0

theorem fcPHPTail_eq {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (x : I → I → A) :
    fcPHPTail x = ∑ p : Equiv.Perm I, ∏ i : I, fcPHProw x i (p i) := by
  let W (e : Option I → I → Bool) :=
    ∏ i : I, ∏ j : I, (if e (some i) j then x i j else 1 - x i j)
  have h : fcPHPTail x = ∑ e, if fcPHPprefix e then W e else 0 := by
    unfold fcPHPTail
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : fcPHPprefix e
    · rw [if_pos ⟨he, fcPHP_final e he⟩, if_pos he]
    · rw [if_neg (fun hp => he hp.1), if_neg he]
  rw [h, fcPHP_sum]
  apply Finset.sum_congr rfl
  intro p _
  change (∏ i : I, ∏ j : I, (if fcPHPmatch p (some i) j then x i j else 1 - x i j)) = _
  apply Finset.prod_congr rfl
  intro i _
  let f (j : I) := if fcPHPmatch p (some i) j then x i j else 1 - x i j
  change (∏ j, f j) = _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (p i))]
  have hf : f (p i) = x i (p i) := by simp [f, fcPHPmatch]
  rw [hf, fcPHProw]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hne : p i ≠ j := (Finset.mem_erase.mp hj).1.symm
  simp [f, fcPHPmatch, hne]

def fcPHPNorm {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (t : A) (x : I → I → A) : A :=
  ∑ p : Equiv.Perm I, ∏ i : I, (x i (p i) *
    ∏ j ∈ Finset.univ.erase (p i), (1 - t * x i j))

theorem fcPHPTail_scale {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (t : A) (x : I → I → A) :
    fcPHPTail (fun i j => t * x i j) = t ^ Fintype.card I * fcPHPNorm t x := by
  rw [fcPHPTail_eq, fcPHPNorm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [fcPHProw, mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem fcPHPTail_permanent_term {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (x : I → I → A) :
    ∃ k : Polynomial A,
      fcPHPTail (fun i j => Polynomial.X * Polynomial.C (x i j)) =
        Polynomial.X ^ Fintype.card I * k ∧
      k.eval 0 = ∑ p : Equiv.Perm I, ∏ i : I, x i (p i) := by
  let y (i j : I) : Polynomial A := Polynomial.C (x i j)
  refine ⟨fcPHPNorm Polynomial.X y, fcPHPTail_scale Polynomial.X y, ?_⟩
  change Polynomial.evalRingHom (0 : A) (fcPHPNorm Polynomial.X y) = _
  simp only [fcPHPNorm, map_sum, map_prod, map_mul, map_sub, map_one]
  simp [y]

end



end Problem
