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

namespace FiberParity

abbrev K := ZMod 2
abbrev Bits (r : ℕ) := Fin r → Bool
abbrev WitPoly (r : ℕ) := MvPolynomial (Fin r) K

def val : Bool → K
  | false => 0
  | true => 1

def toBit (z : K) : Bool := decide (z = 1)

theorem dichotomy (z : K) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem factor (z : K) (b : Bool) :
    1 + z + val b = if toBit z = b then 1 else 0 := by
  rcases dichotomy z with rfl | rfl <;> cases b <;> decide

noncomputable def parity {r k : ℕ} (h : Bits r → Bits k) (b : Bits k) : K := by
  classical
  exact ∑ e : Bits r, if b = h e then 1 else 0

noncomputable def oddImage {r k : ℕ} (h : Bits r → Bits k) : Finset (Bits k) := by
  classical
  exact Finset.univ.filter fun b => parity h b = 1

theorem compress {r k : ℕ} {A : Type} [AddCommMonoid A] [Module K A]
    (h : Bits r → Bits k) (v : Bits k → A) :
    ∑ e : Bits r, v (h e) = ∑ b ∈ oddImage h, v b := by
  classical
  calc
    _ = ∑ e : Bits r, ∑ b : Bits k, (if b = h e then (1 : K) else 0) • v b := by
      simp [ite_smul]
    _ = ∑ b : Bits k, parity h b • v b := by
      rw [Finset.sum_comm]
      simp only [parity, Finset.sum_smul]
    _ = _ := by
      rw [oddImage, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      rcases dichotomy (parity h b) with hz | hz <;> simp [hz]

noncomputable def bitEval {r : ℕ} (e : Bits r) (p : WitPoly r) : K :=
  eval (fun i => val (e i)) p

noncomputable def encode {r k : ℕ} (h : Fin k → WitPoly r) : Bits r → Bits k :=
  fun e i => toBit (bitEval e (h i))

noncomputable def sq {r : ℕ} (d : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if d i = 0 then 0 else 1

noncomputable def topExp (r : ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => 1

noncomputable def reduce {r : ℕ} (p : WitPoly r) : WitPoly r :=
  ∑ d ∈ p.support, monomial (sq d) (p.coeff d)

theorem sq_eq_top {r : ℕ} (d : Fin r →₀ ℕ) :
    sq d = topExp r ↔ ∀ i, d i ≠ 0 := by
  constructor
  · intro h i hi
    have he := DFunLike.congr_fun h i
    simp [sq, topExp, hi] at he
  · intro h
    ext i
    simp [sq, topExp, h i]

theorem eval_mon {r : ℕ} (e : Bits r) (d : Fin r →₀ ℕ) (c : K) :
    bitEval e (monomial d c) = c * ∏ i, val (e i) ^ d i := by
  classical
  rw [bitEval, eval_monomial]
  congr 1
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem sum_mon {r : ℕ} (d : Fin r →₀ ℕ) (c : K) :
    (∑ e : Bits r, bitEval e (monomial d c)) = if sq d = topExp r then c else 0 := by
  classical
  simp_rw [eval_mon]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (i : Fin r) (b : Bool) => val b ^ d i)]
  have h2 : (2 : K) = 0 := rfl
  have hb (n : ℕ) : (∑ b : Bool, val b ^ n) = if n = 0 then 0 else 1 := by
    cases n <;> simp [val, h2]
  simp_rw [hb]
  by_cases h : ∀ i, d i ≠ 0
  · simp [(sq_eq_top d).mpr h, h]
  · obtain ⟨i, hi⟩ : ∃ i, d i = 0 := by simpa using h
    have hz : (∏ j : Fin r, if d j = 0 then (0 : K) else 1) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    rw [hz, mul_zero, if_neg (mt (sq_eq_top d).mp h)]

theorem coeff_top {r : ℕ} (p : WitPoly r) :
    (reduce p).coeff (topExp r) = ∑ e : Bits r, bitEval e p := by
  classical
  calc
    _ = ∑ d ∈ p.support, ∑ e : Bits r, bitEval e (monomial d (p.coeff d)) := by
      simp only [reduce, coeff_sum, coeff_monomial, sum_mon]
    _ = ∑ e : Bits r, ∑ d ∈ p.support, bitEval e (monomial d (p.coeff d)) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      unfold bitEval
      rw [← map_sum, ← p.as_sum]

theorem bitEval_reduce {r : ℕ} (e : Bits r) (p : WitPoly r) :
    bitEval e (reduce p) = bitEval e p := by
  classical
  calc
    _ = ∑ d ∈ p.support, bitEval e (monomial (sq d) (p.coeff d)) := by
      simp only [reduce, bitEval, map_sum]
    _ = ∑ d ∈ p.support, bitEval e (monomial d (p.coeff d)) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [eval_mon, eval_mon]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      cases he : e i <;> by_cases hd : d i = 0 <;> simp [sq, val, hd]
    _ = _ := by
      unfold bitEval
      rw [← map_sum, ← p.as_sum]

theorem sum_zero_of_degree_lt {r : ℕ} (p : WitPoly r) (hp : p.totalDegree < r) :
    (∑ e : Bits r, bitEval e p) = 0 := by
  classical
  rw [← coeff_top, reduce, coeff_sum]
  apply Finset.sum_eq_zero
  intro d hd
  rw [coeff_monomial]
  apply if_neg
  intro he
  have hall := (sq_eq_top d).mp he
  have hs : d.support = Finset.univ := Finset.eq_univ_of_forall fun i =>
    Finsupp.mem_support_iff.mpr (hall i)
  have hr : r ≤ d.sum (fun _ n => n) := calc
    r = ∑ _i : Fin r, 1 := by simp
    _ ≤ ∑ i : Fin r, d i := Finset.sum_le_sum fun i _ =>
      Nat.one_le_iff_ne_zero.mpr (hall i)
    _ = d.sum (fun _ n => n) := by simp [Finsupp.sum, hs]
  exact (Nat.not_le_of_lt hp) (hr.trans (le_totalDegree hd))

noncomputable def cylinder {k : ℕ} (S : Finset (Fin k)) (a b : Bits k) : K := by
  classical
  exact if ∀ i ∈ S, b i = a i then 1 else 0

noncomputable def indicator {r k : ℕ} (h : Fin k → WitPoly r) (S : Finset (Fin k))
    (a : Bits k) : WitPoly r := ∏ i ∈ S, (1 + h i + C (val (a i)))

theorem eval_indicator {r k : ℕ} (h : Fin k → WitPoly r) (S : Finset (Fin k))
    (a : Bits k) (e : Bits r) :
    bitEval e (indicator h S a) = cylinder S a (encode h e) := by
  classical
  simp only [bitEval, indicator, map_prod, map_add, map_one, eval_C]
  change (∏ i ∈ S, (1 + bitEval e (h i) + val (a i))) = _
  simp_rw [factor]
  change (∏ i ∈ S, if encode h e i = a i then (1 : K) else 0) = _
  by_cases hag : ∀ i ∈ S, encode h e i = a i
  · rw [cylinder, if_pos hag]
    exact Finset.prod_eq_one fun i hi => if_pos (hag i hi)
  · rw [cylinder, if_neg hag]
    push Not at hag
    obtain ⟨i, hi, hh⟩ := hag
    exact Finset.prod_eq_zero hi (if_neg hh)

theorem fiber_coefficient {r k : ℕ} (h : Fin k → WitPoly r) (a : Bits k) :
    parity (encode h) a = (reduce (indicator h Finset.univ a)).coeff (topExp r) := by
  classical
  rw [coeff_top]
  unfold parity
  apply Finset.sum_congr rfl
  intro e _
  rw [eval_indicator, cylinder]
  by_cases he : a = encode h e
  · simp [he]
  · have hh : ¬ ∀ i ∈ (Finset.univ : Finset (Fin k)), encode h e i = a i := by
      intro hf
      exact he (funext fun i => (hf i (Finset.mem_univ i)).symm)
    rw [if_neg he, if_neg hh]

theorem indicator_degree {r k : ℕ} (h : Fin k → WitPoly r) (S : Finset (Fin k))
    (a : Bits k) : (indicator h S a).totalDegree ≤ ∑ i ∈ S, (h i).totalDegree := by
  unfold indicator
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_add _ _).trans (max_le (by simp) le_rfl)
  · simp

theorem even_cylinder {r k : ℕ} (h : Fin k → WitPoly r) (S : Finset (Fin k))
    (a : Bits k) (hd : (∑ i ∈ S, (reduce (h i)).totalDegree) < r) :
    (∑ e : Bits r, cylinder S a (encode h e)) = 0 := by
  let g := fun i => reduce (h i)
  have he : encode g = encode h := by
    funext e i
    simp only [g, encode, bitEval_reduce]
  have hz := sum_zero_of_degree_lt (indicator g S a) ((indicator_degree g S a).trans_lt hd)
  simpa only [eval_indicator, he] using hz

def slice {k : ℕ} (T : Finset (Bits k)) (i : Fin k) (w : Bool) : Finset (Bits k) :=
  T.filter fun b => b i = w

theorem split_card {k : ℕ} (T : Finset (Bits k)) (i : Fin k) (w : Bool) :
    (slice T i w).card + (slice T i (!w)).card = T.card := by
  classical
  have hd : Disjoint (slice T i w) (slice T i (!w)) := by
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    have h := (Finset.mem_filter.mp hb).2
    have h' := (Finset.mem_filter.mp hb').2
    cases w <;> simp_all
  have hu : slice T i w ∪ slice T i (!w) = T := by
    ext b
    cases w <;> cases h : b i <;> simp [slice, h]
  rw [← Finset.card_union_of_disjoint hd, hu]

theorem isolate {k : ℕ} (T : Finset (Bits k)) (hT : T.Nonempty) :
    ∃ (a : Bits k) (S : Finset (Fin k)),
      a ∈ T ∧ 2 ^ S.card ≤ T.card ∧
        ∀ b ∈ T, (∀ j ∈ S, b j = a j) → b = a := by
  classical
  generalize hn : T.card = n
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    obtain ⟨a, ha⟩ := hT
    by_cases hsing : ∀ b ∈ T, b = a
    · refine ⟨a, ∅, ha, ?_, fun b hb _ => hsing b hb⟩
      have hp := Finset.card_pos.mpr (show T.Nonempty from ⟨a, ha⟩)
      simp only [Finset.card_empty, pow_zero]
      omega
    · push Not at hsing
      obtain ⟨b, hb, hba⟩ := hsing
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ a i := by
        by_contra! hh
        exact hba (funext hh)
      have hbi : b i = !(a i) := by
        cases h₁ : a i <;> cases h₂ : b i <;> simp_all
      have hU : (slice T i (a i)).Nonempty :=
        ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      have hV : (slice T i (!(a i))).Nonempty :=
        ⟨b, Finset.mem_filter.mpr ⟨hb, hbi⟩⟩
      have hsum := split_card T i (a i)
      obtain ⟨w, hw, hhalf⟩ : ∃ w : Bool,
          (slice T i w).Nonempty ∧ 2 * (slice T i w).card ≤ T.card := by
        by_cases hc : (slice T i (a i)).card ≤ (slice T i (!(a i))).card
        · exact ⟨a i, hU, by omega⟩
        · exact ⟨!(a i), hV, by omega⟩
      have hpos := Finset.card_pos.mpr hw
      have hlt : (slice T i w).card < n := by omega
      obtain ⟨c, S, hc, hp, hiso⟩ := ih (slice T i w).card hlt (slice T i w) hw rfl
      obtain ⟨hcT, hcw⟩ := Finset.mem_filter.mp hc
      refine ⟨c, insert i S, hcT, ?_, ?_⟩
      · have hstep : 2 ^ (insert i S).card ≤ 2 * 2 ^ S.card := by
          by_cases hmem : i ∈ S
          · rw [Finset.insert_eq_of_mem hmem]
            omega
          · simp [Finset.card_insert_of_notMem hmem, pow_succ, Nat.mul_comm]
        omega
      · intro z hz hagree
        apply hiso z
        · exact Finset.mem_filter.mpr
            ⟨hz, (hagree i (Finset.mem_insert_self i S)).trans hcw⟩
        · exact fun j hj => hagree j (Finset.mem_insert_of_mem hj)

theorem odd_cylinder {r k : ℕ} (h : Bits r → Bits k) (hn : (oddImage h).Nonempty) :
    ∃ (a : Bits k) (S : Finset (Fin k)), a ∈ oddImage h ∧
      2 ^ S.card ≤ (oddImage h).card ∧ (∑ e : Bits r, cylinder S a (h e)) = 1 := by
  classical
  obtain ⟨a, S, ha, hsize, hiso⟩ := isolate _ hn
  refine ⟨a, S, ha, hsize, ?_⟩
  rw [compress]
  calc
    _ = cylinder S a a := Finset.sum_eq_single a (by
      intro b hb hba
      exact if_neg (fun hagree => hba (hiso b hb hagree))) (by simp [ha])
    _ = 1 := by simp [cylinder]

theorem odd_image_degree_certificate {r k : ℕ} (h : Fin k → WitPoly r)
    (hn : (oddImage (encode h)).Nonempty) :
    ∃ S : Finset (Fin k), 2 ^ S.card ≤ (oddImage (encode h)).card ∧
      r ≤ ∑ i ∈ S, (reduce (h i)).totalDegree := by
  obtain ⟨a, S, _, hs, hone⟩ := odd_cylinder _ hn
  refine ⟨S, hs, ?_⟩
  by_contra! hlt
  exact zero_ne_one ((even_cylinder h S a hlt).symm.trans hone)

theorem odd_image_degree_lower {r k t D : ℕ} (h : Fin k → WitPoly r)
    (hn : (oddImage (encode h)).Nonempty) (hd : ∀ i, (reduce (h i)).totalDegree ≤ D)
    (ht : ∀ n : ℕ, r ≤ n * D → t ≤ n) :
    2 ^ t ≤ (oddImage (encode h)).card := by
  obtain ⟨S, hs, hdeg⟩ := odd_image_degree_certificate h hn
  have hm : r ≤ S.card * D := calc
    r ≤ ∑ i ∈ S, (reduce (h i)).totalDegree := hdeg
    _ ≤ ∑ _i ∈ S, D := Finset.sum_le_sum fun i _ => hd i
    _ = S.card * D := by simp
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (ht _ hm)).trans hs

end FiberParity



end Problem
