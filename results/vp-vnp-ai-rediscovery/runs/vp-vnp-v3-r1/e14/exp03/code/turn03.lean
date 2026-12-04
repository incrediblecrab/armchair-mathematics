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

theorem val_toBit (z : K) : val (toBit z) = z := by
  rcases dichotomy z with rfl | rfl <;> rfl

theorem factor (z : K) (b : Bool) :
    1 + z + val b = if b = toBit z then 1 else 0 := by
  rcases dichotomy z with rfl | rfl <;> cases b <;> decide

noncomputable def parity {r k : ℕ} (h : Bits r → Bits k) (b : Bits k) : K := by
  classical
  exact ∑ e : Bits r, if b = h e then 1 else 0

noncomputable def oddImage {r k : ℕ} (h : Bits r → Bits k) : Finset (Bits k) := by
  classical
  exact Finset.univ.filter (fun b => parity h b = 1)

theorem parity_eq_card {r k : ℕ} (h : Bits r → Bits k) (b : Bits k) :
    parity h b = ((Finset.univ.filter (fun e => b = h e)).card : K) := by
  classical
  simp [parity]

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

noncomputable def indicator {r k : ℕ} (h : Fin k → WitPoly r) (b : Bits k) : WitPoly r :=
  ∏ i, (1 + h i + C (val (b i)))

theorem eval_indicator {r k : ℕ} (h : Fin k → WitPoly r) (e : Bits r) (b : Bits k) :
    bitEval e (indicator h b) = if b = encode h e then 1 else 0 := by
  classical
  simp only [bitEval, indicator, map_prod, map_add, map_one, eval_C]
  change (∏ i, (1 + bitEval e (h i) + val (b i))) = _
  simp_rw [factor]
  by_cases hb : b = encode h e
  · subst b
    simp [encode]
  · have hi : ∃ i, b i ≠ encode h e i := by
      by_contra! hn
      exact hb (funext hn)
    obtain ⟨i, hi⟩ := hi
    rw [if_neg hb]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem parity_indicator {r k : ℕ} (h : Fin k → WitPoly r) (b : Bits k) :
    parity (encode h) b = ∑ e : Bits r, bitEval e (indicator h b) := by
  classical
  simp only [parity, eval_indicator]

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
    rw [if_neg (mt (sq_eq_top d).mp h),
      Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi), mul_zero]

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

theorem fiber_coefficient {r k : ℕ} (h : Fin k → WitPoly r) (b : Bits k) :
    parity (encode h) b = (reduce (indicator h b)).coeff (topExp r) := by
  rw [coeff_top, parity_indicator]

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
      cases he : e i <;> by_cases hd : d i = 0 <;> simp [sq, val, he, hd]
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

theorem indicator_degree {r k : ℕ} (h : Fin k → WitPoly r) (b : Bits k) :
    (indicator h b).totalDegree ≤ ∑ i, (h i).totalDegree := by
  unfold indicator
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_add _ _).trans (max_le (by simp) le_rfl)
  · simp

theorem even_of_low_boolean_degree {r k : ℕ} (h : Fin k → WitPoly r)
    (hd : (∑ i, (reduce (h i)).totalDegree) < r) (b : Bits k) :
    parity (encode h) b = 0 := by
  let g := fun i => reduce (h i)
  have he : encode g = encode h := by
    funext e i
    simp only [g, encode, bitEval_reduce]
  rw [← he, parity_indicator]
  exact sum_zero_of_degree_lt _ (lt_of_le_of_lt (indicator_degree g b) hd)

theorem vanish_through_cut {r k : ℕ} {A : Type} [AddCommMonoid A] [Module K A]
    (h : Fin k → WitPoly r) (v : Bits k → A)
    (hd : (∑ i, (reduce (h i)).totalDegree) < r) :
    (∑ e : Bits r, v (encode h e)) = 0 := by
  classical
  rw [compress]
  have hempty : oddImage (encode h) = ∅ := by
    ext b
    simp [oddImage, even_of_low_boolean_degree h hd b]
  simp [hempty]

end FiberParity



end Problem
