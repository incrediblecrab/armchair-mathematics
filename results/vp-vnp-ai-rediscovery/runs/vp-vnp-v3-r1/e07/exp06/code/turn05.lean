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

def satPack : {k : ℕ} → (Fin k → ℕ) → ℕ → ℕ
  | 0, _, t => t
  | k + 1, d, t => d 0 + 16 * satPack (fun j : Fin k => d j.succ) t

theorem satPack_unique {k : ℕ} (d e : Fin k → ℕ) (u v : ℕ)
    (hd : ∀ i, d i < 16) (he : ∀ i, e i < 16)
    (h : satPack d u = satPack e v) : d = e ∧ u = v := by
  induction k with
  | zero => exact ⟨Subsingleton.elim _ _, h⟩
  | succ k ih =>
    change d 0 + 16 * satPack (fun j : Fin k => d j.succ) u =
      e 0 + 16 * satPack (fun j : Fin k => e j.succ) v at h
    have hd0 := hd 0
    have he0 := he 0
    have h0 : d 0 = e 0 := by omega
    have ht : satPack (fun j : Fin k => d j.succ) u =
        satPack (fun j : Fin k => e j.succ) v := by omega
    obtain ⟨hs, huv⟩ := ih _ _ (fun j => hd j.succ) (fun j => he j.succ) ht
    exact ⟨funext (Fin.cases h0 (fun j => congrFun hs j)), huv⟩

theorem satPack_add {k : ℕ} (d e : Fin k → ℕ) (u v : ℕ) :
    satPack (fun i => d i + e i) (u + v) = satPack d u + satPack e v := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [satPack, ih]; omega

theorem satPack_zero {k : ℕ} : satPack (fun _ : Fin k => 0) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [satPack, ih]

abbrev SatDigits (n m : ℕ) := (Fin n ⊕ Fin m) → ℕ

def satCode (n m : ℕ) : SatDigits n m →+ ℕ where
  toFun f := satPack (fun i => f (.inl i)) (satPack (fun j => f (.inr j)) 0)
  map_zero' := by
    change satPack (fun _ : Fin n => 0) (satPack (fun _ : Fin m => 0) 0) = 0
    rw [satPack_zero, satPack_zero]
  map_add' f g := by
    change satPack (fun i => f (.inl i) + g (.inl i))
      (satPack (fun j => f (.inr j) + g (.inr j)) 0) = _
    rw [show satPack (fun j => f (.inr j) + g (.inr j)) 0 =
      satPack (fun j => f (.inr j)) 0 + satPack (fun j => g (.inr j)) 0 from
        satPack_add _ _ 0 0, satPack_add]

theorem satCode_inj {n m : ℕ} {d e : SatDigits n m}
    (hd : ∀ i, d i < 16) (he : ∀ i, e i < 16)
    (h : satCode n m d = satCode n m e) : d = e := by
  obtain ⟨hl, ht⟩ := satPack_unique _ _ _ _
    (fun i => hd (.inl i)) (fun i => he (.inl i)) h
  obtain ⟨hr, _⟩ := satPack_unique _ _ 0 0
    (fun j => hd (.inr j)) (fun j => he (.inr j)) ht
  funext v
  cases v with
  | inl i => exact congrFun hl i
  | inr j => exact congrFun hr j

def satItem {n m : ℕ} (C : Fin n → Fin m → ℕ) (i : Fin n) : SatDigits n m :=
  Sum.elim (fun k => if i = k then 1 else 0) (C i)

def satPlace (n : ℕ) {m : ℕ} (j : Fin m) : SatDigits n m :=
  Sum.elim (fun _ => 0) (fun k => if j = k then 1 else 0)

def satSelected {n m : ℕ} (a : Fin n → Bool) (C : Fin n → Fin m → ℕ) :
    SatDigits n m := ∑ i, if a i then satItem C i else 0

def satSlackDigits (n : ℕ) {m : ℕ} (h : Fin m → Fin 8) : SatDigits n m :=
  ∑ j, (h j).val • satPlace n j

theorem satSelected_inl {n m : ℕ} (a : Fin n → Bool) (C : Fin n → Fin m → ℕ)
    (k : Fin n) : satSelected a C (.inl k) = (if a k then 1 else 0) := by
  rw [satSelected, Finset.sum_apply]
  refine (Finset.sum_eq_single k ?_ ?_).trans ?_
  · intro i _ hik
    cases ha : a i <;> simp [satItem, hik]
  · simp
  · cases ha : a k <;> simp [satItem]

theorem satSelected_inr {n m : ℕ} (a : Fin n → Bool) (C : Fin n → Fin m → ℕ)
    (j : Fin m) : satSelected a C (.inr j) = ∑ i, if a i then C i j else 0 := by
  rw [satSelected, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases ha : a i <;> simp [satItem]

theorem satSlackDigits_inl {n m : ℕ} (h : Fin m → Fin 8) (i : Fin n) :
    satSlackDigits n h (.inl i) = 0 := by
  simp [satSlackDigits, Finset.sum_apply, satPlace]

theorem satSlackDigits_inr {n m : ℕ} (h : Fin m → Fin 8) (k : Fin m) :
    satSlackDigits n h (.inr k) = (h k).val := by
  rw [satSlackDigits, Finset.sum_apply]
  refine (Finset.sum_eq_single k ?_ ?_).trans ?_
  · intro j _ hjk
    simp [Pi.smul_apply, satPlace, hjk]
  · simp
  · simp [Pi.smul_apply, satPlace]

def satChosen {n : ℕ} (a : Fin n → Bool) (A : Fin n → ℕ) : ℕ :=
  ∑ i, if a i then A i else 0

def satTotal {n m : ℕ} (A B : Fin n → ℕ) (D : Fin m → ℕ)
    (a b : Fin n → Bool) (h : Fin m → Fin 8) : ℕ :=
  satChosen a A + satChosen b B + ∑ j, (h j).val * D j

theorem satTotal_code {n m : ℕ} (C N : Fin n → Fin m → ℕ)
    (a b : Fin n → Bool) (h : Fin m → Fin 8) :
    satTotal (fun i => satCode n m (satItem C i))
      (fun i => satCode n m (satItem N i)) (fun j => satCode n m (satPlace n j)) a b h =
        satCode n m (satSelected a C + satSelected b N + satSlackDigits n h) := by
  unfold satTotal satChosen satSelected satSlackDigits
  simp only [map_add, map_sum, map_nsmul]
  simp [apply_ite]

def satCount {n m : ℕ} (C N : Fin n → Fin m → ℕ) (a : Fin n → Bool) (j : Fin m) :
    ℕ := ∑ i, if a i then C i j else N i j

theorem satCount_complement {n m : ℕ} (C N : Fin n → Fin m → ℕ)
    (a : Fin n → Bool) (j : Fin m) :
    satSelected a C (.inr j) + satSelected (fun i => !(a i)) N (.inr j) =
      satCount C N a j := by
  rw [satSelected_inr, satSelected_inr, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases ha : a i <;> simp

theorem satPair_le {n m : ℕ} (C N : Fin n → Fin m → ℕ)
    (H : ∀ j, (∑ i, (C i j + N i j)) ≤ 3)
    (a b : Fin n → Bool) (j : Fin m) :
    satSelected a C (.inr j) + satSelected b N (.inr j) ≤ 3 := by
  rw [satSelected_inr, satSelected_inr, ← Finset.sum_add_distrib]
  apply le_trans _ (H j)
  apply Finset.sum_le_sum
  intro i _
  cases ha : a i <;> cases hb : b i <;> simp

def satTarget (n m : ℕ) : SatDigits n m := Sum.elim (fun _ => 1) (fun _ => 4)

def satFill {n m : ℕ} (C N : Fin n → Fin m → ℕ) (a : Fin n → Bool) (j : Fin m) :
    Fin 8 := ⟨4 - satCount C N a j, by omega⟩

theorem satHits {n m : ℕ} (C N : Fin n → Fin m → ℕ)
    (H : ∀ j, (∑ i, (C i j + N i j)) ≤ 3)
    (a b : Fin n → Bool) (h : Fin m → Fin 8) :
    satTotal (fun i => satCode n m (satItem C i))
      (fun i => satCode n m (satItem N i)) (fun j => satCode n m (satPlace n j)) a b h =
        satCode n m (satTarget n m) ↔
      b = (fun i => !(a i)) ∧ h = satFill C N a := by
  rw [satTotal_code]
  have hd : ∀ v, (satSelected a C + satSelected b N + satSlackDigits n h) v < 16 := by
    rintro (i | j)
    · simp only [Pi.add_apply, satSelected_inl, satSlackDigits_inl]
      cases ha : a i <;> cases hb : b i <;> decide
    · simp only [Pi.add_apply, satSlackDigits_inr]
      have hc := satPair_le C N H a b j
      have hs := (h j).isLt
      omega
  have ht : ∀ v, satTarget n m v < 16 := by
    rintro (i | j) <;> norm_num [satTarget]
  constructor
  · intro hh
    have d := satCode_inj hd ht hh
    have hb : b = fun i => !(a i) := by
      funext i
      have hi := congrFun d (.inl i)
      simp only [Pi.add_apply, satSelected_inl, satSlackDigits_inl, satTarget,
        Sum.elim_inl, Nat.add_zero] at hi
      cases ha : a i <;> cases hb : b i <;> simp_all
    refine ⟨hb, ?_⟩
    subst b
    funext j
    apply Fin.ext
    have hj := congrFun d (.inr j)
    simp only [Pi.add_apply, satCount_complement, satSlackDigits_inr, satTarget,
      Sum.elim_inr] at hj
    change (h j).val = 4 - satCount C N a j
    omega
  · rintro ⟨rfl, rfl⟩
    apply congrArg (satCode n m)
    funext v
    cases v with
    | inl i =>
      simp only [Pi.add_apply, satSelected_inl, satSlackDigits_inl]
      cases ha : a i <;> rfl
    | inr j =>
      simp only [Pi.add_apply, satCount_complement, satSlackDigits_inr]
      have hc := satPair_le C N H a (fun i => !(a i)) j
      rw [satCount_complement] at hc
      change satCount C N a j + (4 - satCount C N a j) = 4
      omega

def satHigh {R : Type} [One R] (h : Fin 8) (q : R) : R :=
  if 4 ≤ h.val then q else 1

theorem satHigh_fill {R : Type} [One R] {n m : ℕ} (C N : Fin n → Fin m → ℕ)
    (a : Fin n → Bool) (j : Fin m) (q : R) :
    satHigh (satFill C N a j) q = if satCount C N a j = 0 then q else 1 := by
  unfold satHigh satFill
  have he : 4 ≤ 4 - satCount C N a j ↔ satCount C N a j = 0 := by omega
  simp only [he]

noncomputable def satPacked {R : Type} [CommSemiring R] {n m : ℕ}
    (A B : Fin n → ℕ) (D : Fin m → ℕ) (z : Fin n → R) (q : Fin m → R) :
    Polynomial R :=
  (∏ i, (1 + Polynomial.monomial (A i) (z i))) *
  (∏ i, (1 + Polynomial.monomial (B i) (1 : R))) *
  (∏ j, (1 + Polynomial.monomial (D j) (1 : R)) *
    (1 + Polynomial.monomial (2 * D j) (1 : R)) *
    (1 + Polynomial.monomial (4 * D j) (q j)))

theorem satProdMonomial {I R : Type} [CommSemiring R] (t : Finset I)
    (E : I → ℕ) (w : I → R) :
    (∏ i ∈ t, Polynomial.monomial (E i) (w i)) =
      Polynomial.monomial (∑ i ∈ t, E i) (∏ i ∈ t, w i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Polynomial.monomial_zero_left]
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      Polynomial.monomial_mul_monomial]

theorem satChoices {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [CommSemiring R]
    (E : I → J → ℕ) (w : I → J → R) :
    (∏ i, ∑ j, Polynomial.monomial (E i j) (w i j)) =
      ∑ x : I → J, Polynomial.monomial (∑ i, E i (x i)) (∏ i, w i (x i)) := by
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ => satProdMonomial _ _ _

theorem satOneExpand {R : Type} [CommSemiring R] (d : ℕ) (w : R) :
    1 + Polynomial.monomial d w =
      ∑ b : Bool, Polynomial.monomial (if b then d else 0) (if b then w else 1) := by
  rw [Fintype.sum_bool]
  simp [Polynomial.monomial_zero_left, add_comm]

theorem satSlackExpand {R : Type} [CommSemiring R] (d : ℕ) (q : R) :
    (1 + Polynomial.monomial d (1 : R)) *
    (1 + Polynomial.monomial (2*d) (1 : R)) *
    (1 + Polynomial.monomial (4*d) q) =
      ∑ h : Fin 8, Polynomial.monomial (h.val*d) (satHigh h q) := by
  have h12 : d + 2*d = 3*d := by omega
  have h14 : d + 4*d = 5*d := by omega
  have h24 : 2*d + 4*d = 6*d := by omega
  have h34 : 3*d + 4*d = 7*d := by omega
  rw [Fin.sum_univ_eight]
  norm_num [satHigh, add_mul, mul_add, Polynomial.monomial_mul_monomial,
    Polynomial.monomial_zero_left, h12, h14, h24, h34] <;> ac_rfl

theorem satMulSums {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (f : I → R) (g : J → R) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem satPackedExpand {R : Type} [CommSemiring R] {n m : ℕ}
    (A B : Fin n → ℕ) (D : Fin m → ℕ) (z : Fin n → R) (q : Fin m → R) :
    satPacked A B D z q =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ∑ h : Fin m → Fin 8,
        Polynomial.monomial (satTotal A B D a b h)
          ((∏ i, if a i then z i else 1) * ∏ j, satHigh (h j) (q j)) := by
  classical
  unfold satPacked satTotal satChosen
  simp_rw [satSlackExpand, satOneExpand, satChoices]
  rw [satMulSums]
  simp only [Finset.sum_mul]
  simp [Finset.mul_sum, Polynomial.monomial_mul_monomial]

theorem satSumCoeff {I R : Type} [CommSemiring R] (t : Finset I)
    (f : I → Polynomial R) (k : ℕ) :
    (∑ i ∈ t, f i).coeff k = ∑ i ∈ t, (f i).coeff k := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [hi]

theorem satPackedCoeff {R : Type} [CommSemiring R] {n m : ℕ}
    (A B : Fin n → ℕ) (D : Fin m → ℕ) (z : Fin n → R) (q : Fin m → R) (k : ℕ) :
    (satPacked A B D z q).coeff k =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ∑ h : Fin m → Fin 8,
        if satTotal A B D a b h = k then
          (∏ i, if a i then z i else 1) * ∏ j, satHigh (h j) (q j)
        else 0 := by
  classical
  rw [satPackedExpand]
  simp only [satSumCoeff, Polynomial.coeff_monomial, Finsupp.single_apply]

theorem satTaggedCoeff {R : Type} [CommSemiring R] {n m : ℕ}
    (C N : Fin n → Fin m → ℕ) (H : ∀ j, (∑ i, (C i j + N i j)) ≤ 3)
    (z : Fin n → R) (q : Fin m → R) :
    (satPacked (fun i => satCode n m (satItem C i))
      (fun i => satCode n m (satItem N i)) (fun j => satCode n m (satPlace n j)) z q).coeff
        (satCode n m (satTarget n m)) =
      ∑ a : Fin n → Bool, (∏ i, if a i then z i else 1) *
        ∏ j, if satCount C N a j = 0 then q j else 1 := by
  classical
  rw [satPackedCoeff]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [satHits C N H a]
  rw [Finset.sum_eq_single (fun i => !(a i))]
  · simp [satHigh_fill]
  · intro b _ hb
    simp [hb]
  · simp



end Problem
