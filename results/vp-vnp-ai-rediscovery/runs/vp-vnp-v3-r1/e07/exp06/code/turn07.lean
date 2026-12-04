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

theorem satUnitTagFactor {K : Type} [CommSemiring K] {n : ℕ} (z q : Fin n → K) :
    (∑ a : Fin n → Bool,
      (∏ i, if a i then z i else 1) * ∏ i, if a i then 1 else q i) =
      ∏ i, (z i + q i) := by
  classical
  have hs : ∀ i, z i + q i = ∑ b : Bool, if b then z i else q i := by
    intro i
    simp [Fintype.sum_bool]
  simp_rw [hs]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases a i <;> simp

def satAliasSpike {K : Type} [Zero K] [One K] {n : ℕ} (i k : Fin n) : K :=
  if k = i then 1 else 0

theorem satAliasSpike_prod {K : Type} [CommSemiring K] {n : ℕ}
    (i : Fin n) (v : Fin n → K) :
    (∏ k, (1 + satAliasSpike i k * v k)) = 1 + v i := by
  classical
  refine (Finset.prod_eq_single i ?_ ?_).trans ?_
  · intro j _ hji
    simp [satAliasSpike, hji]
  · simp
  · simp [satAliasSpike]

theorem satAliasNoRead {K I : Type} [Field K] {n : ℕ}
    (L : (Fin n → K) → I → K) (V : Fin n → I → K)
    (i j : Fin n) (hij : i ≠ j) (hv : ∀ t, V i t = V j t) :
    ¬ ∃ read : (Fin n → K) → (I → K) → K, ∀ z q : Fin n → K,
      read z (fun t => L z t * ∏ k, (1 + q k * V k t)) = ∏ k, (z k + q k) := by
  classical
  rintro ⟨read, H⟩
  let z : Fin n → K := fun k => if k = i then 0 else 1
  have hone : (∏ k, (z k + satAliasSpike i k)) = 1 := by
    apply Finset.prod_eq_one
    intro k _
    by_cases h : k = i <;> simp [z, satAliasSpike, h]
  have hzero : (∏ k, (z k + satAliasSpike j k)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [z, satAliasSpike, hij]
  have heval :
      (fun t => L z t * ∏ k, (1 + satAliasSpike i k * V k t)) =
      (fun t => L z t * ∏ k, (1 + satAliasSpike j k * V k t)) := by
    funext t
    simp only [satAliasSpike_prod, hv]
  exact one_ne_zero (hone.symm.trans ((H z (satAliasSpike i)).symm.trans
    ((congrArg (read z) heval).trans ((H z (satAliasSpike j)).trans hzero))))

def satUnitLeft {K : Type} [Field K] {n : ℕ} (z : Fin n → K) (t : K) : K :=
  (∏ i, (1 + z i * t ^ (16 ^ i.val + 16 ^ (n + i.val)))) *
  (∏ i : Fin n, (1 + t ^ (16 ^ i.val))) *
  ∏ j : Fin n, (1 + t ^ (16 ^ (n + j.val))) * (1 + t ^ (2 * 16 ^ (n + j.val)))

def satUnitTable {K : Type} [Field K] {n : ℕ} (z q : Fin n → K) (t : K) : K :=
  satUnitLeft z t * ∏ j, (1 + q j * t ^ (4 * 16 ^ (n + j.val)))

theorem satUnitPeriodNoRead {K : Type} [Field K] {n e : ℕ}
    (he : 0 < e) (hen : e < n) (hp : ∀ t : K, t ^ (16 ^ e) = t) :
    ¬ ∃ read : (Fin n → K) → (K → K) → K, ∀ z q : Fin n → K,
      read z (satUnitTable z q) = ∏ i, (z i + q i) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨e, hen⟩
  apply satAliasNoRead (K := K) satUnitLeft
    (fun k : Fin n => fun t : K => t ^ (4 * 16 ^ (n + k.val))) i j
  · intro h
    have hh := congrArg Fin.val h
    change 0 = e at hh
    omega
  · intro t
    change t ^ (4 * 16 ^ (n + 0)) = t ^ (4 * 16 ^ (n + e))
    rw [Nat.add_zero, pow_add, ← Nat.mul_assoc, pow_mul, hp]

theorem satIterPower {K : Type} [Monoid K] (p r : ℕ) (hp : ∀ x : K, x ^ p = x)
    (x : K) : x ^ (p ^ r) = x := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_mul, ih, hp]

theorem satEvenFieldNoRead {K : Type} [Field K] [Fintype K] {n d e : ℕ}
    (hc : Fintype.card K = 2 ^ d) (he : 0 < e) (hen : e < n) (hd : d ∣ 4 * e) :
    ¬ ∃ read : (Fin n → K) → (K → K) → K, ∀ z q : Fin n → K,
      read z (satUnitTable z q) = ∏ i, (z i + q i) := by
  apply satUnitPeriodNoRead he hen
  intro x
  obtain ⟨r, hr⟩ := hd
  have hpow : (16 : ℕ) ^ e = (2 ^ d) ^ r := calc
    (16 : ℕ) ^ e = (2 ^ 4) ^ e := rfl
    _ = 2 ^ (4 * e) := (pow_mul _ _ _).symm
    _ = 2 ^ (d * r) := by rw [hr]
    _ = (2 ^ d) ^ r := pow_mul _ _ _
  rw [hpow]
  apply satIterPower
  intro y
  simpa only [hc] using (FiniteField.pow_card y)



end Problem
