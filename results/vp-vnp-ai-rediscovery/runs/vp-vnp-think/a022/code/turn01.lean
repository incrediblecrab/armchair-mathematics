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

-- library carried over from vp-vnp-v3-r1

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

/-- A cut for unrestricted shared circuits, without a degree bound on intermediate
gates. At output degree `3*m`, this gives at most `s*m` products with both
factor degrees between `m` and `2*m`. The left factors are shared across all
output degrees and all choices of the cut. -/
theorem computes_middle_degree_cut {R V : Type} [CommSemiring R]
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) :
    let scale : MvPolynomial V R →+* Polynomial (MvPolynomial V R) :=
      MvPolynomial.eval₂Hom
        (Polynomial.C.comp (MvPolynomial.C : R →+* MvPolynomial V R))
        (fun v => Polynomial.C (MvPolynomial.X v) * Polynomial.X)
    ∃ a : Fin s → ℕ → MvPolynomial V R,
      (∀ i j, (a i j).IsHomogeneous j) ∧
      ∀ m d : ℕ, 0 < m → m < d →
        ∃ b : Fin s × Fin m → MvPolynomial V R,
          (∀ t, (b t).IsHomogeneous (d - (m + 1 + t.2.val)) ∧
            (d < m + 1 + t.2.val → b t = 0)) ∧
          (scale p).coeff d =
            ∑ t : Fin s × Fin m, a t.1 (m + 1 + t.2.val) * b t := by
  classical
  let L : MvPolynomial V R →+* Polynomial (MvPolynomial V R) :=
    MvPolynomial.eval₂Hom
      (Polynomial.C.comp (MvPolynomial.C : R →+* MvPolynomial V R))
      (fun v => Polynomial.C (MvPolynomial.X v) * Polynomial.X)
  let H (j : ℕ) : AddSubmonoid (MvPolynomial V R) :=
    { carrier := {q | q.IsHomogeneous j}
      zero_mem' := by
        change (0 : MvPolynomial V R).IsHomogeneous j
        exact?
      add_mem' := by
        intro x y hx hy
        change x.IsHomogeneous j at hx
        change y.IsHomogeneous j at hy
        exact hx.add hy }
  have oneH : (1 : MvPolynomial V R) ∈ H 0 := by
    change (1 : MvPolynomial V R).IsHomogeneous 0
    exact?
  have mulH {i j : ℕ} {x y : MvPolynomial V R}
      (hx : x ∈ H i) (hy : y ∈ H j) : x * y ∈ H (i + j) := by
    change x.IsHomogeneous i at hx
    change y.IsHomogeneous j at hy
    exact hx.mul hy
  have varC (v : V) (j : ℕ) :
      (L (X v)).coeff j = if j = 1 then X v else 0 := by
    have h : L (X v) = Polynomial.C (X v) * Polynomial.X := by simp [L]
    rw [h, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    by_cases hj : j = 1
    · subst j
      simp
    · simp [hj, Ne.symm hj]
  have litC (c : R) (j : ℕ) :
      (L (C c)).coeff j = if j = 0 then C c else 0 := by
    by_cases hj : j = 0
    · subst j
      simp [L]
    · simp [L, Polynomial.coeff_C, hj, Ne.symm hj]
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  have graded : ∀ k, k < s → ∀ j, (L (l k)).coeff j ∈ H j := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk j
      rcases hl k hk with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, t, ht, ha⟩ |
        ⟨i, hi, t, ht, hm⟩
      · by_cases hj : j = 1
        · subst j
          rw [hv, varC, if_pos rfl]
          change (X v : MvPolynomial V R).IsHomogeneous 1
          exact?
        · rw [hv, varC, if_neg hj]
          exact (H j).zero_mem
      · by_cases hj : j = 0
        · subst j
          rw [hc, litC, if_pos rfl]
          change (C c : MvPolynomial V R).IsHomogeneous 0
          exact?
        · rw [hc, litC, if_neg hj]
          exact (H j).zero_mem
      · rw [ha, map_add, Polynomial.coeff_add]
        exact (H j).add_mem (ih i hi (by omega) j) (ih t ht (by omega) j)
      · rw [hm, map_mul, Polynomial.coeff_mul]
        apply (H j).sum_mem
        intro z hz
        have he : z.1 + z.2 = j := Finset.mem_antidiagonal.mp hz
        rw [← he]
        exact mulH (ih i hi (by omega) z.1) (ih t ht (by omega) z.2)
  let a (i : Fin s) (j : ℕ) := (L (l i.val)).coeff j
  refine ⟨a, fun i j => graded i.val i.isLt j, ?_⟩
  intro m d hm hd
  let w (t : Fin s × Fin m) : ℕ := m + 1 + t.2.val
  let S (e : ℕ) : AddSubmonoid (MvPolynomial V R) :=
    { carrier := {x | ∃ b : Fin s × Fin m → MvPolynomial V R,
          (∀ t, b t ∈ H (e - w t) ∧ (e < w t → b t = 0)) ∧
          x = ∑ t, a t.1 (w t) * b t}
      zero_mem' := ⟨fun _ => 0, fun t => ⟨(H _).zero_mem, fun _ => rfl⟩, by simp⟩
      add_mem' := by
        rintro x y ⟨b, hb, hx⟩ ⟨c, hc, hy⟩
        refine ⟨fun t => b t + c t, fun t => ⟨(H _).add_mem (hb t).1 (hc t).1, ?_⟩, ?_⟩
        · intro h
          simp only [(hb t).2 h, (hc t).2 h, add_zero]
        · simp only [hx, hy, mul_add, Finset.sum_add_distrib] }
  have mulS {i j : ℕ} {x y : MvPolynomial V R}
      (hx : x ∈ S i) (hy : y ∈ H j) : x * y ∈ S (i + j) := by
    obtain ⟨b, hb, he⟩ := hx
    refine ⟨fun t => b t * y, ?_, ?_⟩
    · intro t
      by_cases hw : w t ≤ i
      · have hij : i + j - w t = i - w t + j := by omega
        refine ⟨?_, ?_⟩
        · rw [hij]
          exact mulH (hb t).1 hy
        · intro h
          omega
      · have hz := (hb t).2 (by omega : i < w t)
        simp only [hz, zero_mul]
        exact ⟨(H _).zero_mem, fun _ => rfl⟩
    · simp only [he, Finset.sum_mul, mul_assoc]
  have cut : ∀ k, k < s → ∀ e, m < e → (L (l k)).coeff e ∈ S e := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk e hme
      by_cases he : e ≤ m + m
      · let u : Fin s × Fin m := (⟨k, hk⟩, ⟨e - (m + 1), by omega⟩)
        have hw : w u = e := by dsimp [w, u]; omega
        refine ⟨fun t => if t = u then 1 else 0, ?_, ?_⟩
        · intro t
          by_cases ht : t = u
          · subst t
            constructor
            · simpa only [if_pos rfl, hw, Nat.sub_self] using oneH
            · intro hbad
              omega
          · exact ⟨by simpa only [if_neg ht] using (H (e - w t)).zero_mem,
              fun _ => if_neg ht⟩
        · calc
            (L (l k)).coeff e = a u.1 (w u) := by
              change (L (l k)).coeff e = (L (l k)).coeff (w u)
              rw [hw]
            _ = ∑ t : Fin s × Fin m, a t.1 (w t) * (if t = u then 1 else 0) := by
              simp [mul_ite]
      · rcases hl k hk with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, t, ht, ha⟩ |
          ⟨i, hi, t, ht, hmul⟩
        · rw [hv, varC, if_neg (by omega : e ≠ 1)]
          exact (S e).zero_mem
        · rw [hc, litC, if_neg (by omega : e ≠ 0)]
          exact (S e).zero_mem
        · rw [ha, map_add, Polynomial.coeff_add]
          exact (S e).add_mem (ih i hi (by omega) e hme) (ih t ht (by omega) e hme)
        · rw [hmul, map_mul, Polynomial.coeff_mul]
          apply (S e).sum_mem
          intro z hz
          have hdeg : z.1 + z.2 = e := Finset.mem_antidiagonal.mp hz
          rw [← hdeg]
          by_cases hleft : m < z.1
          · exact mulS (ih i hi (by omega) z.1 hleft) (graded t (by omega) z.2)
          · have hright : m < z.2 := by omega
            rw [Nat.add_comm z.1 z.2, mul_comm]
            exact mulS (ih t ht (by omega) z.2 hright) (graded i (by omega) z.1)
  have h := cut o ho d hd
  rw [hout] at h
  exact h



end Problem
