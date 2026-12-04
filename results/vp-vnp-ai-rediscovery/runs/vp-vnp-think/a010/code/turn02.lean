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

noncomputable def cutScale {R V : Type} [CommSemiring R] :
    MvPolynomial V R →+* Polynomial (MvPolynomial V R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : R →+* MvPolynomial V R))
    (fun v => Polynomial.monomial 1 (X v))

private theorem cutScale_C {R V : Type} [CommSemiring R] (a : R) :
    cutScale (C a : MvPolynomial V R) = Polynomial.C (C a) := by
  simp [cutScale]

private theorem cutScale_X {R V : Type} [CommSemiring R] (v : V) :
    cutScale (X v : MvPolynomial V R) = Polynomial.monomial 1 (X v) := by
  simp [cutScale]

private theorem cut_antidiagonal {u v d : ℕ} :
    (u, v) ∈ Finset.HasAntidiagonal.antidiagonal d ↔ u + v = d := by
  first
  | (simp; done)
  | exact Finset.HasAntidiagonal.mem_antidiagonal
  | exact Finset.Nat.mem_antidiagonal
  | exact Nat.mem_antidiagonal
  | exact?

private theorem cut_monomial_coeff {A : Type} [CommSemiring A]
    (a : A) (q : Polynomial A) {k d : ℕ} (hk : k ≤ d) :
    (Polynomial.monomial k a * q).coeff d = a * q.coeff (d - k) := by
  classical
  rw [Polynomial.coeff_mul]
  calc
    _ = (Polynomial.monomial k a).coeff k * q.coeff (d - k) := by
      apply Finset.sum_eq_single (k, d - k)
      · rintro ⟨u, v⟩ huv hne
        have hs := cut_antidiagonal.mp huv
        have hu : u ≠ k := by
          intro he
          exact hne (Prod.ext he (show v = d - k by omega))
        simp [Polynomial.coeff_monomial, hu, Ne.symm hu]
      · intro hn
        exact (hn (cut_antidiagonal.mpr (show k + (d - k) = d by omega))).elim
    _ = _ := by simp

private theorem cutScale_coeff {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (d : ℕ) :
    cutScale ((cutScale p).coeff d) = Polynomial.monomial d ((cutScale p).coeff d) := by
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    cases d <;> simp [cutScale_C, Polynomial.coeff_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p v hp =>
    cases d with
    | zero =>
      simp [cutScale_X, Polynomial.coeff_mul, Polynomial.coeff_monomial]
    | succ d =>
      have hs : (cutScale (p * X v)).coeff (d + 1) = X v * (cutScale p).coeff d := by
        rw [map_mul, cutScale_X, mul_comm, cut_monomial_coeff _ _ (show 1 ≤ d + 1 by omega)]
        simp
      rw [hs, map_mul, cutScale_X, hp, Polynomial.monomial_mul_monomial, Nat.add_comm 1 d]

theorem balanced_slices_of_computes {R V : Type} [CommSemiring R]
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) (h : ℕ) (hh : 0 < h) :
    ∃ b : Fin s → MvPolynomial V R, ∀ d : ℕ, 2 * h ≤ d →
      ∃ c : Fin s × Fin h → MvPolynomial V R,
        (cutScale p).coeff d =
          ∑ j : Fin s × Fin h,
            (cutScale (b j.1)).coeff (h + j.2.val) *
              (cutScale (c j)).coeff (d - (h + j.2.val)) := by
  classical
  obtain ⟨l, hl, out, hout, heq⟩ := hp
  let gen : Fin s × Fin h → MvPolynomial V R :=
    fun j => (cutScale (l j.1.val)).coeff (h + j.2.val)
  let J : Ideal (MvPolynomial V R) := {
    carrier := {q | ∃ c : Fin s × Fin h → MvPolynomial V R, q = ∑ j, gen j * c j}
    zero_mem' := ⟨fun _ => 0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨fun j => a j + b j, by simp [mul_add, Finset.sum_add_distrib]⟩
    smul_mem' := by
      rintro a _ ⟨c, rfl⟩
      refine ⟨fun j => c j * a, ?_⟩
      change a * (∑ j, gen j * c j) = _
      rw [mul_comm a, Finset.sum_mul]
      simp only [mul_assoc] }
  have hgen (j : Fin s × Fin h) : gen j ∈ J := by
    refine ⟨fun i => if j = i then 1 else 0, ?_⟩
    simp [mul_ite]
  have hcut : ∀ i, i < s → ∀ t, h ≤ t → (cutScale (l i)).coeff t ∈ J := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro his t ht
      by_cases hm : t < 2 * h
      · have hj := hgen (⟨i, his⟩, ⟨t - h, by omega⟩)
        simpa only [gen, show h + (t - h) = t by omega] using hj
      rcases hl i his with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨u, hu, v, hv, hadd⟩ |
        ⟨u, hu, v, hv, hmul⟩
      · rw [hv, cutScale_X]
        simpa [Polynomial.coeff_monomial, show 1 ≠ t by omega, show t ≠ 1 by omega]
          using J.zero_mem
      · rw [ha, cutScale_C]
        simpa [Polynomial.coeff_C, show 0 ≠ t by omega, show t ≠ 0 by omega]
          using J.zero_mem
      · rw [hadd, map_add, Polynomial.coeff_add]
        exact J.add_mem (ih u hu (by omega) t ht) (ih v hv (by omega) t ht)
      · rw [hmul, map_mul, Polynomial.coeff_mul]
        apply J.sum_mem
        rintro ⟨a, b⟩ hab
        have hs := cut_antidiagonal.mp hab
        by_cases ha : h ≤ a
        · rw [mul_comm]
          exact J.mul_mem_left _ (ih u hu (by omega) a ha)
        · exact J.mul_mem_left _ (ih v hv (by omega) b (by omega))
  refine ⟨fun i => l i.val, ?_⟩
  intro d hd
  have he := hcut out hout d (by omega)
  rw [heq] at he
  obtain ⟨c, hc⟩ := he
  refine ⟨c, ?_⟩
  calc
    (cutScale p).coeff d = (cutScale ((cutScale p).coeff d)).coeff d := by
      rw [cutScale_coeff] <;> simp
    _ = (cutScale (∑ j, gen j * c j)).coeff d := by rw [hc]
    _ = ∑ j, (cutScale (gen j) * cutScale (c j)).coeff d := by
      first | (simp; done) | simp [Polynomial.finset_sum_coeff]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [gen]
      rw [cutScale_coeff]
      apply cut_monomial_coeff
      have := j.2.isLt
      omega



end Problem
