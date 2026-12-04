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

set_option maxHeartbeats 3000000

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
    (u, v) ∈ Finset.HasAntidiagonal.antidiagonal d ↔ u + v = d := by simp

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
        simp [Polynomial.coeff_monomial, hu]
      · intro hn
        exact (hn (cut_antidiagonal.mpr (show k + (d - k) = d by omega))).elim
    _ = _ := by simp

private theorem cutScale_coeff {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (d : ℕ) :
    cutScale ((cutScale p).coeff d) = Polynomial.monomial d ((cutScale p).coeff d) := by
  induction p using MvPolynomial.induction_on generalizing d with
  | C a => cases d <;> simp [cutScale_C, Polynomial.coeff_C]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p v hp =>
    cases d with
    | zero => simp [cutScale_X, Polynomial.coeff_mul, Polynomial.coeff_monomial]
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
        simp [Polynomial.coeff_monomial, show t ≠ 1 by omega]
      · rw [ha, cutScale_C]
        simp [Polynomial.coeff_C, show t ≠ 0 by omega]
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
      rw [cutScale_coeff]; simp
    _ = (cutScale (∑ j, gen j * c j)).coeff d := by rw [hc]
    _ = ∑ j, (cutScale (gen j) * cutScale (c j)).coeff d := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [gen]
      rw [cutScale_coeff]
      apply cut_monomial_coeff
      have := j.2.isLt
      omega

noncomputable def cutShift {R V : Type} [CommSemiring R] (u : V → R) :
    MvPolynomial V R →+* Polynomial (MvPolynomial V R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : R →+* MvPolynomial V R))
    (fun v => Polynomial.C (X v) + Polynomial.monomial 1 (C (u v)))

@[simp] private theorem cutShift_C {R V : Type} [CommSemiring R] (u : V → R) (a : R) :
    cutShift u (C a) = Polynomial.C (C a) := by simp [cutShift]

@[simp] private theorem cutShift_X {R V : Type} [CommSemiring R] (u : V → R) (v : V) :
    cutShift u (X v) = Polynomial.C (X v) + Polynomial.monomial 1 (C (u v)) := by
  simp [cutShift]

@[simp] private theorem cutShift_zeroCoeff {R V : Type} [CommSemiring R] (u : V → R)
    (p : MvPolynomial V R) : (cutShift u p).coeff 0 = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [Polynomial.coeff_mul, Polynomial.coeff_monomial, hp]

noncomputable def cutDir {R V : Type} [CommSemiring R] (u : V → R)
    (p : MvPolynomial V R) : MvPolynomial V R := (cutShift u p).coeff 1

@[simp] private theorem cutDir_zero {R V : Type} [CommSemiring R] (u : V → R) :
    cutDir u 0 = 0 := by simp [cutDir]

@[simp] private theorem cutDir_C {R V : Type} [CommSemiring R] (u : V → R) (a : R) :
    cutDir u (C a) = 0 := by simp [cutDir]

@[simp] private theorem cutDir_X {R V : Type} [CommSemiring R] (u : V → R) (v : V) :
    cutDir u (X v) = C (u v) := by simp [cutDir]

@[simp] private theorem cutDir_add {R V : Type} [CommSemiring R] (u : V → R)
    (p q : MvPolynomial V R) : cutDir u (p + q) = cutDir u p + cutDir u q := by
  simp [cutDir]

@[simp] private theorem cutDir_mul {R V : Type} [CommSemiring R] (u : V → R)
    (p q : MvPolynomial V R) :
    cutDir u (p * q) = cutDir u p * q + p * cutDir u q := by
  have ha : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(1, 0), (0, 1)} := by decide
  simp [cutDir, Polynomial.coeff_mul, ha, add_comm]

private noncomputable def cutL {R V : Type} [CommSemiring R] (n : ℕ)
    (p : MvPolynomial V R) := (cutScale p).coeff n

@[simp] private theorem cutL_zero {R V : Type} [CommSemiring R] (n : ℕ) :
    cutL n (0 : MvPolynomial V R) = 0 := by simp [cutL]

@[simp] private theorem cutL_add {R V : Type} [CommSemiring R] (n : ℕ)
    (p q : MvPolynomial V R) : cutL n (p + q) = cutL n p + cutL n q := by simp [cutL]

@[simp] private theorem cutL_C_zero {R V : Type} [CommSemiring R] (a : R) :
    cutL 0 (C a : MvPolynomial V R) = C a := by simp [cutL, cutScale_C]

@[simp] private theorem cutL_C_succ {R V : Type} [CommSemiring R] (a : R) (n : ℕ) :
    cutL (n + 1) (C a : MvPolynomial V R) = 0 := by simp [cutL, cutScale_C]

@[simp] private theorem cutL_mul_X_zero {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (v : V) : cutL 0 (p * X v) = 0 := by
  simp [cutL, cutScale_X, Polynomial.coeff_mul, Polynomial.coeff_monomial]

@[simp] private theorem cutL_mul_X_succ {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (v : V) (n : ℕ) :
    cutL (n + 1) (p * X v) = cutL n p * X v := by
  unfold cutL
  rw [map_mul, cutScale_X, mul_comm, cut_monomial_coeff _ _ (show 1 ≤ n + 1 by omega)]
  simp [mul_comm]

@[simp] private theorem cutL_mul_C {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (a : R) (n : ℕ) :
    cutL n (p * C a) = cutL n p * C a := by
  simp [cutL, cutScale_C, Polynomial.coeff_mul_C]

private theorem cutDir_layer {R V : Type} [CommSemiring R] (u : V → R)
    (p : MvPolynomial V R) :
    cutDir u (cutL 0 p) = 0 ∧ ∀ n, cutDir u (cutL (n + 1) p) = cutL n (cutDir u p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => exact ⟨by simp [hp.1, hq.1], fun n => by simp [hp.2, hq.2]⟩
  | mul_X p v hp =>
    refine ⟨by simp, fun n => ?_⟩
    cases n <;> simp [hp.1, hp.2]

noncomputable def cutPolar {R V : Type} [CommSemiring R] :
    List (V → R) → MvPolynomial V R → R
  | [], p => MvPolynomial.constantCoeff p
  | u :: us, p => cutPolar us (cutDir u p)

@[simp] private theorem cutPolar_zero {R V : Type} [CommSemiring R] (us : List (V → R)) :
    cutPolar us (0 : MvPolynomial V R) = 0 := by
  induction us with
  | nil => simp [cutPolar]
  | cons u us ih => simp [cutPolar, ih]

private theorem cutPolar_add {R V : Type} [CommSemiring R] (us : List (V → R))
    (p q : MvPolynomial V R) : cutPolar us (p + q) = cutPolar us p + cutPolar us q := by
  induction us generalizing p q with
  | nil => simp [cutPolar]
  | cons u us ih => simp [cutPolar, ih]

private theorem cutPolar_sum {R V I : Type} [CommSemiring R] (us : List (V → R))
    (t : Finset I) (f : I → MvPolynomial V R) :
    cutPolar us (∑ i ∈ t, f i) = ∑ i ∈ t, cutPolar us (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [hi, cutPolar_add, ih]

private theorem cutOrigin_layer {R V : Type} [CommSemiring R] (p : MvPolynomial V R) (n : ℕ) :
    MvPolynomial.constantCoeff (cutL n p) =
      if 0 = n then MvPolynomial.constantCoeff p else 0 := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C a => cases n <;> simp
  | add p q hp hq =>
    cases n <;> simp only [cutL_add, map_add, hp, hq] <;> simp
  | mul_X p v hp => cases n <;> simp

private theorem cutPolar_layer {R V : Type} [CommSemiring R] (us : List (V → R))
    (n : ℕ) (p : MvPolynomial V R) :
    cutPolar us (cutL n p) = if us.length = n then cutPolar us p else 0 := by
  induction us generalizing n p with
  | nil => exact cutOrigin_layer p n
  | cons u us ih =>
    cases n with
    | zero =>
      calc
        cutPolar (u :: us) (cutL 0 p) = cutPolar us (cutDir u (cutL 0 p)) := rfl
        _ = cutPolar us 0 := congrArg (cutPolar us) (cutDir_layer u p).1
        _ = 0 := cutPolar_zero us
        _ = _ := (if_neg (show (u :: us).length ≠ 0 by simp)).symm
    | succ n =>
      calc
        cutPolar (u :: us) (cutL (n + 1) p) =
            cutPolar us (cutDir u (cutL (n + 1) p)) := rfl
        _ = cutPolar us (cutL n (cutDir u p)) :=
          congrArg (cutPolar us) ((cutDir_layer u p).2 n)
        _ = if us.length = n then cutPolar us (cutDir u p) else 0 := ih _ _
        _ = _ := by simp only [List.length_cons, Nat.succ.injEq, cutPolar]

def cutShuffle {A B : Type} [Add B] : List A → (List A → List A → B) → B
  | [], f => f [] []
  | u :: us, f =>
      cutShuffle us (fun a b => f (u :: a) b) + cutShuffle us (fun a b => f a (u :: b))

private theorem cutPolar_mul {R V : Type} [CommSemiring R] (us : List (V → R))
    (p q : MvPolynomial V R) :
    cutPolar us (p * q) = cutShuffle us (fun a b => cutPolar a p * cutPolar b q) := by
  induction us generalizing p q with
  | nil => simp [cutPolar, cutShuffle]
  | cons u us ih => simp only [cutPolar, cutDir_mul, cutPolar_add, ih, cutShuffle]

theorem balanced_polar_partitions_of_computes {R V : Type} [CommSemiring R]
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) (h : ℕ) (hh : 0 < h) :
    ∃ b : Fin s → MvPolynomial V R, ∀ d : ℕ, 2 * h ≤ d →
      ∃ c : Fin s × Fin h → MvPolynomial V R,
        ∀ us : List (V → R), us.length = d →
          cutPolar us p = ∑ j : Fin s × Fin h, cutShuffle us (fun left right =>
            if left.length = h + j.2.val ∧ right.length = d - (h + j.2.val) then
              cutPolar left (b j.1) * cutPolar right (c j)
            else 0) := by
  classical
  obtain ⟨b, hb⟩ := balanced_slices_of_computes hp h hh
  refine ⟨b, fun d hd => ?_⟩
  obtain ⟨c, hc⟩ := hb d hd
  refine ⟨c, fun us hu => ?_⟩
  change cutL d p = ∑ j : Fin s × Fin h,
    cutL (h + j.2.val) (b j.1) * cutL (d - (h + j.2.val)) (c j) at hc
  calc
    cutPolar us p = cutPolar us (cutL d p) := by simp [cutPolar_layer, hu]
    _ = _ := by
      rw [hc, cutPolar_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [cutPolar_mul]
      apply congrArg (cutShuffle us)
      funext left right
      rw [cutPolar_layer, cutPolar_layer]
      split_ifs <;> simp_all

private theorem cutPolar_C_mul {R V : Type} [CommSemiring R] (us : List (V → R))
    (a : R) (p : MvPolynomial V R) : cutPolar us (C a * p) = a * cutPolar us p := by
  induction us generalizing p with
  | nil => simp [cutPolar]
  | cons u us ih =>
    change cutPolar us (cutDir u (C a * p)) = a * cutPolar us (cutDir u p)
    rw [cutDir_mul, cutDir_C, zero_mul, zero_add, ih]

private theorem cutDir_word_off {R V I : Type} [CommSemiring R]
    (u : V → R) (v : I → V) (l : List I) (ho : ∀ i ∈ l, u (v i) = 0) :
    cutDir u ((l.map fun i => (X (v i) : MvPolynomial V R)).prod) = 0 := by
  induction l with
  | nil => simp [cutDir]
  | cons i l ih =>
    have hi : u (v i) = 0 := ho i (by simp)
    have ht : ∀ j ∈ l, u (v j) = 0 := fun j hj => ho j (by simp [hj])
    simp only [List.map_cons, List.prod_cons, cutDir_mul, cutDir_X, hi,
      map_zero, zero_mul, ih ht, mul_zero, add_zero]

private theorem cutPolar_word {R V I : Type} [CommSemiring R]
    (l : List I) (dir : I → V → R) (v : I → V)
    (ho : l.Pairwise fun i j => dir i (v j) = 0) :
    cutPolar (l.map dir) ((l.map fun i => (X (v i) : MvPolynomial V R)).prod) =
      (l.map fun i => dir i (v i)).prod := by
  induction l with
  | nil => simp [cutPolar]
  | cons i l ih =>
    obtain ⟨hoff, ht⟩ := List.pairwise_cons.mp ho
    simp only [List.map_cons, List.prod_cons, cutPolar, cutDir_mul, cutDir_X,
      cutDir_word_off (dir i) v l hoff, mul_zero, add_zero, cutPolar_C_mul, ih ht]

-- Directions supported on separate variable blocks recover the tensor
-- contraction itself, with no division by a factorial in small characteristic.
theorem balanced_tensor_contractions_of_computes {R V I A : Type} [CommSemiring R]
    (l : List I) (t : Finset A) (pick : A → I → V) (weight : A → R)
    {s : ℕ} (h : ℕ) (hh : 0 < h) (hd : 2 * h ≤ l.length)
    (hp : Computes (∑ a ∈ t, C (weight a) *
      (l.map fun i => (X (pick a i) : MvPolynomial V R)).prod) s) :
    ∃ (b : Fin s → MvPolynomial V R) (c : Fin s × Fin h → MvPolynomial V R),
      ∀ dir : I → V → R, (∀ a ∈ t, l.Pairwise fun i j => dir i (pick a j) = 0) →
        (∑ a ∈ t, weight a * (l.map fun i => dir i (pick a i)).prod) =
          ∑ j : Fin s × Fin h, cutShuffle (l.map dir) (fun left right =>
            if left.length = h + j.2.val ∧ right.length = l.length - (h + j.2.val) then
              cutPolar left (b j.1) * cutPolar right (c j)
            else 0) := by
  classical
  obtain ⟨b, hb⟩ := balanced_polar_partitions_of_computes hp h hh
  obtain ⟨c, hc⟩ := hb l.length hd
  refine ⟨b, c, fun dir hf => ?_⟩
  rw [← hc (l.map dir) (by simp), cutPolar_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [cutPolar_C_mul, cutPolar_word l dir (pick a) (hf a ha)]



end Problem
