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

namespace LBMatrix

variable {K I Q S : Type} [Field K] [Fintype I] [Fintype Q]
  [DecidableEq I] [DecidableEq Q]

def dot {H : Type} [Fintype H] (a v : H → K) : K := ∑ h, a h * v h

def unitRow {H : Type} [DecidableEq H] (j h : H) : K := if h = j then 1 else 0

theorem dot_unit {H : Type} [Fintype H] [DecidableEq H] (j : H) (v : H → K) :
    dot (unitRow j) v = v j := by
  classical
  simp [dot, unitRow, ite_mul]

theorem dot_sub {H : Type} [Fintype H] (a b v : H → K) :
    dot (fun j => a j - b j) v = dot a v - dot b v := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

theorem dot_scale {H : Type} [Fintype H] (c : K) (a v : H → K) :
    dot (fun j => c * a j) v = c * dot a v := by
  simp [dot, Finset.mul_sum, mul_assoc]

def KerEq (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (lp rt : Q → K) (v : (I ⊕ Q) → K) : Prop :=
  (∀ i, dot (O i) v = μ * v (.inl i)) ∧
    ∀ j, v (.inr j) = rt j * dot (L j) v + lp j * dot (R j) v

def mat (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (lp rt : Q → K) : Matrix (I ⊕ Q) (I ⊕ Q) K :=
  fun a e => match e with
    | .inl i => O i a - μ * unitRow (.inl i) a
    | .inr j => unitRow (.inr j) a - rt j * L j a - lp j * R j a

theorem mat_kernel (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (lp rt : Q → K) (v : (I ⊕ Q) → K) :
    (mat μ O L R lp rt).transpose.mulVec v = 0 ↔ KerEq μ O L R lp rt v := by
  have hi (i : I) : (mat μ O L R lp rt).transpose.mulVec v (.inl i) =
      dot (O i) v - μ * v (.inl i) := by
    change dot (fun a => O i a - μ * unitRow (.inl i) a) v = _
    rw [dot_sub, dot_scale, dot_unit]
  have hj (j : Q) : (mat μ O L R lp rt).transpose.mulVec v (.inr j) =
      v (.inr j) - rt j * dot (L j) v - lp j * dot (R j) v := by
    change dot (fun a => unitRow (.inr j) a - rt j * L j a - lp j * R j a) v = _
    rw [dot_sub, dot_sub, dot_unit, dot_scale, dot_scale]
  constructor
  · intro h
    constructor
    · intro i
      exact sub_eq_zero.mp ((hi i).symm.trans (congrFun h (.inl i)))
    · intro j
      have he : v (.inr j) - rt j * dot (L j) v - lp j * dot (R j) v = 0 :=
        (hj j).symm.trans (congrFun h (.inr j))
      linear_combination he
  · rintro ⟨hI, hQ⟩
    funext a
    cases a with
    | inl i => simp [hi, hI]
    | inr j =>
      rw [hj, hQ]
      change _ = (0 : K)
      ring

theorem fiberMatrices (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (left right : S → Q → K)
    (simple : ∀ t v, KerEq μ O L R (left t) (right t) v → v = 0)
    (distinct : ∀ p t : S, p ≠ t → ∃ v, v ≠ 0 ∧ KerEq μ O L R (left p) (right t) v) :
    ∃ (M : S → S → Matrix (I ⊕ Q) (I ⊕ Q) K)
      (h : S → Q → K) (U : S → (I ⊕ Q) → (I ⊕ Q) → K)
      (V : S → (I ⊕ Q) → Q → K),
      (∀ p t a i, M p t a (.inl i) = U t a (.inl i)) ∧
      (∀ p t a j, M p t a (.inr j) = h p j * V t a j + U t a (.inr j)) ∧
      (∀ t, (M t t).det ≠ 0) ∧ (∀ p t, p ≠ t → (M p t).det = 0) := by
  let M (p t : S) := mat μ O L R (left p) (right t)
  refine ⟨M, left, fun t a => Sum.elim (fun i => O i a - μ * unitRow (.inl i) a)
    (fun j => unitRow (.inr j) a - right t j * L j a),
    fun _ a j => -R j a, fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro p t a j
    change _ - _ - _ = _ * (-_) + (_ - _)
    ring
  · intro t
    rw [← Matrix.det_transpose]
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y he
    apply sub_eq_zero.mp
    apply simple t
    apply (mat_kernel ..).mp
    change (M t t).transpose.mulVec (x-y) = 0
    rw [Matrix.mulVec_sub, he, sub_self]
  · intro p t hpt
    obtain ⟨v, hv, hker⟩ := distinct p t hpt
    by_contra hd
    apply hv
    apply Matrix.eq_zero_of_mulVec_eq_zero (M := (M p t).transpose)
      (by rwa [Matrix.det_transpose])
    exact (mat_kernel ..).mpr hker

end LBMatrix

namespace LBFiber

theorem det_separate {K S I Q : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype Q] [DecidableEq Q]
    (M : S → S → Matrix (I ⊕ Q) (I ⊕ Q) K)
    (h : S → Q → K) (U : S → (I ⊕ Q) → (I ⊕ Q) → K)
    (V : S → (I ⊕ Q) → Q → K)
    (hI : ∀ p t a i, M p t a (.inl i) = U t a (.inl i))
    (hQ : ∀ p t a j, M p t a (.inr j) = h p j * V t a j + U t a (.inr j)) :
    ∃ B : Finset Q → S → K, ∀ p t,
      (M p t).det = ∑ T : Finset Q, (∏ j ∈ T, h p j) * B T t := by
  classical
  let c (σ : Equiv.Perm (I ⊕ Q)) (t : S) : K :=
    (Equiv.Perm.sign σ : ℤ) * ∏ i : I, U t (σ (.inl i)) (.inl i)
  let d (σ : Equiv.Perm (I ⊕ Q)) (T : Finset Q) (t : S) : K :=
    ((∏ j ∈ T, V t (σ (.inr j)) j) *
      ∏ j ∈ Finset.univ \ T, U t (σ (.inr j)) (.inr j))
  refine ⟨fun T t => ∑ σ, c σ t * d σ T t, ?_⟩
  intro p t
  have oneTerm (σ : Equiv.Perm (I ⊕ Q)) :
      (Equiv.Perm.sign σ : ℤ) * (∏ i, M p t (σ i) i) =
        ∑ T : Finset Q, (∏ j ∈ T, h p j) * (c σ t * d σ T t) := by
    rw [Fintype.prod_sum_type]
    simp only [hI, hQ, ← mul_assoc]
    change c σ t * (∏ j : Q, (h p j * V t (σ (.inr j)) j + U t (σ (.inr j)) (.inr j))) = _
    rw [Finset.prod_add, Finset.powerset_univ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.prod_mul_distrib]
    dsimp [d]
    ring
  calc
    (M p t).det = ∑ σ : Equiv.Perm (I ⊕ Q),
        (↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, M p t (σ i) i := Matrix.det_apply' _
    _ = ∑ σ : Equiv.Perm (I ⊕ Q), ∑ T : Finset Q,
        (∏ j ∈ T, h p j) * (c σ t * d σ T t) := Finset.sum_congr rfl fun σ _ => oneTerm σ
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

theorem simpleFiber {K S I Q : Type} [Field K] [Fintype S] [Fintype I] [DecidableEq I]
    [Fintype Q] [DecidableEq Q]
    (M : S → S → Matrix (I ⊕ Q) (I ⊕ Q) K)
    (h : S → Q → K) (U : S → (I ⊕ Q) → (I ⊕ Q) → K) (V : S → (I ⊕ Q) → Q → K)
    (hI : ∀ p t a i, M p t a (.inl i) = U t a (.inl i))
    (hQ : ∀ p t a j, M p t a (.inr j) = h p j * V t a j + U t a (.inr j))
    (nonzero : ∀ t, (M t t).det ≠ 0)
    (zero : ∀ p t, p ≠ t → (M p t).det = 0) : Fintype.card S ≤ 2 ^ Fintype.card Q := by
  classical
  obtain ⟨B, hB⟩ := det_separate M h U V hI hQ
  let L : Matrix S (Finset Q) K := fun p T => ∏ j ∈ T, h p j
  let R : Matrix (Finset Q) S K := fun T t => B T t * ((M t t).det)⁻¹
  have hid : L * R = 1 := by
    ext p t
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ T : Finset Q, (∏ j ∈ T, h p j) * (B T t * _)) = _
    simp only [← mul_assoc, ← Finset.sum_mul, ← hB]
    by_cases he : p = t
    · subst p
      simp [nonzero]
    · simp [he, zero p t he]
  calc
    Fintype.card S = (L*R).rank := by rw [hid, Matrix.rank_one]
    _ ≤ L.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Finset Q) := Matrix.rank_le_card_width _
    _ = _ := Fintype.card_finset

end LBFiber

namespace LBRoots

theorem unity {K : Type} [Field K] [IsAlgClosed K] (d : ℕ) (hd : (d : K) ≠ 0) :
    ∃ T : Finset K, T.card = d ∧ ∀ a ∈ T, a ^ d = 1 := by
  classical
  let f : Polynomial K := Polynomial.X ^ d - Polynomial.C 1
  have hdeg : f.natDegree = d := Polynomial.natDegree_X_pow_sub_C 1
  have hd' : d ≠ 0 := by
    intro h
    exact hd (by simp [h])
  have hf : f ≠ 0 := by
    intro h
    exact hd' (by simpa [h] using hdeg.symm)
  have hs : f.Separable := Polynomial.separable_X_pow_sub_C _ hd one_ne_zero
  refine ⟨f.roots.toFinset, ?_, ?_⟩
  · calc
      f.roots.toFinset.card = f.roots.card :=
        Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs)
      _ = f.natDegree := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
      _ = d := hdeg
  · intro a ha
    have hh := (Polynomial.mem_roots hf).mp (Multiset.mem_toFinset.mp ha)
    change Polynomial.eval a f = 0 at hh
    simpa [f, sub_eq_zero] using hh

theorem scalarFiber {K : Type} [Field K] [IsAlgClosed K] (n : ℕ) (hn : 2 ≤ n) :
    ∃ (T : Finset K) (μ b : K), T.card = n ∧
      (∀ a ∈ T, a ^ n = μ * a + b) ∧
      ∀ a ∈ T, (n : K) * a ^ (n-1) - μ ≠ 0 := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hd0 : n-1 ≠ 0 := by omega
  have hstep : n-1+1 = n := by omega
  by_cases hc : (n : K) = 0
  · have hdc : ((n-1 : ℕ) : K) ≠ 0 := by
      have hh : ((n-1 : ℕ) : K) + 1 = 0 := calc
        _ = ((n-1+1 : ℕ) : K) := by push_cast; rfl
        _ = 0 := by rwa [hstep]
      intro h
      simp [h] at hh
    obtain ⟨T, ht, hroot⟩ := unity (K := K) (n-1) hdc
    have hz : (0 : K) ∉ T := by
      intro h
      simpa [zero_pow hd0] using hroot 0 h
    refine ⟨insert 0 T, 1, 0, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hz, ht, hstep]
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp [zero_pow hn0]
      · calc
          a ^ n = a ^ (n-1) * a := by rw [← pow_succ, hstep]
          _ = 1 * a + 0 := by rw [hroot a ha, add_zero]
    · intro a _
      simp [hc]
  · obtain ⟨T, ht, hroot⟩ := unity (K := K) n hc
    refine ⟨T, 0, 1, ht, fun a ha => by simpa using hroot a ha, ?_⟩
    intro a ha
    have hne : a ≠ 0 := by
      intro hz
      simpa [hz, zero_pow hn0] using hroot a ha
    simpa only [sub_zero] using mul_ne_zero hc (pow_ne_zero (n-1) hne)

end LBRoots

namespace LBFinite

open LBMatrix

structure Aff (K H : Type) where
  bias : K
  wt : H → K

noncomputable def realize {K H I : Type} [Field K] [Fintype H] (a : Aff K H)
    (Y : H → MvPolynomial I K) : MvPolynomial I K :=
  C a.bias + ∑ h, C (a.wt h) * Y h

structure Tape (K I : Type) [Field K] [Fintype I] (q : ℕ)
    (f : I → MvPolynomial I K) where
  z : Fin q → MvPolynomial I K
  L : Fin q → Aff K (I ⊕ Fin q)
  R : Fin q → Aff K (I ⊕ Fin q)
  O : I → Aff K (I ⊕ Fin q)
  earlier : ∀ t j, t ≤ j → (L t).wt (.inr j) = 0 ∧ (R t).wt (.inr j) = 0
  gate : ∀ t, z t = realize (L t) (Sum.elim X z) * realize (R t) (Sum.elim X z)
  output : ∀ i, realize (O i) (Sum.elim X z) = f i

theorem affine_diff {K H I : Type} [Field K] [Fintype H] (a : Aff K H)
    (Y : H → MvPolynomial I K) (p t : I → K) :
    eval p (realize a Y) - eval t (realize a Y) =
      dot a.wt (fun h => eval p (Y h) - eval t (Y h)) := by
  simp only [realize, dot, map_add, map_sum, map_mul, eval_C, mul_sub, Finset.sum_sub_distrib]
  ring

noncomputable def dir {K I : Type} [Field K] [Fintype I] (p v : I → K)
    (f : MvPolynomial I K) : K := ∑ i, eval p (pderiv i f) * v i

theorem dir_X {K I : Type} [Field K] [Fintype I] (p v : I → K) (j : I) :
    dir p v (X j) = v j := by
  classical
  unfold dir
  rw [Finset.sum_eq_single j]
  · simp [pderiv_X]
  · intro i _ hij
    simp [pderiv_X, Pi.single_eq_of_ne hij.symm]
  · simp

theorem dir_C {K I : Type} [Field K] [Fintype I] (p v : I → K) (a : K) :
    dir p v (C a) = 0 := by simp [dir]

theorem dir_add {K I : Type} [Field K] [Fintype I] (p v : I → K)
    (f g : MvPolynomial I K) : dir p v (f + g) = dir p v f + dir p v g := by
  simp [dir, add_mul, Finset.sum_add_distrib]

theorem dir_mul {K I : Type} [Field K] [Fintype I] (p v : I → K)
    (f g : MvPolynomial I K) : dir p v (f * g) =
      eval p f * dir p v g + eval p g * dir p v f := by
  simp only [dir, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem dir_sum {K I H : Type} [Field K] [Fintype I] [Fintype H] (p v : I → K)
    (Y : H → MvPolynomial I K) : dir p v (∑ h, Y h) = ∑ h, dir p v (Y h) := by
  simp only [dir, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem dir_aff {K H I : Type} [Field K] [Fintype H] [Fintype I] (a : Aff K H)
    (Y : H → MvPolynomial I K) (p v : I → K) :
    dir p v (realize a Y) = dot a.wt (fun h => dir p v (Y h)) := by
  simp [realize, dot, dir_add, dir_C, dir_sum, dir_mul]

theorem dot_earlier {K I : Type} [Field K] [Fintype I] {q : ℕ}
    (a : Aff K (I ⊕ Fin q)) (t : Fin q) (ha : ∀ j, t ≤ j → a.wt (.inr j) = 0)
    {v w : I ⊕ Fin q → K} (hi : ∀ i, v (.inl i) = w (.inl i))
    (hj : ∀ j < t, v (.inr j) = w (.inr j)) : dot a.wt v = dot a.wt w := by
  unfold dot
  apply Finset.sum_congr rfl
  rintro (i | j) _
  · rw [hi]
  · by_cases h : j < t
    · rw [hj j h]
    · simp [ha j (le_of_not_gt h)]

theorem dir_X_pow {K I : Type} [Field K] [Fintype I] (p v : I → K) (i : I) (m : ℕ) :
    dir p v ((X i)^m) = ((m : K) * p i ^ (m-1)) * v i := by
  induction m with
  | zero => simp [dir]
  | succ m ih =>
    rw [pow_succ, dir_mul, dir_X, ih, map_pow, eval_X]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      ring

theorem tape_kernels {K I S : Type} [Field K] [Fintype I] {q n : ℕ}
    (T : Tape K I q (fun i => (X i)^n))
    (x : S → I → K) (hinj : Function.Injective x) (μ b : K)
    (hfiber : ∀ p i, x p i ^ n = μ * x p i + b)
    (hsep : ∀ p i, (n : K) * x p i ^ (n-1) - μ ≠ 0) :
    ∃ left right : S → Fin q → K,
      (∀ t v, KerEq μ (fun i => (T.O i).wt) (fun j => (T.L j).wt)
        (fun j => (T.R j).wt) (left t) (right t) v → v = 0) ∧
      ∀ p t : S, p ≠ t → ∃ v, v ≠ 0 ∧ KerEq μ (fun i => (T.O i).wt)
        (fun j => (T.L j).wt) (fun j => (T.R j).wt) (left p) (right t) v := by
  classical
  let Y : I ⊕ Fin q → MvPolynomial I K := Sum.elim X T.z
  let E (p : S) (a : Aff K (I ⊕ Fin q)) := eval (x p) (realize a Y)
  refine ⟨fun p j => E p (T.L j), fun p j => E p (T.R j), ?_, ?_⟩
  · intro p v hv
    let u (i : I) := v (.inl i)
    let w (a : I ⊕ Fin q) := dir (x p) u (Y a)
    have hbase (i : I) : v (.inl i) = w (.inl i) := (dir_X (x p) u i).symm
    have aux : ∀ m : ℕ, ∀ j : Fin q, j.val < m → v (.inr j) = w (.inr j) := by
      intro m
      induction m with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hj
        have prev (k : Fin q) (hk : k < j) : v (.inr k) = w (.inr k) := by
          apply ih
          change k.val < j.val at hk
          omega
        have hl := dot_earlier (T.L j) j (fun k h => (T.earlier j k h).1) hbase prev
        have hr := dot_earlier (T.R j) j (fun k h => (T.earlier j k h).2) hbase prev
        rw [hv.2 j, hl, hr]
        change E p (T.R j) * dot (T.L j).wt w + E p (T.L j) * dot (T.R j).wt w =
          dir (x p) u (T.z j)
        rw [T.gate j, dir_mul]
        change E p (T.R j) * dot (T.L j).wt w + E p (T.L j) * dot (T.R j).wt w =
          E p (T.L j) * dir (x p) u (realize (T.R j) Y) +
          E p (T.R j) * dir (x p) u (realize (T.L j) Y)
        rw [dir_aff, dir_aff]
        exact add_comm _ _
    have hvw : v = w := by
      funext a
      cases a with
      | inl i => exact hbase i
      | inr j => exact aux q j j.isLt
    have hu : u = 0 := by
      funext i
      have eqn : ((n : K) * x p i ^ (n-1)) * u i = μ * u i := calc
        _ = dir (x p) u ((X i)^n) := (dir_X_pow _ _ _ _).symm
        _ = dir (x p) u (realize (T.O i) Y) := congrArg _ (T.output i).symm
        _ = dot (T.O i).wt w := dir_aff _ _ _ _
        _ = dot (T.O i).wt v := congrArg _ hvw.symm
        _ = _ := hv.1 i
      have hz : ((n : K) * x p i ^ (n-1) - μ) * u i = 0 := by linear_combination eqn
      exact (mul_eq_zero.mp hz).resolve_left (hsep p i)
    rw [hvw]
    funext a
    simp [w, hu, dir]
  · intro p t hpt
    let δ (a : I ⊕ Fin q) := eval (x p) (Y a) - eval (x t) (Y a)
    have hD (a : Aff K (I ⊕ Fin q)) : dot a.wt δ = E p a - E t a :=
      (affine_diff a Y (x p) (x t)).symm
    have hinput (i : I) : δ (.inl i) = x p i - x t i := by simp [δ, Y]
    refine ⟨δ, ?_, ?_, ?_⟩
    · intro hz
      apply hpt
      apply hinj
      funext i
      apply sub_eq_zero.mp
      exact (hinput i).symm.trans (congrFun hz (.inl i))
    · intro i
      rw [hD, hinput]
      change eval (x p) (realize (T.O i) (Sum.elim X T.z)) -
        eval (x t) (realize (T.O i) (Sum.elim X T.z)) = _
      rw [T.output i]
      simp only [map_pow, eval_X, hfiber]
      ring
    · intro j
      rw [hD, hD]
      change eval (x p) (T.z j) - eval (x t) (T.z j) = _
      rw [T.gate j]
      simp only [map_mul]
      change E p (T.L j) * E p (T.R j) - E t (T.L j) * E t (T.R j) = _
      ring

def mapAff {K E H : Type} [Field K] [Field E] (φ : K →+* E) (a : Aff K H) : Aff E H :=
  ⟨φ a.bias, fun h => φ (a.wt h)⟩

theorem map_realize {K E H I : Type} [Field K] [Field E] [Fintype H] (φ : K →+* E)
    (a : Aff K H) (Y : H → MvPolynomial I K) :
    MvPolynomial.map φ (realize a Y) =
      realize (mapAff φ a) (fun h => MvPolynomial.map φ (Y h)) := by
  simp [realize, mapAff]

theorem tapeMap {K E I : Type} [Field K] [Field E] [Fintype I] {q : ℕ}
    {f : I → MvPolynomial I K} (φ : K →+* E) (T : Tape K I q f) :
    Nonempty (Tape E I q (fun i => MvPolynomial.map φ (f i))) := by
  let z (j : Fin q) := MvPolynomial.map φ (T.z j)
  have hY : (fun a => MvPolynomial.map φ ((Sum.elim X T.z) a)) = Sum.elim X z := by
    funext a
    cases a <;> simp [z]
  refine ⟨⟨z, fun j => mapAff φ (T.L j), fun j => mapAff φ (T.R j),
    fun i => mapAff φ (T.O i), ?_, ?_, ?_⟩⟩
  · intro t j ht
    simp [mapAff, (T.earlier t j ht).1, (T.earlier t j ht).2]
  · intro t
    simpa only [z, map_mul, map_realize, hY] using congrArg (MvPolynomial.map φ) (T.gate t)
  · intro i
    simpa only [map_realize, hY] using congrArg (MvPolynomial.map φ) (T.output i)

theorem allFieldTapeBound {K I : Type} [Field K] [Fintype I] {q n : ℕ}
    (hn : 2 ≤ n) (T : Tape K I q (fun i => (X i)^n)) :
    n ^ Fintype.card I ≤ 2 ^ q := by
  classical
  let E := AlgebraicClosure K
  obtain ⟨T'⟩ := tapeMap (algebraMap K E) T
  have TE : Tape E I q (fun i => (X i)^n) := by simpa using T'
  obtain ⟨D, μ, b, hd, he, hs⟩ := LBRoots.scalarFiber (K := E) n hn
  let x (p : I → ↥D) (i : I) : E := (p i).val
  have hi : Function.Injective x := fun p t h => funext fun i => Subtype.ext (congrFun h i)
  obtain ⟨lp, rt, hsimple, hdistinct⟩ := tape_kernels TE x hi μ b
    (fun p i => he _ (p i).property) (fun p i => hs _ (p i).property)
  obtain ⟨M, h, U, V, hI, hQ, hnz, hz⟩ := LBMatrix.fiberMatrices μ
    (fun i => (TE.O i).wt) (fun j => (TE.L j).wt) (fun j => (TE.R j).wt)
    lp rt hsimple hdistinct
  simpa only [Fintype.card_fun, Fintype.card_coe, hd, Fintype.card_fin] using
    LBFiber.simpleFiber M h U V hI hQ hnz hz

theorem powerTwoTapeBound {K I : Type} [Field K] [Fintype I] {q k : ℕ}
    (hk : 1 ≤ k) (T : Tape K I q (fun i => (X i)^(2^k))) :
    Fintype.card I * k ≤ q := by
  have hn : 2 ≤ 2^k := calc
    2 = 2^1 := by decide
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have h := allFieldTapeBound hn T
  rw [← pow_mul] at h
  rw [Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end LBFinite



end Problem
