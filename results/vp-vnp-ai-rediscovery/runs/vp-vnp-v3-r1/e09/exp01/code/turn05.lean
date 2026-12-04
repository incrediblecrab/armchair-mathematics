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

theorem lbProdExpand {I F : Type} [DecidableEq I] [CommRing F]
    (s : Finset I) (a c b : I → F) :
    (∏ i ∈ s, (a i * c i + b i)) =
      ∑ t ∈ s.powerset, (∏ i ∈ t, a i) *
        ((∏ i ∈ t, c i) * ∏ i ∈ s \ t, b i) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib, mul_assoc]

theorem lbSepCard {P J F : Type} [Fintype P] [Fintype J] [Field F]
    (a : P → J → F) (b : J → P → F)
    (hoff : ∀ p q : P, p ≠ q → (∑ j, a p j * b j q) = 0)
    (hon : ∀ p : P, (∑ j, a p j * b j p) ≠ 0) :
    Fintype.card P ≤ Fintype.card J := by
  classical
  let L : Matrix P J F := Matrix.of a
  let R : Matrix J P F := Matrix.of fun j q => b j q / (∑ i, a q i * b i q)
  have he : L * R = 1 := by
    ext p q
    change (∑ j, a p j * (b j q / _)) = _
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    by_cases h : p = q
    · subst q
      simp [hon]
    · simp [hoff p q h, h]
  calc
    Fintype.card P = (1 : Matrix P P F).rank := by simp
    _ = (L * R).rank := by rw [he]
    _ ≤ L.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card J := Matrix.rank_le_card_width _

section LowerBound
variable {I L F : Type} [Fintype I] [Fintype L] [Field F]

def lbMat (u : I → F) (c : I → (I ⊕ L) → F)
    (b : Matrix (I ⊕ L) (I ⊕ L) F) : Matrix (I ⊕ L) (I ⊕ L) F :=
  Matrix.of fun j => Sum.elim (fun i => u i * c i j + b j (.inl i))
    (fun l => b j (.inr l))

noncomputable def lbCoef [DecidableEq I] [DecidableEq L] (c : I → (I ⊕ L) → F)
    (b : Matrix (I ⊕ L) (I ⊕ L) F) (t : Finset I) (σ : Equiv.Perm (I ⊕ L)) : F :=
  ((↑(Equiv.Perm.sign σ) : ℤ) : F) *
    (((∏ i ∈ t, c i (σ (.inl i))) *
      ∏ i ∈ Finset.univ \ t, b (σ (.inl i)) (.inl i)) *
      ∏ l : L, b (σ (.inr l)) (.inr l))

theorem lbDetExpand [DecidableEq I] [DecidableEq L] (u : I → F)
    (c : I → (I ⊕ L) → F) (b : Matrix (I ⊕ L) (I ⊕ L) F) :
    (lbMat u c b).det =
      ∑ t : Finset I, (∏ i ∈ t, u i) * ∑ σ, lbCoef c b t σ := by
  classical
  calc
    _ = ∑ σ : Equiv.Perm (I ⊕ L), ∑ t : Finset I,
          (∏ i ∈ t, u i) * lbCoef c b t σ := by
      rw [Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      rw [Fintype.prod_sum_type]
      simp only [lbMat, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
      rw [lbProdExpand Finset.univ]
      simp only [Finset.powerset_univ, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      unfold lbCoef
      ring
    _ = ∑ t : Finset I, ∑ σ : Equiv.Perm (I ⊕ L),
          (∏ i ∈ t, u i) * lbCoef c b t σ := Finset.sum_comm
    _ = _ := by simp_rw [Finset.mul_sum]

theorem lbGraphCard {Q : Type} [Fintype Q] (u : Q → I → F)
    (c : I → (I ⊕ L) → F) (b : Q → Matrix (I ⊕ L) (I ⊕ L) F)
    (hoff : ∀ p q, p ≠ q → ∃ v : (I ⊕ L) → F, v ≠ 0 ∧
      (lbMat (u p) c (b q)).transpose.mulVec v = 0)
    (hon : ∀ p (v : (I ⊕ L) → F),
      (lbMat (u p) c (b p)).transpose.mulVec v = 0 → v = 0) :
    Fintype.card Q ≤ 2 ^ Fintype.card I := by
  classical
  rw [← Fintype.card_finset]
  apply lbSepCard (fun p t => ∏ i ∈ t, u p i) (fun t q => ∑ σ, lbCoef c (b q) t σ)
  · intro p q hpq
    rw [← lbDetExpand, ← Matrix.det_transpose]
    exact Matrix.exists_mulVec_eq_zero_iff.mp (hoff p q hpq)
  · intro p
    rw [← lbDetExpand, ← Matrix.det_transpose]
    intro hz
    obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    exact hv (hon p v he)

structure lbAff (J K : Type) where
  const : K
  lin : J → K

def lbAff.dir {J : Type} [Fintype J] (a : lbAff J F) (v : J → F) : F :=
  ∑ j, a.lin j * v j

def lbAff.val {J : Type} [Fintype J] (a : lbAff J F) (v : J → F) : F :=
  a.const + a.dir v

theorem lbAff.dir_sub {J : Type} [Fintype J] (a : lbAff J F) (p q : J → F) :
    a.dir (fun j => p j - q j) = a.val p - a.val q := by
  simp only [lbAff.dir, lbAff.val, mul_sub, Finset.sum_sub_distrib]
  ring

variable (a b d : I → lbAff (I ⊕ L) F) (h : L → lbAff (I ⊕ L) F)

def lbRest (q : (I ⊕ L) → F) : Matrix (I ⊕ L) (I ⊕ L) F :=
  Matrix.of fun j => Sum.elim (fun i => (b i).val q * (a i).lin j - (d i).lin j)
    (fun l => (h l).lin j)

def lbJac (p q : (I ⊕ L) → F) : Matrix (I ⊕ L) (I ⊕ L) F :=
  (lbMat (fun i => (a i).val p) (fun i => (b i).lin) (lbRest a b d h q)).transpose

theorem lbJac_prod (p q v : (I ⊕ L) → F) (i : I) :
    (lbJac a b d h p q).mulVec v (.inl i) =
      (a i).val p * (b i).dir v + ((b i).val q * (a i).dir v - (d i).dir v) := by
  change (∑ j, ((a i).val p * (b i).lin j + ((b i).val q * (a i).lin j -
    (d i).lin j)) * v j) = _
  simp only [lbAff.dir, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem lbJac_lin (p q v : (I ⊕ L) → F) (l : L) :
    (lbJac a b d h p q).mulVec v (.inr l) = (h l).dir v := rfl

-- With m affine-product equations and any number of affine equations,
-- a square system has at most 2^m distinct nonsingular solutions.
theorem lbSimpleFiberBound {Q : Type} [Fintype Q] (w : Q → (I ⊕ L) → F)
    (hw : Function.Injective w)
    (hprod : ∀ p i, (d i).val (w p) = (a i).val (w p) * (b i).val (w p))
    (hlin : ∀ p l, (h l).val (w p) = 0)
    (hsimple : ∀ p v, (∀ i, (a i).val (w p) * (b i).dir v +
        ((b i).val (w p) * (a i).dir v - (d i).dir v) = 0) →
      (∀ l, (h l).dir v = 0) → v = 0) :
    Fintype.card Q ≤ 2 ^ Fintype.card I := by
  classical
  apply lbGraphCard (fun p i => (a i).val (w p)) (fun i => (b i).lin)
    (fun q => lbRest a b d h (w q))
  · intro p q hpq
    refine ⟨fun j => w p j - w q j, ?_, ?_⟩
    · intro he
      exact hpq (hw (funext fun j => sub_eq_zero.mp (congrFun he j)))
    · change (lbJac a b d h (w p) (w q)).mulVec (fun j => w p j - w q j) = 0
      funext j
      cases j with
      | inl i =>
        simp only [lbJac_prod, lbAff.dir_sub, hprod, Pi.zero_apply]
        ring
      | inr l =>
        simp [lbJac_lin, lbAff.dir_sub, hlin]
  · intro p v hv
    change (lbJac a b d h (w p) (w p)).mulVec v = 0 at hv
    apply hsimple p v
    · intro i
      simpa only [lbJac_prod, Pi.zero_apply] using congrFun hv (.inl i)
    · intro l
      simpa only [lbJac_lin, Pi.zero_apply] using congrFun hv (.inr l)

end LowerBound



end Problem
