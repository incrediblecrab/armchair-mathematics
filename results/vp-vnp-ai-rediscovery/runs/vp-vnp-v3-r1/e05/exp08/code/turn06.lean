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

namespace DescBuild

variable {F E V : Type} [Field F] [Field E] [Algebra F E]
local notation "A" => MvPolynomial V F

def Have (l : ℕ → A) (m : ℕ) : Set A := {p | ∃ i < m, l i = p}

inductive Ready (S : Set A) : A → Prop where
  | var (v : V) : Ready S (X v)
  | scalar (a : F) : Ready S (C a)
  | add {p q : A} : p ∈ S → q ∈ S → Ready S (p + q)
  | mul {p q : A} : p ∈ S → q ∈ S → Ready S (p * q)

def Good (l : ℕ → A) (m : ℕ) : Prop := ∀ i < m, Ready (Have l i) (l i)

theorem ready_mono {S T : Set A} (h : S ⊆ T) {p : A}
    (hp : Ready S p) : Ready T p := by
  cases hp with
  | var v => exact .var v
  | scalar a => exact .scalar a
  | add h₁ h₂ => exact .add (h h₁) (h h₂)
  | mul h₁ h₂ => exact .mul (h h₁) (h h₂)

theorem ready_iff {l : ℕ → A} {k : ℕ} {p : A} :
    Ready (Have l k) p ↔
      (∃ v : V, p = X v) ∨ (∃ a : F, p = C a) ∨
      (∃ i < k, ∃ j < k, p = l i + l j) ∨
      (∃ i < k, ∃ j < k, p = l i * l j) := by
  constructor
  · intro h
    cases h with
    | var v => exact Or.inl ⟨v, rfl⟩
    | scalar a => exact Or.inr (Or.inl ⟨a, rfl⟩)
    | add hp hq =>
      obtain ⟨i, hi, ei⟩ := hp
      obtain ⟨j, hj, ej⟩ := hq
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, (congrArg₂ (· + ·) ei ej).symm⟩))
    | mul hp hq =>
      obtain ⟨i, hi, ei⟩ := hp
      obtain ⟨j, hj, ej⟩ := hq
      exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, (congrArg₂ (· * ·) ei ej).symm⟩))
  · rintro (⟨v, rfl⟩ | ⟨a, rfl⟩ | ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact .var v
    · exact .scalar a
    · exact .add ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    · exact .mul ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩

def extend (l : ℕ → A) (m : ℕ) (p : A) (i : ℕ) : A :=
  if i < m then l i else p

theorem have_extend (l : ℕ → A) (m : ℕ) (p : A) {i : ℕ} (hi : i ≤ m) :
    Have l i ⊆ Have (extend l m p) i := by
  rintro q ⟨j, hj, ej⟩
  exact ⟨j, hj, by simpa only [extend, if_pos (hj.trans_le hi)] using ej⟩

def Make (S T : Set A) (b : ℕ) : Prop :=
  ∀ (l : ℕ → A) (m : ℕ), Good l m → S ⊆ Have l m →
    ∃ (L : ℕ → A) (M : ℕ), M ≤ m + b ∧ Good L M ∧
      Have l m ⊆ Have L M ∧ T ⊆ Have L M

theorem make_known {S T : Set A} (h : T ⊆ S) : Make S T 0 := by
  intro l m hl hs
  exact ⟨l, m, by omega, hl, fun _ hx => hx, h.trans hs⟩

theorem make_mono {S S' T T' : Set A} {b b' : ℕ} (h : Make S T b)
    (hs : S ⊆ S') (ht : T' ⊆ T) (hb : b ≤ b') : Make S' T' b' := by
  intro l m hl hS
  obtain ⟨L, M, hM, hL, hold, hnew⟩ := h l m hl (hs.trans hS)
  exact ⟨L, M, by omega, hL, hold, ht.trans hnew⟩

theorem grow {S T : Set A} {b c : ℕ} (h : Make S T b) (hb : b ≤ c) :
    Make S T c := make_mono h (fun _ hx => hx) (fun _ hx => hx) hb

theorem make_then {S T U : Set A} {b c : ℕ}
    (h : Make S T b) (g : Make T U c) : Make S U (b + c) := by
  intro l m hl hs
  obtain ⟨L, M, hM, hL, h₁, ht⟩ := h l m hl hs
  obtain ⟨L', M', hM', hL', h₂, hu⟩ := g L M hL ht
  exact ⟨L', M', by omega, hL', h₁.trans h₂, hu⟩

theorem make_join {S T U : Set A} {b c : ℕ}
    (h : Make S T b) (g : Make S U c) : Make S (T ∪ U) (b + c) := by
  intro l m hl hs
  obtain ⟨L, M, hM, hL, h₁, ht⟩ := h l m hl hs
  obtain ⟨L', M', hM', hL', h₂, hu⟩ := g L M hL (hs.trans h₁)
  exact ⟨L', M', by omega, hL', h₁.trans h₂, Set.union_subset (ht.trans h₂) hu⟩

theorem make_gate {S : Set A} {p : A} (hp : Ready S p) : Make S {p} 1 := by
  intro l m hl hs
  let L := extend l m p
  have hm : L m = p := by simp [L, extend]
  have hkeep : Have l m ⊆ Have L m := have_extend l m p le_rfl
  refine ⟨L, m + 1, le_rfl, ?_, ?_, ?_⟩
  · intro i hi
    by_cases him : i < m
    · have he : L i = l i := if_pos him
      rw [he]
      exact ready_mono (have_extend l m p him.le) (hl i him)
    · obtain rfl : i = m := by omega
      rw [hm]
      exact ready_mono (hs.trans hkeep) hp
  · intro q hq
    obtain ⟨j, hj, ej⟩ := hkeep hq
    exact ⟨j, by omega, ej⟩
  · rintro q hq
    have eqp : q = p := Set.mem_singleton_iff.mp hq
    exact ⟨m, by omega, hm.trans eqp.symm⟩

theorem finish {p : A} {b : ℕ} (h : Make ∅ {p} b) : Computes p b := by
  obtain ⟨l, m, hmb, hl, _, hp⟩ :=
    h (fun _ => 0) 0 (by intro i hi; omega) (Set.empty_subset _)
  obtain ⟨i, hi, ei⟩ := hp (Set.mem_singleton p)
  let L := extend l m (C 0)
  refine ⟨L, ?_, i, by omega, ?_⟩
  · intro j _
    apply ready_iff.mp
    by_cases hj : j < m
    · have he : L j = l j := if_pos hj
      rw [he]
      exact ready_mono (have_extend l m (C 0) hj.le) (hl j hj)
    · have he : L j = C 0 := if_neg hj
      rw [he]
      exact .scalar 0
  · simpa only [L, extend, if_pos hi] using ei

def vals {ι : Type} (I : Finset ι) (f : ι → A) : Set A :=
  {p | ∃ x ∈ I, f x = p}

theorem make_batch {ι : Type} (I : Finset ι) (f : ι → A) {S : Set A} {b : ℕ}
    (h : ∀ x ∈ I, Make S {f x} b) : Make S (vals I f) (I.card * b) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa [vals] using (make_known (Set.empty_subset S))
  | insert x I hx ih =>
    have H := make_join (h x (Finset.mem_insert_self _ _))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))
    apply make_mono H (fun _ hq => hq) _ (by
      rw [Finset.card_insert_of_notMem hx, Nat.add_mul, Nat.one_mul]; omega)
    rintro p ⟨y, hy, rfl⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hy, rfl⟩

theorem make_sum {ι : Type} (I : Finset ι) (f : ι → A) {S : Set A} {b : ℕ}
    (h : ∀ x ∈ I, Make S {f x} b) :
    Make S {∑ x ∈ I, f x} (1 + I.card * (b+1)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (make_gate (S := S) (Ready.scalar (0 : F)))
  | insert x I hx ih =>
    have H := make_join (h x (Finset.mem_insert_self _ _))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))
    rw [Finset.sum_insert hx]
    apply grow (make_then H (make_gate (.add (Or.inl rfl) (Or.inr rfl))))
    rw [Finset.card_insert_of_notMem hx, Nat.add_mul]
    omega

def rect (d B : ℕ) := Finset.range (d+1) ×ˢ Finset.range (B+1)

def hist (u : ℕ → ℕ → ℕ → A) (m d B : ℕ) : Set A :=
  {p | ∃ i < m, ∃ k ≤ d, ∃ t ≤ B, u i k t = p}

theorem build_rows (u : ℕ → ℕ → ℕ → A) (s d B b : ℕ)
    (H : ∀ i < s, ∀ k ≤ d, ∀ t ≤ B, Make (hist u i d B) {u i k t} b) :
    Make ∅ (hist u s d B) (s * ((d+1)*(B+1)*b)) := by
  induction s with
  | zero =>
    simp only [Nat.zero_mul]
    apply make_known
    rintro p ⟨i, hi, _⟩
    omega
  | succ s ih =>
    have h₀ := ih fun i hi => H i (by omega)
    have h₁ := make_batch (rect d B) (fun kt => u s kt.1 kt.2)
      (S := hist u s d B) (b := b) (by
        intro kt hkt
        obtain ⟨hk, ht⟩ := Finset.mem_product.mp hkt
        exact H s (by omega) _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _
          (Nat.le_of_lt_succ (Finset.mem_range.mp ht)))
    have keep : Make (hist u s d B) (hist u s d B) 0 := make_known (fun _ hq => hq)
    have h₂ := make_then h₀ (make_join keep h₁)
    apply make_mono h₂ (fun _ hq => hq) _ (by simp [rect, Nat.succ_mul])
    rintro p ⟨i, hi, k, hk, t, ht, rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact Or.inl ⟨i, hi, k, hk, t, ht, rfl⟩
    · exact Or.inr ⟨(k,t), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩

noncomputable def scale {K : Type} [Field K] :
    MvPolynomial V K →ₐ[K] Polynomial (MvPolynomial V K) :=
  aeval (fun v => Polynomial.C (X v : MvPolynomial V K) * Polynomial.X)

theorem scale_C {K : Type} [Field K] (a : K) :
    scale (C a : MvPolynomial V K) = Polynomial.C (C a) := by
  simp [scale, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

theorem scale_X {K : Type} [Field K] (v : V) :
    scale (X v : MvPolynomial V K) = Polynomial.C (X v) * Polynomial.X := by
  simp [scale]

theorem scale_zero {K : Type} [Field K] (p : MvPolynomial V K) :
    (scale p).coeff 0 = C (constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v _ => simp [scale_X]

theorem scale_one {K : Type} [Field K] (p : MvPolynomial V K) :
    (scale p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp, scale_X]

inductive Gate (V : Type) (i : ℕ) where
  | var (v : V)
  | scalar
  | plus (j h : Fin i)
  | times (j h : Fin i)

def Valid (l : ℕ → MvPolynomial V E) (i : ℕ) : Gate V i → Prop
  | .var v => l i = X v
  | .scalar => ∃ c : E, l i = C c
  | .plus j h => l i = l j + l h
  | .times j h => l i = l j * l h

theorem choose_gates {l : ℕ → MvPolynomial V E} {s : ℕ}
    (hl : ∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : E, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) :
    ∃ G : ∀ i, Gate V i, ∀ i < s, Valid l i (G i) := by
  classical
  have H (i : ℕ) : ∃ g : Gate V i, i < s → Valid l i g := by
    by_cases hi : i < s
    · rcases hl i hi with ⟨v,h⟩ | ⟨c,h⟩ | ⟨j,hj,k,hk,h⟩ | ⟨j,hj,k,hk,h⟩
      · exact ⟨.var v, fun _ => h⟩
      · exact ⟨.scalar, fun _ => ⟨c,h⟩⟩
      · exact ⟨.plus ⟨j,hj⟩ ⟨k,hk⟩, fun _ => h⟩
      · exact ⟨.times ⟨j,hj⟩ ⟨k,hk⟩, fun _ => h⟩
    · exact ⟨.scalar, fun h => (hi h).elim⟩
  exact ⟨fun i => (H i).choose, fun i => (H i).choose_spec⟩

noncomputable def affine (a b : F) : Polynomial A :=
  Polynomial.C (C a) + Polynomial.C (C b) * Polynomial.X

noncomputable def next {i : ℕ} (a b : F) (g : Gate V i)
    (u : Fin i → ℕ → Polynomial A) : ℕ → Polynomial A
  | 0 => affine a b
  | n+1 =>
    match g with
    | .var v => if n = 0 then Polynomial.C (X v) else 0
    | .scalar => 0
    | .plus j h => u j (n+1) + u h (n+1)
    | .times j h => ∑ z ∈ Finset.range (n+2), u j z * u h (n+1-z)

theorem coeff_product {R : Type} [CommSemiring R] (p q : Polynomial R) (n : ℕ) :
    (p*q).coeff n = ∑ z ∈ Finset.range (n+1), p.coeff z * q.coeff (n-z) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun z y => p.coeff z * q.coeff y) n

theorem coeff_sum' {ι R : Type} [CommSemiring R] (I : Finset ι) (u : ι → Polynomial R)
    (t : ℕ) : (∑ x ∈ I, u x).coeff t = ∑ x ∈ I, (u x).coeff t := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

def cellCost (d B : ℕ) := 1 + (d+1)*(2+(B+1)*2)

theorem next_cell {i : ℕ} (a b : F) (g : Gate V i)
    (u : Fin i → ℕ → Polynomial A) (S : Set A) (d B k t : ℕ) (hk : k ≤ d) (ht : t ≤ B)
    (hu : ∀ j k, k ≤ d → ∀ t, t ≤ B → (u j k).coeff t ∈ S) :
    Make S {(next a b g u k).coeff t} (cellCost d B) := by
  have cheap {p : A} (hp : Ready S p) : Make S {p} (cellCost d B) :=
    grow (make_gate hp) (by unfold cellCost; omega)
  cases k with
  | zero =>
    apply cheap
    cases t with
    | zero => simpa [next, affine] using (Ready.scalar (S := S) a)
    | succ t =>
      cases t with
      | zero => simpa [next, affine] using (Ready.scalar (S := S) b)
      | succ t => simpa [next, affine, Polynomial.coeff_C] using (Ready.scalar (S := S) (0:F))
  | succ n =>
    cases g with
    | var v =>
      apply cheap
      cases n <;> cases t <;> simp [next, Polynomial.coeff_C] <;>
        first | exact .var v | simpa using (Ready.scalar (S := S) (0:F))
    | scalar =>
      apply cheap
      simpa [next] using (Ready.scalar (S := S) (0:F))
    | plus j h =>
      apply cheap
      simpa [next] using (Ready.add (hu j _ hk _ ht) (hu h _ hk _ ht))
    | times j h =>
      simp only [next, coeff_sum', coeff_product]
      apply grow (make_sum _ _ (b := 1+(t+1)*2) ?_) ?_
      · intro z hz
        have hz' := Finset.mem_range.mp hz
        apply grow (make_sum _ _ (b := 1) ?_) (by simp)
        intro y hy
        have hy' := Finset.mem_range.mp hy
        exact make_gate (.mul (hu j z (by omega) y (by omega))
          (hu h _ (by omega) _ (by omega)))
      · simp only [Finset.card_range, cellCost]
        apply Nat.add_le_add_left
        apply Nat.mul_le_mul <;> omega

noncomputable def liftRows (a b : ℕ → F) (G : ∀ i, Gate V i)
    (i : ℕ) : ℕ → Polynomial A :=
  next (a i) (b i) (G i) (fun j => liftRows a b G j.val)
termination_by i
decreasing_by exact j.isLt

noncomputable def spec (α : E) : Polynomial A →+* MvPolynomial V E :=
  Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap F E)) (C α)

theorem spec_affine (α : E) (a b : F) :
    spec (V := V) α (affine a b) = C (algebraMap F E a + algebraMap F E b * α) := by
  simp [spec, affine, Polynomial.eval₂_add, Polynomial.eval₂_mul]

theorem liftRows_correct (α : E) (a b : ℕ → F) (G : ∀ i, Gate V i)
    (l : ℕ → MvPolynomial V E) (s : ℕ)
    (hv : ∀ i < s, Valid l i (G i))
    (hc : ∀ i < s, constantCoeff (l i) = algebraMap F E (a i) + algebraMap F E (b i) * α)
    (i : ℕ) (hi : i < s) (k : ℕ) :
    spec α (liftRows a b G i k) = (scale (l i)).coeff k := by
  induction i using Nat.strong_induction_on generalizing k with
  | ind i ih =>
    rw [liftRows]
    cases k with
    | zero => rw [next, spec_affine, scale_zero, hc i hi]
    | succ n =>
      have hg := hv i hi
      cases he : G i with
      | var v =>
        rw [he] at hg
        change l i = X v at hg
        rw [hg, scale_X]
        cases n <;> simp [next, spec, Polynomial.coeff_mul_X, Polynomial.coeff_C]
      | scalar =>
        rw [he] at hg
        obtain ⟨c, hc'⟩ := hg
        rw [hc', scale_C]
        simp [next]
      | plus j h =>
        rw [he] at hg
        change l i = l j + l h at hg
        simp [next, hg, ih j j.isLt (j.isLt.trans hi), ih h h.isLt (h.isLt.trans hi)]
      | times j h =>
        rw [he] at hg
        change l i = l j * l h at hg
        simp [next, hg, coeff_product, ih j j.isLt (j.isLt.trans hi),
          ih h h.isLt (h.isLt.trans hi)]

theorem degree_sum {ι : Type} (t : Finset ι) (f : ι → Polynomial A) (D : ℕ)
    (h : ∀ x ∈ t, (f x).natDegree ≤ D) : (∑ x ∈ t, f x).natDegree ≤ D := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (h x (Finset.mem_insert_self _ _))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy)))

theorem affine_degree (a b : F) : (affine (V := V) a b).natDegree ≤ 1 := by
  unfold affine
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · simp
  · exact Polynomial.natDegree_mul_le.trans (by simp)

theorem liftRows_degree (a b : ℕ → F) (G : ∀ i, Gate V i) (i k : ℕ) :
    (liftRows a b G i k).natDegree ≤ (i+1)*k+1 := by
  induction i using Nat.strong_induction_on generalizing k with
  | ind i ih =>
    rw [liftRows]
    cases k with
    | zero => simpa [next] using affine_degree (V := V) (a i) (b i)
    | succ n =>
      have hp (j : Fin i) (k : ℕ) :
          (liftRows a b G j k).natDegree ≤ i*k+1 :=
        (ih j j.isLt k).trans (Nat.add_le_add_right (Nat.mul_le_mul_right k j.isLt) 1)
      cases he : G i with
      | var v => cases n <;> simp [next]
      | scalar => simp [next]
      | plus j h =>
        simp only [next]
        apply (Polynomial.natDegree_add_le _ _).trans
        exact (max_le (hp j _) (hp h _)).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ i)) 1)
      | times j h =>
        simp only [next]
        apply degree_sum
        intro z hz
        have hle := Finset.mem_range.mp hz
        apply Polynomial.natDegree_mul_le.trans
        apply (Nat.add_le_add (hp j _) (hp h _)).trans
        calc
          _ = i * (z + (n+1-z)) + 2 := by ring
          _ ≤ (i+1)*(n+1)+1 := by rw [show z+(n+1-z) = n+1 by omega]; nlinarith

theorem scale_monomial_degree {K : Type} [Field K] (d : V →₀ ℕ) (c : K) :
    (scale (monomial d c)).natDegree ≤ d.sum (fun _ n => n) := by
  rw [scale, aeval_monomial, Polynomial.algebraMap_apply]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, Nat.zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro v _
  apply Polynomial.natDegree_pow_le.trans
  calc
    _ ≤ d v * (0+1) := Nat.mul_le_mul_left _ (Polynomial.natDegree_mul_le.trans (by simp))
    _ = _ := by simp

theorem scale_image_degree (f : A) :
    (scale (MvPolynomial.map (algebraMap F E) f)).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, MvPolynomial.map_monomial]
  apply degree_sum
  intro z hz
  exact (scale_monomial_degree _ _).trans (le_totalDegree hz)

theorem expand' {R : Type} [CommSemiring R] (p : Polynomial R) (B : ℕ) (hp : p.natDegree ≤ B) :
    p = ∑ t ∈ Finset.range (B+1), Polynomial.C (p.coeff t) * Polynomial.X^t := by
  classical
  ext t
  rw [coeff_sum']
  by_cases ht : t ∈ Finset.range (B+1)
  · rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp [ht]
  · have hlt : p.natDegree < t := by
      simp only [Finset.mem_range] at ht
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ t := fun e => ht (e ▸ hj)
    simp [Ne.symm hne]

theorem eval_padded {R : Type} [CommSemiring R] (p : Polynomial R) (B : ℕ) (hp : p.natDegree ≤ B) :
    p.eval 1 = ∑ t ∈ Finset.range (B+1), p.coeff t := by
  have h := congrArg (Polynomial.evalRingHom (1:R)) (expand' p B hp)
  simp only [map_sum, map_mul, map_pow] at h
  change p.eval 1 = ∑ t ∈ Finset.range (B+1),
    (Polynomial.C (p.coeff t)).eval 1 * (Polynomial.X : Polynomial R).eval 1 ^ t at h
  simpa using h

theorem spec_padded (α : E) (p : Polynomial A) (B : ℕ) (hp : p.natDegree ≤ B) :
    spec α p = ∑ t ∈ Finset.range (B+1), C (α^t) *
      MvPolynomial.map (algebraMap F E) (p.coeff t) := by
  have h := congrArg (spec (F := F) (V := V) α) (expand' p B hp)
  simp only [map_sum, map_mul, map_pow] at h
  simpa [spec, mul_comm] using h

theorem retract_exists : ∃ φ : E →ₗ[F] F, φ 1 = 1 := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F E)
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective F E))
  exact ⟨φ, by simpa using LinearMap.congr_fun hφ 1⟩

theorem reconstruct {ι : Type} (I : Finset ι) (w : ι → E)
    (q : ι → A) (f : A) (φ : E →ₗ[F] F) (hφ : φ 1 = 1)
    (he : MvPolynomial.map (algebraMap F E) f =
      ∑ i ∈ I, C (w i) * MvPolynomial.map (algebraMap F E) (q i)) :
    f = ∑ i ∈ I, C (φ (w i)) * q i := by
  classical
  ext d
  have h := congrArg (fun p : MvPolynomial V E => φ (p.coeff d)) he
  have hr (a : F) (b : E) : φ (b * algebraMap F E a) = a * φ b := by
    rw [mul_comm, ← Algebra.smul_def, φ.map_smul]
    rfl
  have h1 (a : F) : φ (algebraMap F E a) = a := by simpa [hφ] using hr a 1
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    h1, map_sum, hr] at h ⊢
  simpa only [mul_comm] using h

theorem output_formula (α : E) (a b : ℕ → F) (G : ∀ i, Gate V i)
    (l : ℕ → MvPolynomial V E) (s : ℕ)
    (hv : ∀ i < s, Valid l i (G i))
    (hc : ∀ i < s, constantCoeff (l i) = algebraMap F E (a i) + algebraMap F E (b i) * α)
    (o : ℕ) (ho : o < s) (f : A) (hout : l o = MvPolynomial.map (algebraMap F E) f)
    (d B : ℕ) (hd : f.totalDegree ≤ d) (hB : s*d+1 ≤ B) :
    ∃ φ : E →ₗ[F] F, f = ∑ kt ∈ rect d B,
      C (φ (α ^ kt.2)) * ((liftRows a b G o kt.1).coeff kt.2) := by
  obtain ⟨φ,hφ⟩ := retract_exists (E := E) (F := F)
  refine ⟨φ, reconstruct (rect d B) (fun kt => α^kt.2)
    (fun kt => (liftRows a b G o kt.1).coeff kt.2) f φ hφ ?_⟩
  rw [rect, Finset.sum_product]
  calc
    _ = (scale (l o)).eval 1 := by rw [scale_one, hout]
    _ = _ := eval_padded _ d (by rw [hout]; exact (scale_image_degree f).trans hd)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← liftRows_correct α a b G l s hv hc o ho k]
      apply spec_padded
      exact (liftRows_degree _ _ _ _ _).trans ((Nat.add_le_add_right
        (Nat.mul_le_mul ho (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) 1).trans hB)

theorem make_weight {S : Set A} {p : A} (c : F) (hp : p ∈ S) : Make S {C c * p} 2 := by
  have hc : Make S {C c} 1 := make_gate (.scalar c)
  have h : Make S {p} 0 := make_known (by
    rintro q hq
    exact (Set.mem_singleton_iff.mp hq).symm ▸ hp)
  exact make_then (make_join hc h) (make_gate (.mul (Or.inl rfl) (Or.inr rfl)))

def descentBudget (s d : ℕ) :=
  let B := s*d+1
  let N := (d+1)*(B+1)
  s*(N*cellCost d B) + (1+N*3)

theorem computes_descend_lowSpan (α : E) (f : A) (s d : ℕ) (hd : f.totalDegree ≤ d)
    (l : ℕ → MvPolynomial V E)
    (hl : ∀ k < s, (∃ v : V, l k = X v) ∨ (∃ c : E, l k = C c) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j))
    (hout : ∃ o < s, l o = MvPolynomial.map (algebraMap F E) f)
    (hspan : ∀ i < s, ∃ a b : F,
      constantCoeff (l i) = algebraMap F E a + algebraMap F E b * α) :
    Computes f (descentBudget s d) := by
  classical
  obtain ⟨G, hv⟩ := choose_gates hl
  obtain ⟨o, ho, hout⟩ := hout
  have rep (i : ℕ) : ∃ a b : F, i < s →
      constantCoeff (l i) = algebraMap F E a + algebraMap F E b * α := by
    by_cases hi : i < s
    · obtain ⟨a,b,h⟩ := hspan i hi
      exact ⟨a,b,fun _ => h⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose a b hc using rep
  let B := s*d+1
  let u := fun i k t => (liftRows a b G i k).coeff t
  obtain ⟨φ, hf⟩ := output_formula α a b G l s hv hc o ho f hout d B hd le_rfl
  have rows := build_rows u s d B (cellCost d B) (by
    intro i hi k hk t ht
    have he : u i k t =
        (next (a i) (b i) (G i) (fun j => liftRows a b G j.val) k).coeff t := by
      change (liftRows a b G i k).coeff t = _
      rw [liftRows]
    rw [he]
    exact next_cell _ _ _ _ _ _ _ _ _ hk ht
      (fun j k' hk' t' ht' => ⟨j.val, j.isLt, k', hk', t', ht', rfl⟩))
  have finalSum := make_sum (rect d B) (fun kt => C (φ (α^kt.2)) * u o kt.1 kt.2)
    (S := hist u s d B) (b := 2) (by
      intro kt hkt
      obtain ⟨hk,ht⟩ := Finset.mem_product.mp hkt
      exact make_weight _ ⟨o, ho, kt.1, Nat.le_of_lt_succ (Finset.mem_range.mp hk),
        kt.2, Nat.le_of_lt_succ (Finset.mem_range.mp ht), rfl⟩)
  apply finish
  rw [hf]
  simpa only [rect, Finset.card_product, Finset.card_range, descentBudget] using
    make_then rows finalSum

end DescBuild



end Problem
