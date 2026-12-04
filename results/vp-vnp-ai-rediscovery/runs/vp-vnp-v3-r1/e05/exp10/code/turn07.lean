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

namespace CarryMatrix

noncomputable section

def expansion {d : ℕ} {B A : Type} [Monoid B] [AddCommMonoid A] :
    List (Fin (d + 1) → B) → (ℕ → B → A) → A
  | [], h => h 0 1
  | f :: fs, h => ∑ c : Fin (d + 1),
      expansion fs (fun n b => h (c.val + 2 * n) (f c * b))

theorem map_expansion {d : ℕ} {B A D : Type} [Monoid B] [AddCommMonoid A]
    [AddCommMonoid D] (g : A →+ D) (fs : List (Fin (d + 1) → B))
    (h : ℕ → B → A) :
    g (expansion fs h) = expansion fs (fun n b => g (h n b)) := by
  induction fs generalizing h with
  | nil => rfl
  | cons f fs ih => simp only [expansion, map_sum, ih]

def kernel {B : Type} [Semiring B] (d m n : ℕ) (x : B) :
    Matrix (Fin d) (Fin d) B := fun i j =>
  if i.val + 1 + n = 2 ^ m * (j.val + 1) then x else 0

theorem kernel_empty {B : Type} [Semiring B] (d : ℕ) :
    kernel d 0 0 (1 : B) = 1 := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [kernel]
  · have hn : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    simp [kernel, h, hn]

theorem contract {B : Type} [Semiring B] (d m c n : ℕ) (hc : c ≤ d) (x y : B) :
    kernel d 1 c x * kernel d m n y = kernel d (m + 1) (c + 2 * n) (x * y) := by
  classical
  funext i j
  rw [Matrix.mul_apply]
  simp only [kernel, pow_one]
  have hp : 2 ^ (m + 1) * (j.val + 1) = 2 * (2 ^ m * (j.val + 1)) := by
    rw [pow_succ', Nat.mul_assoc]
  by_cases h : i.val + 1 + (c + 2 * n) = 2 ^ (m + 1) * (j.val + 1)
  · have ht := h
    rw [hp] at ht
    have hi := i.isLt
    have hpos : 0 < (i.val + 1 + c) / 2 := by omega
    let k : Fin d := ⟨(i.val + 1 + c) / 2 - 1, by omega⟩
    have h₁ : i.val + 1 + c = 2 * (k.val + 1) := by dsimp [k]; omega
    have h₂ : k.val + 1 + n = 2 ^ m * (j.val + 1) := by dsimp [k]; omega
    rw [Finset.sum_eq_single k]
    · simp [h, h₁, h₂]
    · intro l _ hl
      have hh : i.val + 1 + c ≠ 2 * (l.val + 1) := by
        intro he
        exact hl (Fin.ext (by omega))
      simp [hh]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h₁ : i.val + 1 + c = 2 * (k.val + 1)
    · have h₂ : k.val + 1 + n ≠ 2 ^ m * (j.val + 1) := by
        intro he
        apply h
        rw [hp]
        omega
      simp [h₂]
    · simp [h₁]

def factor {B : Type} [Semiring B] {d : ℕ} (f : Fin (d + 1) → B) :
    Matrix (Fin d) (Fin d) B :=
  ∑ c : Fin (d + 1), kernel d 1 c.val (f c)

theorem factor_entry {B : Type} [Semiring B] {d : ℕ} (f : Fin (d + 1) → B)
    (i j : Fin d) :
    factor f i j = 0 ∨ ∃ c : Fin (d + 1), factor f i j = f c := by
  classical
  have he : factor f i j =
      ∑ c : Fin (d + 1), if i.val + 1 + c.val = 2 * (j.val + 1) then f c else 0 := by
    simp [factor, Matrix.sum_apply, kernel]
  rw [he]
  by_cases h : ∃ c : Fin (d + 1), i.val + 1 + c.val = 2 * (j.val + 1)
  · obtain ⟨c, hc⟩ := h
    right
    refine ⟨c, ?_⟩
    rw [Finset.sum_eq_single c]
    · simp [hc]
    · intro b _ hbc
      have hb : i.val + 1 + b.val ≠ 2 * (j.val + 1) := by
        intro hb
        exact hbc (Fin.ext (by omega))
      simp [hb]
    · simp
  · left
    exact Finset.sum_eq_zero fun c _ => if_neg (fun hc => h ⟨c, hc⟩)

theorem transfer {B : Type} [Semiring B] {d : ℕ} (fs : List (Fin (d + 1) → B)) :
    (fs.map factor).prod = expansion fs (kernel d fs.length) := by
  induction fs with
  | nil => exact (kernel_empty d).symm
  | cons f fs ih =>
    rw [List.map_cons, List.prod_cons, ih, factor, Finset.sum_mul]
    change (∑ c : Fin (d + 1), kernel d 1 c.val (f c) * expansion fs (kernel d fs.length)) =
      ∑ c : Fin (d + 1), expansion fs
        (fun n b => kernel d (fs.length + 1) (c.val + 2 * n) (f c * b))
    apply Finset.sum_congr rfl
    intro c _
    let t := kernel d 1 c.val (f c)
    let L : Matrix (Fin d) (Fin d) B →+ Matrix (Fin d) (Fin d) B :=
      { toFun := fun z => t * z, map_zero' := mul_zero _, map_add' := mul_add t }
    change L (expansion fs (kernel d fs.length)) = _
    rw [map_expansion]
    exact congrArg (expansion fs) (funext fun n => funext fun b =>
      contract d fs.length c.val n (by omega) (f c) b)

def packed {B : Type} [Semiring B] {d : ℕ} :
    ℕ → List (Fin (d + 1) → B) → Polynomial B
  | _, [] => 1
  | s, f :: fs =>
    (∑ c : Fin (d + 1), Polynomial.monomial (s * c.val) (f c)) * packed (s * 2) fs

theorem packed_eq {B : Type} [Semiring B] {d : ℕ} (s : ℕ)
    (fs : List (Fin (d + 1) → B)) :
    packed s fs = expansion fs (fun n b => Polynomial.monomial (s * n) b) := by
  induction fs generalizing s with
  | nil => simp only [packed, expansion, Nat.mul_zero]; rfl
  | cons f fs ih =>
    rw [packed, ih, Finset.sum_mul, expansion]
    apply Finset.sum_congr rfl
    intro c _
    let t := Polynomial.monomial (s * c.val) (f c)
    let L : Polynomial B →+ Polynomial B :=
      { toFun := fun p => t * p, map_zero' := mul_zero _, map_add' := mul_add t }
    change L (expansion fs _) = _
    rw [map_expansion]
    apply congrArg (expansion fs)
    funext n b
    change Polynomial.monomial (s * c.val) (f c) * Polynomial.monomial (s * 2 * n) b =
      Polynomial.monomial (s * (c.val + 2 * n)) (f c * b)
    simp only [Polynomial.monomial_mul_monomial, Nat.mul_add, Nat.mul_assoc]

def diagSum {B : Type} [Semiring B] (d : ℕ) : Matrix (Fin d) (Fin d) B →+ B where
  toFun M := ∑ i, M i i
  map_zero' := by simp
  map_add' M N := by simp [Finset.sum_add_distrib]

def extract {B : Type} [Semiring B] (d r : ℕ) : Polynomial B →+ B where
  toFun p := ∑ i : Fin d, p.coeff ((2 ^ r - 1) * (i.val + 1))
  map_zero' := by simp
  map_add' p q := by simp [Finset.sum_add_distrib]

theorem diag_kernel {B : Type} [Semiring B] (d r n : ℕ) (b : B) :
    diagSum d (kernel d r n b) = extract d r (Polynomial.monomial n b) := by
  change (∑ i : Fin d, kernel d r n b i i) =
    ∑ i : Fin d, (Polynomial.monomial n b).coeff ((2 ^ r - 1) * (i.val + 1))
  apply Finset.sum_congr rfl
  intro i _
  have hp : 0 < (2 : ℕ) ^ r := pow_pos (by decide) _
  have ht : (2 : ℕ) ^ r = (2 ^ r - 1) + 1 := by omega
  have he : 2 ^ r * (i.val + 1) = (2 ^ r - 1) * (i.val + 1) + (i.val + 1) := by
    calc
      _ = ((2 ^ r - 1) + 1) * (i.val + 1) := congrArg (fun z : ℕ => z * (i.val + 1)) ht
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  by_cases hn : n = (2 ^ r - 1) * (i.val + 1)
  · have hx : i.val + 1 + n = 2 ^ r * (i.val + 1) := by omega
    unfold kernel
    rw [if_pos hx, Polynomial.coeff_monomial]
    simp [hn]
  · have hx : i.val + 1 + n ≠ 2 ^ r * (i.val + 1) := by omega
    unfold kernel
    rw [if_neg hx, Polynomial.coeff_monomial]
    simp [Ne.symm hn]

theorem ordered_extraction {B : Type} [Semiring B] {d : ℕ}
    (fs : List (Fin (d + 1) → B)) :
    Matrix.trace ((fs.map factor).prod) =
      ∑ i : Fin d, (packed 1 fs).coeff ((2 ^ fs.length - 1) * (i.val + 1)) := by
  change diagSum d ((fs.map factor).prod) = extract d fs.length (packed 1 fs)
  rw [transfer, packed_eq]
  simp only [map_expansion, diag_kernel, one_mul]

end
end CarryMatrix

namespace CarryCost

abbrev Poly (R V : Type) [CommSemiring R] := MvPolynomial V R

def Step {R V : Type} [CommSemiring R] (s : ℕ) (l : ℕ → Poly R V) (p : Poly R V) : Prop :=
  (∃ v : V, p = X v) ∨ (∃ a : R, p = C a) ∨
    (∃ i < s, ∃ j < s, p = l i + l j) ∨ (∃ i < s, ∃ j < s, p = l i * l j)

theorem step_prefix {R V : Type} [CommSemiring R] {s : ℕ} {l l' : ℕ → Poly R V}
    {p : Poly R V} (h : Step s l p) (he : ∀ i < s, l i = l' i) : Step s l' p := by
  rcases h with hv | hc | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rw [← he i hi, ← he j hj]; exact ha⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rw [← he i hi, ← he j hj]; exact hm⟩))

structure Tape (R V : Type) [CommSemiring R] where
  size : ℕ
  val : ℕ → Poly R V
  valid : ∀ i < size, Step i val (val i)

abbrev Blocks (R V : Type) [CommSemiring R] (d w : ℕ) :=
  Matrix (Fin d) (Fin d) (Matrix (Fin w) (Fin w) (Poly R V))

namespace Tape

variable {R V : Type} [CommSemiring R]

def Has (l : Tape R V) (p : Poly R V) : Prop := ∃ i < l.size, l.val i = p
def Keeps (l u : Tape R V) : Prop := ∀ p, l.Has p → u.Has p
def Can (l : Tape R V) (s : ℕ) (Q : Tape R V → Prop) : Prop :=
  ∃ u, l.Keeps u ∧ u.size ≤ l.size + s ∧ Q u

theorem computesAt {l : Tape R V} {p : Poly R V} {s : ℕ} (h : l.Has p)
    (hs : l.size ≤ s) : Computes p s := by
  let v (i : ℕ) := if i < l.size then l.val i else 0
  have he (i : ℕ) (hi : i < l.size) : l.val i = v i := by simp [v, hi]
  obtain ⟨k, hk, hout⟩ := h
  refine ⟨v, ?_, k, lt_of_lt_of_le hk hs, (he k hk).symm.trans hout⟩
  intro i _
  change Step i v (v i)
  by_cases hi : i < l.size
  · rw [← he i hi]
    exact step_prefix (l.valid i hi) (fun j hj => he j (hj.trans hi))
  · exact Or.inr (Or.inl ⟨0, by simp [v, hi]⟩)

theorem reuse {l : Tape R V} {p : Poly R V} (h : l.Has p) : l.Can 0 (fun u => u.Has p) :=
  ⟨l, fun _ hp => hp, by simp, h⟩

theorem seq {l : Tape R V} {a b : ℕ} {Q Z : Tape R V → Prop}
    (h : l.Can a Q) (g : ∀ t, l.Keeps t → Q t → t.Can b Z) : l.Can (a + b) Z := by
  obtain ⟨t, hlt, ht, hq⟩ := h
  obtain ⟨u, htu, hu, hz⟩ := g t hlt hq
  exact ⟨u, fun p hp => htu p (hlt p hp), by omega, hz⟩

theorem gate (l : Tape R V) (p : Poly R V) (h : Step l.size l.val p) :
    l.Can 1 (fun u => u.Has p) := by
  let f (i : ℕ) := if i = l.size then p else l.val i
  have he (i : ℕ) (hi : i < l.size) : l.val i = f i := by
    simp [f, Nat.ne_of_lt hi]
  let u : Tape R V := {
    size := l.size + 1
    val := f
    valid := by
      intro i hi
      by_cases e : i = l.size
      · subst i
        have hf : f l.size = p := by simp [f]
        rw [hf]
        exact step_prefix h he
      · have hi' : i < l.size := by omega
        rw [← he i hi']
        exact step_prefix (l.valid i hi') (fun j hj => he j (hj.trans hi')) }
  refine ⟨u, ?_, le_rfl, l.size, Nat.lt_succ_self _, ?_⟩
  · rintro q ⟨i, hi, hq⟩
    exact ⟨i, Nat.lt_succ_of_lt hi, (he i hi).symm.trans hq⟩
  · change f l.size = p
    simp [f]

theorem zeroGate (l : Tape R V) : l.Can 1 (fun u => u.Has 0) :=
  gate l 0 (Or.inr (Or.inl ⟨0, by simp⟩))

theorem addGate {l : Tape R V} {p q : Poly R V} (hp : l.Has p) (hq : l.Has q) :
    l.Can 1 (fun u => u.Has (p + q)) := by
  obtain ⟨i, hi, ei⟩ := hp
  obtain ⟨j, hj, ej⟩ := hq
  exact gate _ _ (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rw [ei, ej]⟩)))

theorem mulGate {l : Tape R V} {p q : Poly R V} (hp : l.Has p) (hq : l.Has q) :
    l.Can 1 (fun u => u.Has (p * q)) := by
  obtain ⟨i, hi, ei⟩ := hp
  obtain ⟨j, hj, ej⟩ := hq
  exact gate _ _ (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rw [ei, ej]⟩)))

def sumCost (n s : ℕ) := 1 + n * (s + 1)

theorem sumFin {n s : ℕ} (l : Tape R V) (p : Fin n → Poly R V)
    (h : ∀ t : Tape R V, l.Keeps t → ∀ i, t.Can s (fun u => u.Has (p i))) :
    l.Can (sumCost n s) (fun u => u.Has (∑ i, p i)) := by
  classical
  have aux (S : Finset (Fin n)) :
      l.Can (sumCost S.card s) (fun u => u.Has (∑ i ∈ S, p i)) := by
    induction S using Finset.induction_on with
    | empty => simpa [sumCost] using zeroGate l
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
      have he : sumCost (S.card + 1) s = sumCost S.card s + (s + 1) := by
        simp [sumCost, Nat.add_mul, Nat.add_assoc]
      rw [he]
      apply seq ih
      intro t ht hS
      apply seq (h t ht i)
      intro u hu hp
      exact addGate hp (hu _ hS)
  simpa using aux Finset.univ

theorem batch {I : Type} [Fintype I] (l : Tape R V) (s : ℕ) (p : I → Poly R V)
    (h : ∀ t : Tape R V, l.Keeps t → ∀ i, t.Can s (fun u => u.Has (p i))) :
    l.Can (Fintype.card I * s) (fun u => ∀ i, u.Has (p i)) := by
  classical
  have aux (S : Finset I) : l.Can (S.card * s) (fun u => ∀ i ∈ S, u.Has (p i)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨l, fun _ hp => hp, by simp, by simp⟩
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
      apply seq ih
      intro t ht hS
      obtain ⟨u, hu, hs, hp⟩ := h t ht i
      refine ⟨u, hu, hs, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hp
      · exact hu _ (hS j hj)
  obtain ⟨u, he, hs, hu⟩ := aux Finset.univ
  exact ⟨u, he, hs, fun i => hu i (Finset.mem_univ _)⟩

def Available {d w : ℕ} (l : Tape R V) (A : Blocks R V d w) : Prop :=
  ∀ i j x y, l.Has (A i j x y)

def blockCost (d w : ℕ) := (d * d) * (w * w) * sumCost d (sumCost w 1)

theorem blockMul {d w : ℕ} (l : Tape R V) (A B : Blocks R V d w)
    (ha : Available l A) (hb : Available l B) :
    l.Can (blockCost d w) (fun t => Available t (A * B)) := by
  classical
  let p (z : (Fin d × Fin d) × (Fin w × Fin w)) := (A * B) z.1.1 z.1.2 z.2.1 z.2.2
  have h := batch l (sumCost d (sumCost w 1)) p (fun t ht z => by
    simp only [p, Matrix.mul_apply, Matrix.sum_apply]
    apply sumFin
    intro q hq k
    apply sumFin
    intro u hu b
    exact mulGate (hu _ (hq _ (ht _ (ha z.1.1 k z.2.1 b))))
      (hu _ (hq _ (ht _ (hb k z.1.2 b z.2.2)))))
  obtain ⟨u, he, hs, hu⟩ := h
  exact ⟨u, he, by simpa [blockCost] using hs, fun i j x y => hu ((i,j),(x,y))⟩

theorem blockProd {d w : ℕ} (l : Tape R V) (fs : List (Blocks R V d w))
    (h0 : l.Has 0) (h1 : l.Has 1) (hf : ∀ A ∈ fs, Available l A) :
    l.Can (fs.length * blockCost d w) (fun t => Available t fs.prod) := by
  classical
  induction fs with
  | nil =>
    refine ⟨l, fun _ hp => hp, by simp, ?_⟩
    intro i j x y
    by_cases e : i = j <;> by_cases f : x = y <;>
      simp [e, f, h0, h1]
  | cons A fs ih =>
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, List.prod_cons]
    apply seq (ih (fun B hB => hf B (List.mem_cons_of_mem _ hB)))
    intro t ht hfs
    exact blockMul t A fs.prod (fun i j x y => ht _ (hf A (by simp) i j x y)) hfs

def readCost (d w : ℕ) := sumCost w (sumCost w (sumCost d 0 + 1) + 1)

noncomputable def scalar {d w : ℕ} (a b : Fin w → Poly R V) (M : Blocks R V d w) :=
  ∑ x, a x * ∑ y, (Matrix.trace M) x y * b y

theorem readTrace {d w : ℕ} (l : Tape R V) (a b : Fin w → Poly R V) (M : Blocks R V d w)
    (ha : ∀ x, l.Has (a x)) (hb : ∀ y, l.Has (b y)) (hm : Available l M) :
    l.Can (readCost d w) (fun t => t.Has (scalar a b M)) := by
  unfold readCost scalar
  apply sumFin
  intro t ht x
  apply seq (Q := fun q => q.Has (∑ y, (Matrix.trace M) x y * b y))
  · apply sumFin
    intro q hq y
    apply seq (Q := fun u => u.Has ((Matrix.trace M) x y))
    · change q.Can (sumCost d 0) (fun u => u.Has ((∑ i : Fin d, M i i) x y))
      simp only [Matrix.sum_apply]
      apply sumFin
      intro u hu i
      exact reuse (hu _ (hq _ (ht _ (hm i i x y))))
    · intro u hu hp
      exact mulGate hp (hu _ (hq _ (ht _ (hb y))))
  · intro q hq hp
    exact mulGate (hq _ (ht _ (ha x))) hp

noncomputable def sandwich {w : ℕ} (a b : Fin w → Poly R V) :
    Matrix (Fin w) (Fin w) (Poly R V) →+ Poly R V where
  toFun M := ∑ x, a x * ∑ y, M x y * b y
  map_zero' := by simp
  map_add' M N := by simp [Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

theorem ordered_scalar_circuit {d w : ℕ} (l : Tape R V)
    (fs : List (Fin (d + 1) → Matrix (Fin w) (Fin w) (Poly R V)))
    (a b : Fin w → Poly R V) (h0 : l.Has 0) (h1 : l.Has 1)
    (hf : ∀ f ∈ fs, ∀ c x y, l.Has (f c x y))
    (ha : ∀ x, l.Has (a x)) (hb : ∀ y, l.Has (b y)) :
    Computes (∑ i : Fin d, sandwich a b
      ((CarryMatrix.packed 1 fs).coeff ((2 ^ fs.length - 1) * (i.val + 1))))
      (l.size + (fs.length * blockCost d w + readCost d w)) := by
  classical
  let bs : List (Blocks R V d w) := fs.map CarryMatrix.factor
  have hav : ∀ A ∈ bs, Available l A := by
    intro A hA
    change A ∈ fs.map CarryMatrix.factor at hA
    obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hA
    intro i j x y
    rcases CarryMatrix.factor_entry f i j with he | ⟨c, he⟩
    · rw [he]
      exact h0
    · rw [he]
      exact hf f hf' c x y
  have h := seq (blockProd l bs h0 h1 hav) (fun t ht hm =>
    readTrace t a b bs.prod (fun x => ht _ (ha x)) (fun y => ht _ (hb y)) hm)
  obtain ⟨u, _, hs, hu⟩ := h
  have hh : scalar a b bs.prod = ∑ i : Fin d, sandwich a b
      ((CarryMatrix.packed 1 fs).coeff ((2 ^ fs.length - 1) * (i.val + 1))) := by
    change sandwich a b (Matrix.trace ((fs.map CarryMatrix.factor).prod)) = _
    rw [CarryMatrix.ordered_extraction, map_sum]
  rw [← hh]
  exact computesAt hu (by simpa [bs] using hs)

end Tape
end CarryCost



end Problem
