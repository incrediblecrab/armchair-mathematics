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

theorem expansion_zero {B A : Type} [Monoid B] [AddCommMonoid A] {d : ℕ}
    (fs : List (Fin (d + 1) → B)) (h : ℕ → B → A)
    (hz : ∀ n b, n + d ≤ 2 ^ fs.length * d → h n b = 0) : expansion fs h = 0 := by
  induction fs generalizing h with
  | nil => exact hz 0 1 (by simp)
  | cons f fs ih =>
    apply Finset.sum_eq_zero
    intro c _
    apply ih
    intro n b hn
    apply hz
    rw [List.length_cons, pow_succ', Nat.mul_assoc]
    have hc := c.isLt
    omega

theorem packed_coeff_zero {B : Type} [Semiring B] {d : ℕ}
    (fs : List (Fin (d + 1) → B)) (n : ℕ) (h : 2 ^ fs.length * d < n + d) :
    (packed 1 fs).coeff n = 0 := by
  let L : Polynomial B →+ B :=
    { toFun := fun p => p.coeff n
      map_zero' := by simp
      map_add' := by intro p q; simp }
  change L (packed 1 fs) = 0
  rw [packed_eq, map_expansion]
  apply expansion_zero
  intro k b hk
  have hne : k ≠ n := by omega
  change (Polynomial.monomial (1 * k) b).coeff n = 0
  simp [Polynomial.coeff_monomial, hne, Ne.symm hne]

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
    simp [hn, Ne.symm hn]

theorem ordered_extraction {B : Type} [Semiring B] {d : ℕ}
    (fs : List (Fin (d + 1) → B)) :
    Matrix.trace ((fs.map factor).prod) =
      ∑ i : Fin d, (packed 1 fs).coeff ((2 ^ fs.length - 1) * (i.val + 1)) := by
  change diagSum d ((fs.map factor).prod) = extract d fs.length (packed 1 fs)
  rw [transfer, packed_eq]
  simp only [map_expansion, diag_kernel, one_mul]

end
end CarryMatrix



end Problem
