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

namespace Retained
noncomputable section

abbrev Bits (r : ℕ) := Finset (Fin r)

def cell {r : ℕ} (S K t : Bits r) : Finset (Bits r) :=
  S.powerset.filter (fun x => x ∩ K = t)

def marginal {r : ℕ} {R : Type} [AddCommMonoid R]
    (S K t : Bits r) (f : Bits r → R) : R :=
  ∑ x ∈ cell S K t, f x

def keys {r : ℕ} (A B I J T u : Bits r) : Finset (Bits r × Bits r) :=
  (I.powerset ×ˢ J.powerset).filter fun k =>
    k.1 ∩ B = k.2 ∩ A ∧ (k.1 ∪ k.2) ∩ T = u

@[simp] theorem mem_cell {r : ℕ} {x S K t : Bits r} :
    x ∈ cell S K t ↔ x ⊆ S ∧ x ∩ K = t := by simp [cell]

@[simp] theorem mem_keys {r : ℕ} {a b A B I J T u : Bits r} :
    (a,b) ∈ keys A B I J T u ↔
      (a ⊆ I ∧ b ⊆ J) ∧ a ∩ B = b ∩ A ∧ (a ∪ b) ∩ T = u := by
  simp [keys]

structure Routes {r : ℕ} (A B I J T : Bits r) : Prop where
  left : I ⊆ A
  right : J ⊆ B
  overlapLeft : A ∩ B ⊆ I
  overlapRight : A ∩ B ⊆ J
  passLeft : T ∩ A ⊆ I
  passRight : T ∩ B ⊆ J

theorem split_key {r : ℕ} {A B I J T u x : Bits r}
    (h : Routes A B I J T) (hx : x ∈ cell (A ∪ B) T u) :
    (x ∩ I, x ∩ J) ∈ keys A B I J T u := by
  obtain ⟨hl, hr, hol, hor, htl, htr⟩ := h
  obtain ⟨hx, rfl⟩ := mem_cell.mp hx
  simp only [Finset.subset_iff, Finset.mem_inter, Finset.mem_union] at *
  apply mem_keys.mpr
  refine ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_, ?_⟩ <;>
    ext i <;> simp only [Finset.mem_inter, Finset.mem_union] <;> grind

theorem join_parts {r : ℕ} {A B I J T u a b x y : Bits r}
    (h : Routes A B I J T) (hk : (a,b) ∈ keys A B I J T u)
    (hx : x ∈ cell A I a) (hy : y ∈ cell B J b) :
    (x ∪ y) ∈ cell (A ∪ B) T u ∧
    (x ∪ y) ∩ A = x ∧ (x ∪ y) ∩ B = y ∧
    (x ∪ y) ∩ I = a ∧ (x ∪ y) ∩ J = b := by
  obtain ⟨hl, hr, hol, hor, htl, htr⟩ := h
  obtain ⟨⟨ha,hb⟩, hab, rfl⟩ := mem_keys.mp hk
  obtain ⟨hx, rfl⟩ := mem_cell.mp hx
  obtain ⟨hy, rfl⟩ := mem_cell.mp hy
  rw [Finset.ext_iff] at hab
  simp only [Finset.subset_iff, Finset.mem_inter, Finset.mem_union] at *
  refine ⟨mem_cell.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [Finset.mem_union]
    grind
  all_goals ext i <;> simp only [Finset.mem_inter, Finset.mem_union] <;> grind

theorem marginal_mul {r : ℕ} {R : Type} [Semiring R] {A B I J T : Bits r}
    (h : Routes A B I J T) (u : Bits r) (f g : Bits r → R) :
    marginal (A ∪ B) T u (fun x => f (x ∩ A) * g (x ∩ B)) =
      ∑ k ∈ keys A B I J T u, marginal A I k.1 f * marginal B J k.2 g := by
  classical
  have hm : ∀ x ∈ cell (A ∪ B) T u, (x ∩ I, x ∩ J) ∈ keys A B I J T u :=
    fun _ hx => split_key h hx
  unfold marginal
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun x => f (x ∩ A) * g (x ∩ B))]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hk
  calc
    _ = ∑ z ∈ cell A I a ×ˢ cell B J b, f z.1 * g z.2 := by
      apply Finset.sum_bij' (fun x _ => (x ∩ A, x ∩ B)) (fun z _ => z.1 ∪ z.2)
      · intro x hx
        have he : (x ∩ I, x ∩ J) = (a,b) := (Finset.mem_filter.mp hx).2
        obtain ⟨ha,hb⟩ := Prod.mk.inj he
        apply Finset.mem_product.mpr
        exact ⟨mem_cell.mpr ⟨Finset.inter_subset_right, by
                 rw [Finset.inter_assoc, Finset.inter_eq_right.mpr h.left, ha]⟩,
               mem_cell.mpr ⟨Finset.inter_subset_right, by
                 rw [Finset.inter_assoc, Finset.inter_eq_right.mpr h.right, hb]⟩⟩
      · rintro ⟨x,y⟩ hz
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
        obtain ⟨hc, _, _, ha, hb⟩ := join_parts h hk hx hy
        exact Finset.mem_filter.mpr ⟨hc, Prod.ext ha hb⟩
      · intro x hx
        have hs := (mem_cell.mp (Finset.mem_filter.mp hx).1).1
        ext i
        simp only [Finset.subset_iff, Finset.mem_union, Finset.mem_inter] at hs ⊢
        grind
      · rintro ⟨x,y⟩ hz
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
        obtain ⟨_, ha, hb, _, _⟩ := join_parts h hk hx hy
        exact Prod.ext ha hb
      · intro x hx
        rfl
    _ = _ := by
      rw [Finset.sum_product]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

def finer {r : ℕ} (I T u : Bits r) : Finset (Bits r) :=
  I.powerset.filter fun k => k ∩ T = u

theorem restrict_twice {r : ℕ} {x S I T : Bits r} (hx : x ⊆ S) (h : T ∩ S ⊆ I) :
    (x ∩ I) ∩ T = x ∩ T := by
  ext i
  simp only [Finset.subset_iff, Finset.mem_inter] at *
  grind

theorem marginal_refine {r : ℕ} {R : Type} [AddCommMonoid R] {S T I : Bits r}
    (h : T ∩ S ⊆ I) (u : Bits r) (f : Bits r → R) :
    marginal S T u f = ∑ k ∈ finer I T u, marginal S I k f := by
  classical
  have hm : ∀ x ∈ cell S T u, x ∩ I ∈ finer I T u := by
    intro x hx
    obtain ⟨hs, ht⟩ := mem_cell.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      (restrict_twice hs h).trans ht⟩
  unfold marginal
  rw [← Finset.sum_fiberwise_of_maps_to hm f]
  apply Finset.sum_congr rfl
  intro k hk
  have he : (cell S T u).filter (fun x => x ∩ I = k) = cell S I k := by
    ext x
    simp only [Finset.mem_filter, mem_cell]
    constructor
    · exact fun ⟨⟨hs,_⟩,hi⟩ => ⟨hs,hi⟩
    · rintro ⟨hs,hi⟩
      exact ⟨⟨hs, by rw [← restrict_twice hs h, hi, (Finset.mem_filter.mp hk).2]⟩, hi⟩
  rw [he]

theorem marginal_sq {r : ℕ} {R : Type} [CommSemiring R] [CharP R 2]
    (S T u : Bits r) (f : Bits r → R) :
    marginal S T u (fun x => (f x)^2) = (marginal S T u f)^2 := by
  exact (map_sum (frobenius R 2) f (cell S T u)).symm

theorem extend_join {r : ℕ} {S A T u y z : Bits r} (hA : A ⊆ S)
    (huT : u ⊆ T) (huS : u ⊆ S) (hy : y ∈ cell A T (u ∩ A))
    (hz : z ⊆ S \ (A ∪ T)) :
    (y ∪ z ∪ (u \ A)) ∈ cell S T u ∧
    (y ∪ z ∪ (u \ A)) ∩ A = y ∧ (y ∪ z ∪ (u \ A)) \ (A ∪ T) = z := by
  obtain ⟨hyA, hyt⟩ := mem_cell.mp hy
  rw [Finset.ext_iff] at hyt
  simp only [Finset.subset_iff, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at *
  refine ⟨mem_cell.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    grind
  all_goals
    ext i
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    grind

theorem marginal_extend {r : ℕ} {R : Type} [AddCommMonoid R]
    {S A T u : Bits r} (hA : A ⊆ S) (huT : u ⊆ T) (huS : u ⊆ S) (f : Bits r → R) :
    marginal S T u (fun x => f (x ∩ A)) =
      (2 ^ (S \ (A ∪ T)).card : ℕ) • marginal A T (u ∩ A) f := by
  classical
  calc
    _ = ∑ z ∈ cell A T (u ∩ A) ×ˢ (S \ (A ∪ T)).powerset, f z.1 := by
      unfold marginal
      apply Finset.sum_bij' (fun x _ => (x ∩ A, x \ (A ∪ T)))
        (fun z _ => z.1 ∪ z.2 ∪ (u \ A))
      · intro x hx
        obtain ⟨hxs, he⟩ := mem_cell.mp hx
        apply Finset.mem_product.mpr
        refine ⟨mem_cell.mpr ⟨Finset.inter_subset_right, ?_⟩, Finset.mem_powerset.mpr ?_⟩
        · rw [← he]
          ext i
          simp only [Finset.mem_inter]
          tauto
        · intro i hi
          exact Finset.mem_sdiff.mpr ⟨hxs (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
      · rintro ⟨y,z⟩ hyz
        obtain ⟨hy,hz⟩ := Finset.mem_product.mp hyz
        exact (extend_join hA huT huS hy (Finset.mem_powerset.mp hz)).1
      · intro x hx
        obtain ⟨_, he⟩ := mem_cell.mp hx
        rw [← he]
        ext i
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      · rintro ⟨y,z⟩ hyz
        obtain ⟨hy,hz⟩ := Finset.mem_product.mp hyz
        obtain ⟨_, ha, hb⟩ := extend_join hA huT huS hy (Finset.mem_powerset.mp hz)
        exact Prod.ext ha hb
      · intro x hx
        rfl
    _ = _ := by
      rw [Finset.sum_product]
      simp [marginal, Finset.smul_sum]

variable {V F : Type} [CommSemiring F]

def earlier (l : ℕ → MvPolynomial V F) (k : ℕ) : Set (MvPolynomial V F) :=
  {p | ∃ i < k, l i = p}

inductive Atom (B : Set (MvPolynomial V F)) : MvPolynomial V F → Prop
  | var (v : V) : Atom B (X v)
  | lit (c : F) : Atom B (C c)
  | add {x y} : x ∈ B → y ∈ B → Atom B (x + y)
  | mul {x y} : x ∈ B → y ∈ B → Atom B (x * y)

theorem Atom.mono {B D : Set (MvPolynomial V F)} {p} (h : Atom B p)
    (hBD : B ⊆ D) : Atom D p := by
  cases h with
  | var v => exact .var v
  | lit c => exact .lit c
  | add hx hy => exact .add (hBD hx) (hBD hy)
  | mul hx hy => exact .mul (hBD hx) (hBD hy)

theorem Atom.legal {l : ℕ → MvPolynomial V F} {k p} (h : Atom (earlier l k) p) :
    (∃ v : V, p = X v) ∨ (∃ c : F, p = C c) ∨
      (∃ i < k, ∃ j < k, p = l i + l j) ∨ (∃ i < k, ∃ j < k, p = l i * l j) := by
  cases h with
  | var v => exact .inl ⟨v,rfl⟩
  | lit c => exact .inr (.inl ⟨c,rfl⟩)
  | add hx hy =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    exact .inr (.inr (.inl ⟨i,hi,j,hj,rfl⟩))
  | mul hx hy =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    exact .inr (.inr (.inr ⟨i,hi,j,hj,rfl⟩))

structure Tape (V F : Type) [CommSemiring F] where
  len : ℕ
  line : ℕ → MvPolynomial V F
  valid : ∀ k < len, Atom (earlier line k) (line k)

def Tape.seen (t : Tape V F) : Set (MvPolynomial V F) := earlier t.line t.len

def Tape.empty : Tape V F := ⟨0, fun _ => 0, by simp⟩

theorem Tape.push (t : Tape V F) {p} (hp : Atom t.seen p) :
    ∃ u : Tape V F, u.len = t.len + 1 ∧ t.seen ⊆ u.seen ∧ p ∈ u.seen := by
  let l := fun j => if j = t.len then p else t.line j
  have same (i : ℕ) (hi : i ≤ t.len) : earlier t.line i ⊆ earlier l i := by
    rintro q ⟨j,hj,hq⟩
    exact ⟨j,hj,by simpa [l, show j ≠ t.len by omega] using hq⟩
  let u : Tape V F := ⟨t.len + 1, l, by
    intro i hi
    by_cases he : i = t.len
    · subst i
      simpa [l] using hp.mono (same _ le_rfl)
    · have hlt : i < t.len := by omega
      simpa [l, he] using (t.valid i hlt).mono (same _ hlt.le)⟩
  refine ⟨u, rfl, ?_, t.len, Nat.lt_succ_self _, by simp [u,l]⟩
  rintro q ⟨j,hj,hq⟩
  exact ⟨j, by change j < t.len + 1; omega, by simpa [u,l,hj.ne] using hq⟩

theorem Tape.output (t : Tape V F) {p s} (hp : p ∈ t.seen) (hs : t.len ≤ s) :
    Computes p s := by
  let l := fun j => if j < t.len then t.line j else 0
  have same (i : ℕ) (hi : i ≤ t.len) : earlier t.line i ⊆ earlier l i := by
    rintro q ⟨j,hj,hq⟩
    exact ⟨j,hj,by simpa [l, lt_of_lt_of_le hj hi] using hq⟩
  obtain ⟨k,hk,hout⟩ := hp
  refine ⟨l, ?_, k, lt_of_lt_of_le hk hs, by simpa [l,hk] using hout⟩
  intro i _
  by_cases hi : i < t.len
  · have h : Atom (earlier l i) (l i) := by
      simpa [l,hi] using (t.valid i hi).mono (same _ hi.le)
    exact h.legal
  · exact .inr (.inl ⟨0, by simp [l,hi]⟩)

def combine (mul : Bool) (x y : MvPolynomial V F) :=
  if mul then x * y else x + y

inductive Recipe (B : Set (MvPolynomial V F)) : MvPolynomial V F → ℕ → Prop
  | old {p} : p ∈ B → Recipe B p 0
  | fresh {p} : Atom ∅ p → Recipe B p 1
  | bin (op : Bool) {x y a b} : Recipe B x a → Recipe B y b →
      Recipe B (combine op x y) (a + b + 1)
  | square {x a} : Recipe B x a → Recipe B (x ^ 2) (a + 1)
  | budget {p a b} : Recipe B p a → a ≤ b → Recipe B p b

theorem Recipe.plus {B : Set (MvPolynomial V F)} {x y a b}
    (hx : Recipe B x a) (hy : Recipe B y b) : Recipe B (x + y) (a + b + 1) :=
  .bin false hx hy

theorem Recipe.times {B : Set (MvPolynomial V F)} {x y a b}
    (hx : Recipe B x a) (hy : Recipe B y b) : Recipe B (x * y) (a + b + 1) :=
  .bin true hx hy

theorem Recipe.natScale {B : Set (MvPolynomial V F)} {x a} (k : ℕ)
    (hx : Recipe B x a) : Recipe B (k • x) (a + 2) := by
  simpa [nsmul_eq_mul, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using
    (Recipe.fresh (B := B) (Atom.lit (V := V) (k : F))).times hx

theorem Recipe.run {B : Set (MvPolynomial V F)} {p c} (h : Recipe B p c) :
    ∀ t : Tape V F, B ⊆ t.seen →
      ∃ u : Tape V F, u.len ≤ t.len + c ∧ t.seen ⊆ u.seen ∧ p ∈ u.seen := by
  induction h with
  | old hp =>
    intro t ht
    exact ⟨t, by simp, fun _ h => h, ht hp⟩
  | fresh hp =>
    intro t _
    obtain ⟨u,he,hu,hp⟩ := t.push (hp.mono (Set.empty_subset _))
    exact ⟨u,he.le,hu,hp⟩
  | @bin op x y a b _ _ ihx ihy =>
    intro t ht
    obtain ⟨u,hu,htu,hx⟩ := ihx t ht
    obtain ⟨v,hv,huv,hy⟩ := ihy u (ht.trans htu)
    have hstep : Atom v.seen (combine op x y) := by
      cases op with
      | false => exact Atom.add (huv hx) hy
      | true => exact Atom.mul (huv hx) hy
    obtain ⟨w,hw,hvw,hp⟩ := v.push hstep
    exact ⟨w, by omega, (htu.trans huv).trans hvw, hp⟩
  | square _ ih =>
    intro t ht
    obtain ⟨u,hu,htu,hx⟩ := ih t ht
    obtain ⟨v,hv,huv,hp⟩ := u.push (Atom.mul hx hx)
    exact ⟨v, by omega, htu.trans huv, by simpa only [pow_two] using hp⟩
  | budget _ hab ih =>
    intro t ht
    obtain ⟨u,hu,hs,hp⟩ := ih t ht
    exact ⟨u,by omega,hs,hp⟩

theorem Recipe.sum {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (p : α → MvPolynomial V F) (d : α → ℕ) (h : ∀ a ∈ s, Recipe B (p a) (d a)) :
    Recipe B (∑ a ∈ s, p a) (1 + ∑ a ∈ s, (d a + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Recipe.fresh (B := B) (Atom.lit (V := V) (0 : F)))
  | @insert a s ha ih =>
    have hx := h a (Finset.mem_insert_self _ _)
    have hy := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert ha, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using hx.plus hy

theorem Recipe.sumOld {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (p : α → MvPolynomial V F) (h : ∀ a ∈ s, p a ∈ B) :
    Recipe B (∑ a ∈ s, p a) (1 + s.card) := by
  simpa using Recipe.sum s p (fun _ => 0) (fun a ha => Recipe.old (h a ha))

theorem Recipe.sumProducts {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (x y : α → MvPolynomial V F) (hx : ∀ a ∈ s, x a ∈ B) (hy : ∀ a ∈ s, y a ∈ B) :
    Recipe B (∑ a ∈ s, x a * y a) (1 + s.card * 2) := by
  simpa [nsmul_eq_mul] using Recipe.sum s (fun a => x a * y a) (fun _ => 1)
    (fun a ha => (Recipe.old (hx a ha)).times (Recipe.old (hy a ha)))

theorem Recipe.batch {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (p : α → MvPolynomial V F) (d : α → ℕ) (h : ∀ a ∈ s, Recipe B (p a) (d a))
    (t : Tape V F) (ht : B ⊆ t.seen) :
    ∃ u : Tape V F, u.len ≤ t.len + ∑ a ∈ s, d a ∧ t.seen ⊆ u.seen ∧
      ∀ a ∈ s, p a ∈ u.seen := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨t,by simp,fun _ h => h,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u,hu,htu,hs⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    obtain ⟨v,hv,huv,hp⟩ := (h a (Finset.mem_insert_self _ _)).run u (ht.trans htu)
    refine ⟨v, ?_, htu.trans huv, ?_⟩
    · rw [Finset.sum_insert ha]
      omega
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hp
      · exact huv (hs b hb)

def stored {α : Type} (row : ℕ → Finset α) (val : ℕ → α → MvPolynomial V F)
    (n : ℕ) : Set (MvPolynomial V F) :=
  {p | ∃ i < n, ∃ a ∈ row i, val i a = p}

theorem staged_output {α : Type} (row : ℕ → Finset α) (val : ℕ → α → MvPolynomial V F)
    (cost : ℕ → α → ℕ) {m L : ℕ}
    (hr : ∀ i < m, ∀ a ∈ row i, Recipe (stored row val i) (val i a) (cost i a))
    (hb : ∀ i < m, ∑ a ∈ row i, cost i a ≤ L)
    {i a} (hi : i < m) (ha : a ∈ row i) : Computes (val i a) (m * L) := by
  have build (n : ℕ) (hn : n ≤ m) :
      ∃ t : Tape V F, t.len ≤ n * L ∧ stored row val n ⊆ t.seen := by
    induction n with
    | zero =>
      refine ⟨Tape.empty, by simp [Tape.empty], ?_⟩
      rintro p ⟨j,hj,_⟩
      omega
    | succ n ih =>
      have hnm : n < m := hn
      obtain ⟨t,ht,hs⟩ := ih hnm.le
      obtain ⟨u,hu,htu,hsu⟩ := Recipe.batch (row n) (val n) (cost n) (hr n hnm) t hs
      refine ⟨u, ?_, ?_⟩
      · have hc := hb n hnm
        rw [Nat.succ_mul]
        omega
      · rintro p ⟨j,hj,b,hb',rfl⟩
        by_cases he : j = n
        · subst j
          exact hsu b hb'
        · exact htu (hs ⟨j, by omega, b, hb', rfl⟩)
  obtain ⟨t,ht,hs⟩ := build m le_rfl
  exact t.output (hs ⟨i,hi,a,ha,rfl⟩) ht

inductive Op (V F : Type) (r : ℕ)
  | var (v : V)
  | bit (k : Fin r)
  | lit (c : F)
  | add (i j : ℕ)
  | mul (i j : ℕ)
  | sq (i : ℕ)

variable {r m : ℕ}

def Op.args : Op V F r → Finset ℕ
  | .var _ | .bit _ | .lit _ => ∅
  | .add i j | .mul i j => {i,j}
  | .sq i => {i}

def Op.scope (o : Op V F r) (S : ℕ → Bits r) : Bits r :=
  match o with
  | .var _ | .lit _ => ∅
  | .bit k => {k}
  | .add i j | .mul i j => S i ∪ S j
  | .sq i => S i

def Op.read (o : Op V F r) (p : ℕ → MvPolynomial (V ⊕ Fin r) F) :
    MvPolynomial (V ⊕ Fin r) F :=
  match o with
  | .var v => X (.inl v)
  | .bit k => X (.inr k)
  | .lit c => C c
  | .add i j => p i + p j
  | .mul i j => p i * p j
  | .sq i => p i ^ 2

def evBits (x : Bits r) : MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
  aeval (Sum.elim X fun i => if i ∈ x then 1 else 0)

def Op.cost (o : Op V F r) (S K : ℕ → Bits r) (T u : Bits r) (b : ℕ) :=
  match o with
  | .mul i j => 1 + (keys (S i) (S j) (K i) (K j) T u).card * 2
  | _ => 2 * b + 7

structure Plan (V F : Type) [CommSemiring F] (r m : ℕ) where
  op : ℕ → Op V F r
  pol : ℕ → MvPolynomial (V ⊕ Fin r) F
  S : ℕ → Bits r
  K : ℕ → Bits r
  before : ∀ i < m, ∀ j ∈ (op i).args, j < i
  read_ok : ∀ i < m, pol i = (op i).read pol
  scope_ok : ∀ i < m, S i = (op i).scope S
  fits : ∀ i < m, K i ⊆ S i
  pass : ∀ i < m, ∀ j ∈ (op i).args, K i ∩ S j ⊆ K j
  overlap : ∀ i < m, ∀ j k, op i = .mul j k →
    S j ∩ S k ⊆ K j ∧ S j ∩ S k ⊆ K k

theorem Op.localizes (o : Op V F r) (S : ℕ → Bits r)
    (p : ℕ → MvPolynomial (V ⊕ Fin r) F) (x : Bits r)
    (h : ∀ j ∈ o.args, ∀ z, evBits z (p j) = evBits (z ∩ S j) (p j)) :
    evBits x (o.read p) = evBits (x ∩ o.scope S) (o.read p) := by
  have sub (j : ℕ) (hj : j ∈ o.args) (hs : S j ⊆ o.scope S) :
      evBits x (p j) = evBits (x ∩ o.scope S) (p j) := by
    calc
      _ = evBits (x ∩ S j) (p j) := h j hj x
      _ = evBits ((x ∩ o.scope S) ∩ S j) (p j) := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hs]
      _ = _ := (h j hj _).symm
  cases o with
  | var v => simp [read, evBits]
  | bit k => simp [read, scope, evBits]
  | lit c => simp [read, evBits]
  | add i j =>
    simp only [read, map_add]
    exact congrArg₂ (· + ·)
      (sub i (by simp [args]) Finset.subset_union_left)
      (sub j (by simp [args]) Finset.subset_union_right)
  | mul i j =>
    simp only [read, map_mul]
    exact congrArg₂ (· * ·)
      (sub i (by simp [args]) Finset.subset_union_left)
      (sub j (by simp [args]) Finset.subset_union_right)
  | sq i =>
    simp only [read, map_pow]
    exact congrArg (· ^ 2) (sub i (by simp [args]) (fun _ hi => hi))

theorem Plan.localizes (d : Plan V F r m) (i : ℕ) :
    i < m → ∀ x, evBits x (d.pol i) = evBits (x ∩ d.S i) (d.pol i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi x
    rw [d.read_ok i hi, d.scope_ok i hi]
    apply Op.localizes
    intro j hj
    have hji := d.before i hi j hj
    exact ih j hji (hji.trans hi)

def bitFn (x : Bits r) : Fin r → Bool := fun i => decide (i ∈ x)

theorem bool_sum_powerset {R : Type} [AddCommMonoid R] (G : (Fin r → Bool) → R) :
    ∑ e : Fin r → Bool, G e = ∑ x ∈ (Finset.univ : Bits r).powerset, G (bitFn x) := by
  classical
  have inv (e : Fin r → Bool) : bitFn (Finset.univ.filter (fun i => e i = true)) = e := by
    funext j
    cases h : e j <;> simp [bitFn,h]
  apply Finset.sum_bij' (fun e _ => Finset.univ.filter fun i => e i = true) (fun x _ => bitFn x)
  · simp
  · simp
  · exact fun e _ => inv e
  · intro x _
    ext i
    simp [bitFn]
  · intro e _
    rw [inv]

theorem bool_sum_evBits (p : MvPolynomial (V ⊕ Fin r) F) :
    (∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p) =
      ∑ x ∈ (Finset.univ : Bits r).powerset, evBits x p := by
  rw [bool_sum_powerset]
  simp [evBits,bitFn]

theorem keys_total (A B I J T : Bits r) :
    ∑ u ∈ T.powerset, (keys A B I J T u).card ≤ 2 ^ I.card * 2 ^ J.card := by
  let D := (I.powerset ×ˢ J.powerset).filter (fun k => k.1 ∩ B = k.2 ∩ A)
  let proj := fun k : Bits r × Bits r => (k.1 ∪ k.2) ∩ T
  have hf : ∀ k ∈ D, proj k ∈ T.powerset :=
    fun _ _ => Finset.mem_powerset.mpr Finset.inter_subset_right
  have he (u : Bits r) : D.filter (fun k => proj k = u) = keys A B I J T u := by
    ext k
    simp [D,proj,keys,and_assoc]
  calc
    _ = D.card := by
      simpa [he] using (Finset.sum_fiberwise_of_maps_to hf (fun _ => (1 : ℕ)))
    _ ≤ (I.powerset ×ˢ J.powerset).card := Finset.card_filter_le _ _
    _ = _ := by simp

theorem Op.row_budget (o : Op V F r) (S K : ℕ → Bits r) (T : Bits r) (b : ℕ)
    (hT : 2^T.card ≤ b) (hK : ∀ j ∈ o.args, 2^(K j).card ≤ b) :
    ∑ u ∈ T.powerset, o.cost S K T u b ≤ b * (2*b+7) := by
  by_cases h : ∃ i j, o = .mul i j
  · obtain ⟨i,j,rfl⟩ := h
    let N := fun u => (keys (S i) (S j) (K i) (K j) T u).card
    have hc : ∑ u ∈ T.powerset, N u ≤ b*b :=
      (keys_total _ _ _ _ _).trans (Nat.mul_le_mul
        (hK i (by simp [args])) (hK j (by simp [args])))
    calc
      _ = 2^T.card + (∑ u ∈ T.powerset, N u) * 2 := by
        simp [cost,N,Finset.sum_add_distrib,Finset.sum_mul]
      _ ≤ b + (b*b)*2 := Nat.add_le_add hT (Nat.mul_le_mul_right 2 hc)
      _ ≤ _ := by nlinarith
  · have he (u : Bits r) : o.cost S K T u b = 2*b+7 := by
      cases o <;> simp_all [cost]
    simpa [he] using (Nat.mul_le_mul_right (2*b+7) hT)

theorem recipe_project {B : Set (MvPolynomial V F)} {A T I : Bits r}
    (pass : T ∩ A ⊆ I) (v : Bits r) (f : Bits r → MvPolynomial V F)
    (hold : ∀ a ∈ I.powerset, marginal A I a f ∈ B) {b : ℕ} (hI : 2^I.card ≤ b) :
    Recipe B (marginal A T v f) (1 + b) := by
  rw [marginal_refine pass]
  apply (Recipe.sumOld (finer I T v) _ (fun a ha => hold a (Finset.mem_filter.mp ha).1)).budget
  have hc : (finer I T v).card ≤ I.powerset.card := Finset.card_filter_le _ _
  rw [Finset.card_powerset] at hc
  exact Nat.add_le_add_left (hc.trans hI) 1

theorem recipe_extend {B : Set (MvPolynomial V F)} {S A T I u : Bits r}
    (hA : A ⊆ S) (huT : u ⊆ T) (huS : u ⊆ S) (pass : T ∩ A ⊆ I)
    (f : Bits r → MvPolynomial V F)
    (hold : ∀ a ∈ I.powerset, marginal A I a f ∈ B) {b : ℕ} (hI : 2^I.card ≤ b) :
    Recipe B (marginal S T u (fun x => f (x ∩ A))) (1 + b + 2) := by
  rw [marginal_extend hA huT huS]
  exact (recipe_project pass _ f hold hI).natScale _

theorem gate_recipe [CharP F 2] (o : Op V F r) (S K : ℕ → Bits r)
    (p : ℕ → MvPolynomial (V ⊕ Fin r) F) (B : Set (MvPolynomial V F))
    (T u : Bits r) (b : ℕ) (huT : u ⊆ T) (hTS : T ⊆ o.scope S)
    (hlocal : ∀ j ∈ o.args, ∀ x, evBits x (p j) = evBits (x ∩ S j) (p j))
    (hold : ∀ j ∈ o.args, ∀ a ∈ (K j).powerset,
      marginal (S j) (K j) a (fun x => evBits x (p j)) ∈ B)
    (hfit : ∀ j ∈ o.args, K j ⊆ S j)
    (hpass : ∀ j ∈ o.args, T ∩ S j ⊆ K j)
    (hwidth : ∀ j ∈ o.args, 2^(K j).card ≤ b)
    (hover : ∀ i j, o = .mul i j → S i ∩ S j ⊆ K i ∧ S i ∩ S j ⊆ K j) :
    Recipe B (marginal (o.scope S) T u (fun x => evBits x (o.read p))) (o.cost S K T u b) := by
  have extChild (j : ℕ) (hj : j ∈ o.args) (hs : S j ⊆ o.scope S) :
      Recipe B (marginal (o.scope S) T u (fun x => evBits (x ∩ S j) (p j))) (1 + b + 2) :=
    recipe_extend hs huT (huT.trans hTS) (hpass j hj) _ (hold j hj) (hwidth j hj)
  cases o with
  | var v =>
    simp only [Op.scope, Op.read, Op.cost, marginal, evBits, aeval_X, Sum.elim_inl,
      Finset.sum_const]
    apply ((Recipe.fresh (B := B) (Atom.var v)).natScale _).budget
    omega
  | lit c =>
    simp only [Op.scope, Op.read, Op.cost, marginal, evBits, aeval_C, Finset.sum_const]
    apply ((Recipe.fresh (B := B) (Atom.lit c)).natScale _).budget
    omega
  | bit k =>
    let U := cell ({k} : Bits r) T u
    let a : F := ∑ x ∈ U, if k ∈ x then 1 else 0
    have he : marginal ({k} : Bits r) T u
        (fun x => evBits (V := V) (F := F) x (X (.inr k))) = C a := by
      unfold marginal a
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hk : k ∈ x <;> simp [evBits,hk]
    change Recipe B _ (2*b+7)
    rw [show (Op.bit (V := V) (F := F) k).scope S = {k} from rfl]
    change Recipe B (marginal _ _ _ (fun x => evBits x (X (.inr k)))) _
    rw [he]
    exact (Recipe.fresh (Atom.lit a)).budget (by omega)
  | add i j =>
    have hi : i ∈ (Op.add (V := V) (F := F) (r := r) i j).args := by simp [Op.args]
    have hj : j ∈ (Op.add (V := V) (F := F) (r := r) i j).args := by simp [Op.args]
    have hl := extChild i hi Finset.subset_union_left
    have hr := extChild j hj Finset.subset_union_right
    have he : (fun x : Bits r => evBits x ((Op.add i j).read p)) =
        fun x => evBits (x ∩ S i) (p i) + evBits (x ∩ S j) (p j) := by
      funext x
      simp only [Op.read, map_add]
      rw [← hlocal i hi x, ← hlocal j hj x]
    rw [he]
    unfold marginal
    rw [Finset.sum_add_distrib]
    exact (hl.plus hr).budget (by simp only [Op.cost]; omega)
  | sq i =>
    have hi : i ∈ (Op.sq (V := V) (F := F) (r := r) i).args := by simp [Op.args]
    simp only [Op.read, Op.scope, Op.cost, map_pow, marginal_sq]
    exact (recipe_project (hpass i hi) u _ (hold i hi) (hwidth i hi)).square.budget (by omega)
  | mul i j =>
    have hi : i ∈ (Op.mul (V := V) (F := F) (r := r) i j).args := by simp [Op.args]
    have hj : j ∈ (Op.mul (V := V) (F := F) (r := r) i j).args := by simp [Op.args]
    have he : (fun x : Bits r => evBits x ((Op.mul i j).read p)) =
        fun x => evBits (x ∩ S i) (p i) * evBits (x ∩ S j) (p j) := by
      funext x
      simp only [Op.read, map_mul]
      rw [← hlocal i hi x, ← hlocal j hj x]
    have H : Routes (S i) (S j) (K i) (K j) T :=
      ⟨hfit i hi, hfit j hj, (hover i j rfl).1, (hover i j rfl).2, hpass i hi, hpass j hj⟩
    rw [he]
    simp only [Op.scope, Op.cost]
    rw [marginal_mul H u (fun x => evBits x (p i)) (fun x => evBits x (p j))]
    exact Recipe.sumProducts _ _ _
      (fun a ha => hold i hi _ (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1)
      (fun a ha => hold j hj _ (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).2)

def Plan.table (d : Plan V F r m) (i : ℕ) (u : Bits r) :=
  marginal (d.S i) (d.K i) u (fun x => evBits x (d.pol i))

theorem Plan.extract [CharP F 2] (d : Plan V F r m) (out : ℕ) (hout : out < m)
    (b : ℕ) (width : ∀ i < m, 2^(d.K i).card ≤ b) :
    Computes (∑ e : Fin r → Bool,
      aeval (Sum.elim (X : V → MvPolynomial V F) fun i => if e i then 1 else 0) (d.pol out))
      ((m+1) * (b*(2*b+7))) := by
  let target := ∑ e : Fin r → Bool,
    aeval (Sum.elim (X : V → MvPolynomial V F) fun i => if e i then 1 else 0) (d.pol out)
  let row := fun n : ℕ => if n < m then (d.K n).powerset else ({∅} : Finset (Bits r))
  let val := fun n u => if n < m then d.table n u else target
  let cost := fun n u => if n < m then (d.op n).cost d.S d.K (d.K n) u b else 1+b+2
  have avail {i n : ℕ} (hi : i < m) (hin : i < n) (u : Bits r) (hu : u ∈ (d.K i).powerset) :
      d.table i u ∈ stored row val n :=
    ⟨i,hin,u,by simpa [row,hi] using hu,by simp [val,hi]⟩
  have finalRow (n : ℕ) (hn : m ≤ n) : Recipe (stored row val n) target (1+b+2) := by
    have hcell : cell (Finset.univ : Bits r) ∅ ∅ = Finset.univ.powerset := by
      ext x
      simp [cell]
    have he : target = marginal Finset.univ ∅ ∅
        (fun x => evBits (x ∩ d.S out) (d.pol out)) := by
      dsimp only [target]
      rw [bool_sum_evBits, marginal, hcell]
      exact Finset.sum_congr rfl fun x _ => d.localizes out hout x
    rw [he]
    exact recipe_extend (Finset.subset_univ _) (Finset.empty_subset _) (Finset.empty_subset _)
      (by simp) _ (avail hout (hout.trans_le hn)) (width out hout)
  have hr : ∀ n < m+1, ∀ u ∈ row n, Recipe (stored row val n) (val n u) (cost n u) := by
    intro n _ u hu
    by_cases hn : n < m
    · have prev (j : ℕ) (hj : j ∈ (d.op n).args) : j < m := (d.before n hn j hj).trans hn
      have h := gate_recipe (d.op n) d.S d.K d.pol (stored row val n) (d.K n) u b
        (Finset.mem_powerset.mp (by simpa [row,hn] using hu))
        (by rw [← d.scope_ok n hn]; exact d.fits n hn)
        (fun j hj => d.localizes j (prev j hj))
        (fun j hj => avail (prev j hj) (d.before n hn j hj))
        (fun j hj => d.fits j (prev j hj)) (d.pass n hn)
        (fun j hj => width j (prev j hj)) (d.overlap n hn)
      simpa only [val,cost,if_pos hn,Plan.table,←d.scope_ok n hn,←d.read_ok n hn] using h
    · simpa only [val,cost,if_neg hn] using finalRow n (Nat.le_of_not_lt hn)
  have hb : ∀ n < m+1, ∑ u ∈ row n, cost n u ≤ b*(2*b+7) := by
    intro n _
    by_cases hn : n < m
    · simpa only [row,cost,if_pos hn] using
        (d.op n).row_budget d.S d.K (d.K n) b (width n hn)
          (fun j hj => width j ((d.before n hn j hj).trans hn))
    · have hpos : 1 ≤ b := (show 0 < 2^(d.K out).card by positivity).trans_le (width out hout)
      simp [row,cost,hn]
      nlinarith
  have result := staged_output row val cost hr hb (i := m) (a := ∅)
    (Nat.lt_succ_self _) (by simp [row])
  simpa [val,target] using result

end
end Retained



end Problem
