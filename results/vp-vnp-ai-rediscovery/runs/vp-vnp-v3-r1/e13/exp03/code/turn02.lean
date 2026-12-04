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

end Retained



end Problem
