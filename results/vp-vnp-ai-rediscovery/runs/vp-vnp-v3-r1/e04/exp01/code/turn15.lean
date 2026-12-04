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

namespace UniversalVerifier

noncomputable def plug {V J R : Type} [CommSemiring R] (e : J → Bool) :
    MvPolynomial (V ⊕ J) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun j => if e j then 1 else 0)

noncomputable def bitSum {V J R : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (p : MvPolynomial (V ⊕ J) R) : MvPolynomial V R :=
  ∑ e : J → Bool, plug e p

def CoversSums {F : Type} [Field F] (u : Family F) : Prop :=
  ∀ (m r : ℕ) (V : Type) [Fintype V] (g : MvPolynomial (V ⊕ Fin r) F),
    Fintype.card V + r ≤ m → Computes g m → g.totalDegree ≤ m →
      ∃ θ : u.vars m → MvPolynomial V F,
        (∀ v, (∃ i, θ v = X i) ∨ ∃ c, θ v = C c) ∧
        aeval θ (u.poly m) = bitSum g

theorem computes_projection {V W R : Type} [CommSemiring R]
    (θ : V → MvPolynomial W R) (hθ : ∀ v, (∃ w, θ v = X w) ∨ ∃ a, θ v = C a)
    {q : MvPolynomial V R} {s : ℕ} (hq : Computes q s) : Computes (aeval θ q) s := by
  obtain ⟨l, hl, o, ho, hout⟩ := hq
  refine ⟨fun i => aeval θ (l i), ?_, o, ho, congrArg (aeval θ) hout⟩
  intro i hi
  rcases hl i hi with ⟨v, h⟩ | ⟨a, h⟩ | ⟨u, hu, z, hz, h⟩ | ⟨u, hu, z, hz, h⟩
  · rcases hθ v with ⟨w, hw⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨w, by simp [h, hw]⟩
    · exact Or.inr (Or.inl ⟨a, by simp [h, ha]⟩)
  · exact Or.inr (Or.inl ⟨a, by simp [h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, hu, z, hz, by simp [h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, hu, z, hz, by simp [h]⟩))

theorem sum_degree_le {J V R : Type} [CommSemiring R]
    (s : Finset J) (p : J → MvPolynomial V R) (D : ℕ)
    (h : ∀ i ∈ s, (p i).totalDegree ≤ D) :
    (∑ i ∈ s, p i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem projection_degree_le {V W F : Type} [Field F] (θ : V → MvPolynomial W F)
    (hθ : ∀ v, (∃ w, θ v = X w) ∨ ∃ a, θ v = C a) (p : MvPolynomial V F) :
    (aeval θ p).totalDegree ≤ p.totalDegree := by
  classical
  have oneBound (v : V) : (θ v).totalDegree ≤ 1 := by
    rcases hθ v with ⟨w, h⟩ | ⟨a, h⟩ <;> simp [h]
  have powBound (v : V) (k : ℕ) : ((θ v)^k).totalDegree ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih (oneBound v))
  have prodBound (d : V →₀ ℕ) (s : Finset V) :
      (∏ i ∈ s, θ i ^ d i).totalDegree ≤ ∑ i ∈ s, d i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (powBound i _) ih)
  have hexp : aeval θ p = ∑ d ∈ p.support, aeval θ (monomial d (p.coeff d)) := by
    calc
      _ = aeval θ (∑ d ∈ p.support, monomial d (p.coeff d)) := congrArg (aeval θ) p.as_sum
      _ = _ := map_sum _ _ _
  rw [hexp]
  apply sum_degree_le
  intro d hd
  rw [aeval_monomial]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  change (C (p.coeff d) : MvPolynomial W F).totalDegree +
    (∏ v ∈ d.support, θ v ^ d v).totalDegree ≤ p.totalDegree
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (prodBound d d.support).trans (le_totalDegree hd)

theorem computes_pad {R V : Type} [CommSemiring R] {p : MvPolynomial V R} {s b : ℕ}
    (hs : Computes p s) (hb : s ≤ b) : Computes p b := by
  obtain ⟨l, hl, k, hk, hout⟩ := hs
  refine ⟨fun i => if i < s then l i else C 0, ?_, k, hk.trans_le hb, by simp [hk, hout]⟩
  intro i _
  by_cases hi : i < s
  · rcases hl i hi with ⟨v, h⟩ | ⟨a, h⟩ | ⟨u, hu, z, hz, h⟩ | ⟨u, hu, z, hz, h⟩
    · exact Or.inl ⟨v, by simp [hi, h]⟩
    · exact Or.inr (Or.inl ⟨a, by simp [hi, h]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu, z, hz, by simp [hi, hu.trans hi, hz.trans hi, h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, z, hz, by simp [hi, hu.trans hi, hz.trans hi, h]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [hi]⟩)

theorem reindex_budget (a b : ℕ) : ∃ c : ℕ, ∀ n, (n ^ a + a) ^ b + b ≤ n ^ c + c := by
  let c := (a + 1) * b + ((1 + a) ^ b + b)
  refine ⟨c, fun n => ?_⟩
  by_cases hsmall : n ≤ 1
  · have h : n ^ a ≤ 1 := by simpa using Nat.pow_le_pow_left hsmall a
    exact (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right h a) b) b).trans
      (by dsimp [c]; omega)
  · have hn : 2 ≤ n := by omega
    have hdom (j : ℕ) : j ≤ n ^ j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        have hp : 0 < n ^ j := pow_pos (by omega) _
        nlinarith [Nat.mul_le_mul_left (n ^ j) hn]
    have hm : n ^ a + a ≤ n ^ (a + 1) := by
      rw [pow_succ]
      nlinarith [hdom a, Nat.mul_le_mul_left (n ^ a) hn]
    calc
      _ ≤ (n ^ (a + 1)) ^ b + b := Nat.add_le_add_right (Nat.pow_le_pow_left hm b) b
      _ ≤ n ^ c + c := by
        rw [← pow_mul]
        exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by dsimp [c]; omega))
          (by dsimp [c]; omega)

theorem budget_mono_exp {a b : ℕ} (hab : a ≤ b) (n : ℕ) : n ^ a + a ≤ n ^ b + b := by
  cases n with
  | zero => cases a <;> cases b <;> simp_all <;> omega
  | succ n => exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) hab) hab

theorem collapse_of_covers {F : Type} [Field F] {u : Family F}
    (hcovers : CoversSums u) (hu : u ∈ VP F) : VP F = VNP F := by
  obtain ⟨b, hb⟩ := hu
  apply Set.Subset.antisymm (vp_subset_vnp F)
  rintro f ⟨r, g, ⟨a, ha⟩, hsum⟩
  obtain ⟨c, hc⟩ := reindex_budget a b
  refine ⟨max a c, fun n => ?_⟩
  let m := n ^ a + a
  obtain ⟨hv, hd, hs⟩ := ha n
  change Fintype.card (f.vars n ⊕ Fin (r n)) ≤ m at hv
  simp only [Fintype.card_sum, Fintype.card_fin] at hv
  obtain ⟨θ, hθ, hg⟩ := hcovers m (r n) (f.vars n) (g n) hv hs hd
  have he : aeval θ (u.poly m) = f.poly n := hg.trans (hsum n).symm
  obtain ⟨_, hud, hus⟩ := hb m
  have hsize : m ^ b + b ≤ n ^ (max a c) + max a c :=
    (hc n).trans (budget_mono_exp (le_max_right a c) n)
  refine ⟨(show Fintype.card (f.vars n) ≤ m by omega).trans
    (budget_mono_exp (le_max_left a c) n), ?_, ?_⟩
  · rw [← he]
    exact (projection_degree_le θ hθ _).trans (hud.trans hsize)
  · rw [← he]
    exact computes_pad (computes_projection θ hθ hus) hsize

theorem covers_vp_iff_eq {F : Type} [Field F] {u : Family F}
    (hcovers : CoversSums u) (hu : u ∈ VNP F) : u ∈ VP F ↔ VP F = VNP F := by
  constructor
  · exact collapse_of_covers hcovers
  · intro he
    rw [he]
    exact hu

theorem covers_strict_iff {F : Type} [Field F] {u : Family F}
    (hcovers : CoversSums u) (hu : u ∈ VNP F) : VP F ⊂ VNP F ↔ u ∉ VP F := by
  constructor
  · intro h hv
    have he := collapse_of_covers hcovers hv
    exact h.2 (by rw [he])
  · intro h
    exact ⟨vp_subset_vnp F, fun hsub => h (hsub hu)⟩

end UniversalVerifier



end Problem
