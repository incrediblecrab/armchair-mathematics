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

private def cubeBit (b : Bool) : ℚ := if b then 1 else 0

def sparseCubeNode : Option Bool → ℚ
  | none => 1 / 2
  | some b => cubeBit b

private def cubeWeight : Bool → Option Bool → ℚ
  | false, none => 2
  | false, some _ => 0
  | true, none => -2
  | true, some _ => 1

private def cubeMasks (r k : ℕ) : Finset (Fin r → Bool) :=
  Finset.univ.filter fun u => (Finset.univ.filter fun i => u i = true).card ≤ k

def sparseCubeGrid (r k : ℕ) : Finset (Fin r → Option Bool) :=
  Finset.univ.filter fun z => (Finset.univ.filter fun i => z i ≠ none).card ≤ k

def sparseCubeWeight {r : ℕ} (k : ℕ) (z : Fin r → Option Bool) : ℚ :=
  ∑ u ∈ cubeMasks r k, ∏ i, cubeWeight (u i) (z i)

private def cubeAxis (n : ℕ) (u : Bool) : ℚ :=
  ∑ z : Option Bool, cubeWeight u z * sparseCubeNode z ^ n

private theorem cubeAxis_sum (n : ℕ) :
    (∑ u : Bool, cubeAxis n u) = ∑ b : Bool, cubeBit b ^ n := by
  simp [cubeAxis, Fintype.sum_option, cubeWeight, sparseCubeNode, cubeBit]

private theorem cubeAxis_affine (n : ℕ) (hn : n ≤ 1) : cubeAxis n true = 0 := by
  interval_cases n <;>
    norm_num [cubeAxis, Fintype.sum_option, Fintype.sum_bool, cubeWeight, sparseCubeNode, cubeBit]

private theorem sparseCubeWeight_outside {r k : ℕ} (z : Fin r → Option Bool)
    (hz : z ∉ sparseCubeGrid r k) : sparseCubeWeight k z = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro u hu
  have hex : ∃ i, z i ≠ none ∧ u i = false := by
    by_contra hn
    have sub : (Finset.univ.filter fun i => z i ≠ none) ⊆
        (Finset.univ.filter fun i => u i = true) := by
      intro i hi
      have hzi := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases hb : u i with
      | false => exact (hn ⟨i, hzi, hb⟩).elim
      | true => rfl
    exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.card_le_card sub).trans (Finset.mem_filter.mp hu).2⟩)
  obtain ⟨i, hzi, hui⟩ := hex
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases h : z i <;> simp_all [cubeWeight]

private theorem sparseCube_moment {r k : ℕ} (d : Fin r → ℕ)
    (hd : (Finset.univ.filter fun i => 1 < d i).card ≤ k) :
    (∑ e : Fin r → Bool, ∏ i, cubeBit (e i) ^ d i) =
      ∑ z ∈ sparseCubeGrid r k, sparseCubeWeight k z * ∏ i, sparseCubeNode (z i) ^ d i := by
  classical
  have vanish (u : Fin r → Bool) (hu : u ∉ cubeMasks r k) :
      (∏ i, cubeAxis (d i) (u i)) = 0 := by
    have hex : ∃ i, u i = true ∧ d i ≤ 1 := by
      by_contra hn
      have sub : (Finset.univ.filter fun i => u i = true) ⊆
          (Finset.univ.filter fun i => 1 < d i) := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra h
        exact hn ⟨i, (Finset.mem_filter.mp hi).2, by omega⟩
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.card_le_card sub).trans hd⟩)
    obtain ⟨i, hi, hdi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact cubeAxis_affine _ hdi)
  calc
    _ = ∏ i, ∑ b : Bool, cubeBit b ^ d i := by rw [Fintype.prod_sum]
    _ = ∏ i, ∑ b : Bool, cubeAxis (d i) b := by simp only [cubeAxis_sum]
    _ = ∑ u : Fin r → Bool, ∏ i, cubeAxis (d i) (u i) := by rw [Fintype.prod_sum]
    _ = ∑ u ∈ cubeMasks r k, ∏ i, cubeAxis (d i) (u i) :=
      (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => vanish u hu).symm
    _ = ∑ u ∈ cubeMasks r k, ∑ z : Fin r → Option Bool,
          (∏ i, cubeWeight (u i) (z i)) * ∏ i, sparseCubeNode (z i) ^ d i := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [cubeAxis, Fintype.prod_sum, Finset.prod_mul_distrib]
    _ = ∑ z : Fin r → Option Bool, sparseCubeWeight k z * ∏ i, sparseCubeNode (z i) ^ d i := by
      rw [Finset.sum_comm]
      simp only [sparseCubeWeight, Finset.sum_mul]
    _ = _ := (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
      rw [sparseCubeWeight_outside z hz, zero_mul]).symm

private noncomputable def cubeEval {V : Type} {r : ℕ} (t : Fin r → ℚ) :
    MvPolynomial (V ⊕ Fin r) ℚ →ₐ[ℚ] MvPolynomial V ℚ :=
  aeval (Sum.elim X fun i => C (t i))

private theorem cubeEval_monomial {V : Type} [Fintype V] {r : ℕ}
    (t : Fin r → ℚ) (d : (V ⊕ Fin r) →₀ ℕ) (a : ℚ) :
    cubeEval t (monomial d a) =
      (C a * ∏ v : V, X v ^ d (.inl v)) * C (∏ i, t i ^ d (.inr i)) := by
  classical
  unfold cubeEval
  rw [aeval_monomial, Finsupp.prod_fintype]
  · simp [Fintype.prod_sum_type, map_prod, map_pow, mul_assoc]
  · intro i
    simp

private theorem sparseCube_identity {V : Type} [Fintype V] {r k : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) ℚ)
    (hp : ∀ d ∈ p.support, (Finset.univ.filter fun i : Fin r => 1 < d (.inr i)).card ≤ k) :
    (∑ e : Fin r → Bool, cubeEval (fun i => cubeBit (e i)) p) =
      ∑ z ∈ sparseCubeGrid r k, C (sparseCubeWeight k z) *
        cubeEval (fun i => sparseCubeNode (z i)) p := by
  classical
  let m (d : (V ⊕ Fin r) →₀ ℕ) := monomial d (p.coeff d)
  have expand (t : Fin r → ℚ) :
      cubeEval t p = ∑ d ∈ p.support, cubeEval t (m d) := by
    rw [← map_sum]
    exact congrArg (cubeEval t) p.as_sum
  have oneTerm (d : (V ⊕ Fin r) →₀ ℕ) (hd : d ∈ p.support) :
      (∑ e : Fin r → Bool, cubeEval (fun i => cubeBit (e i)) (m d)) =
        ∑ z ∈ sparseCubeGrid r k, C (sparseCubeWeight k z) *
          cubeEval (fun i => sparseCubeNode (z i)) (m d) := by
    calc
      _ = (C (p.coeff d) * ∏ v : V, X v ^ d (.inl v)) *
          C (∑ e : Fin r → Bool, ∏ i, cubeBit (e i) ^ d (.inr i)) := by
        simp only [m, cubeEval_monomial, map_sum, Finset.mul_sum]
      _ = _ := by
        rw [sparseCube_moment (fun i => d (.inr i)) (hp d hd)]
        simp only [m, cubeEval_monomial, map_sum, map_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
  calc
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, cubeEval (fun i => cubeBit (e i)) (m d) := by
      simp only [expand]
      exact Finset.sum_comm
    _ = ∑ d ∈ p.support, ∑ z ∈ sparseCubeGrid r k, C (sparseCubeWeight k z) *
          cubeEval (fun i => sparseCubeNode (z i)) (m d) :=
      Finset.sum_congr rfl oneTerm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [expand, Finset.mul_sum]

private def cubeGate {V : Type} (l : ℕ → MvPolynomial V ℚ) (k : ℕ)
    (p : MvPolynomial V ℚ) : Prop :=
  (∃ v, p = X v) ∨ (∃ a, p = C a) ∨
    (∃ i < k, ∃ j < k, p = l i + l j) ∨ (∃ i < k, ∃ j < k, p = l i * l j)

private theorem cubeCopy {V : Type} {l L : ℕ → MvPolynomial V ℚ} {k K : ℕ}
    {p : MvPolynomial V ℚ} (j : ℕ → ℕ)
    (hj : ∀ i < k, j i < K ∧ L (j i) = l i)
    (h : cubeGate l k p) : cubeGate L K p := by
  rcases h with hx | hc | ⟨i, hi, a, ha, he⟩ | ⟨i, hi, a, ha, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨j i, (hj i hi).1, j a, (hj a ha).1,
      by simpa only [(hj i hi).2, (hj a ha).2] using he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j i, (hj i hi).1, j a, (hj a ha).1,
      by simpa only [(hj i hi).2, (hj a ha).2] using he⟩))

private theorem cubeCombine {V : Type} {p q : MvPolynomial V ℚ} {s t : ℕ}
    (op : MvPolynomial V ℚ → MvPolynomial V ℚ → MvPolynomial V ℚ)
    (hop : op = (· + ·) ∨ op = (· * ·)) (hp : Computes p s) (hq : Computes q t) :
    Computes (op p q) (s + t + 1) := by
  obtain ⟨l, hl, a, ha, hap⟩ := hp
  obtain ⟨m, hm, b, hb, hbq⟩ := hq
  let L j := if j < s then l j else if j < s + t then m (j - s) else op p q
  have left (i : ℕ) (hi : i < s) : L i = l i := by simp [L, hi]
  have right (i : ℕ) (hi : i < t) : L (s + i) = m i := by
    have h₁ : ¬s + i < s := by omega
    have h₂ : s + i < s + t := by omega
    simp [L, h₁, h₂]
  have last : L (s + t) = op p q := by simp [L]
  refine ⟨L, ?_, s + t, by omega, last⟩
  intro j hj
  change cubeGate L j (L j)
  by_cases h₁ : j < s
  · rw [left j h₁]
    exact cubeCopy id (fun i hi => ⟨hi, left i (hi.trans h₁)⟩) (hl j h₁)
  by_cases h₂ : j < s + t
  · obtain ⟨i, hi, rfl⟩ : ∃ i < t, j = s + i := ⟨j - s, by omega, by omega⟩
    rw [right i hi]
    exact cubeCopy (s + ·) (fun k hk => ⟨by omega, right k (hk.trans hi)⟩) (hm i hi)
  · have he : j = s + t := by omega
    subst j
    rw [last]
    have h₃ := (left a ha).trans hap
    have h₄ := (right b hb).trans hbq
    rcases hop with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨a, by omega, s+b, by omega, by rw [h, h₃, h₄]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, by omega, s+b, by omega, by rw [h, h₃, h₄]⟩))

private theorem cubeConst {V : Type} (a : ℚ) : Computes (C a : MvPolynomial V ℚ) 1 :=
  ⟨fun _ => C a, fun _ _ => Or.inr (Or.inl ⟨a, rfl⟩), 0, by decide, rfl⟩

private theorem cubeEval_computes {V : Type} {r s : ℕ} (t : Fin r → ℚ)
    {p : MvPolynomial (V ⊕ Fin r) ℚ} (h : Computes p s) : Computes (cubeEval t p) s := by
  obtain ⟨l, hl, a, ha, he⟩ := h
  refine ⟨fun i => cubeEval t (l i), ?_, a, ha, congrArg (cubeEval t) he⟩
  intro j hj
  rcases hl j hj with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, k, hk, he⟩ | ⟨i, hi, k, hk, he⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [hv, cubeEval]⟩
    | inr i => exact Or.inr (Or.inl ⟨t i, by simp [hv, cubeEval]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [hc, cubeEval]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, k, hk, by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, k, hk, by simp [he]⟩))

private theorem computes_sparse_grid_sum {V : Type} [Fintype V] {r k s : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) ℚ) (hs : Computes p s)
    (hk : ∀ d ∈ p.support, (Finset.univ.filter fun i : Fin r => 1 < d (.inr i)).card ≤ k) :
    Computes (∑ e : Fin r → Bool,
      aeval (Sum.elim (X : V → MvPolynomial V ℚ) fun i => if e i then 1 else 0) p)
      (1 + (sparseCubeGrid r k).card * (s + 3)) := by
  classical
  have evalBit (e : Fin r → Bool) :
      aeval (Sum.elim (X : V → MvPolynomial V ℚ) fun i => if e i then 1 else 0) p =
        cubeEval (fun i => cubeBit (e i)) p := by
    unfold cubeEval
    have hv : (Sum.elim (X : V → MvPolynomial V ℚ) fun i => if e i then 1 else 0) =
        Sum.elim X (fun i => C (cubeBit (e i))) := by
      funext v
      cases v with
      | inl v => rfl
      | inr i => cases h : e i <;> simp [cubeBit, h]
    rw [hv]
  simp only [evalBit, sparseCube_identity p hk]
  have build (t : Finset (Fin r → Option Bool)) :
      Computes (∑ z ∈ t, C (sparseCubeWeight k z) * cubeEval (fun i => sparseCubeNode (z i)) p)
        (1 + t.card * (s + 3)) := by
    induction t using Finset.induction_on with
    | empty => simpa using (cubeConst (V := V) 0)
    | @insert z t hz ih =>
      have term := cubeCombine (· * ·) (Or.inr rfl) (cubeConst (V := V) (sparseCubeWeight k z))
        (cubeEval_computes (fun i => sparseCubeNode (z i)) hs)
      have total := cubeCombine (· + ·) (Or.inl rfl) term ih
      rw [Finset.sum_insert hz, Finset.card_insert_of_notMem hz]
      convert total using 1 <;> ring
  exact build _

private theorem sparseCubeGrid_card_le (r k : ℕ) :
    (sparseCubeGrid r k).card ≤ (2 * r + 1) ^ k := by
  classical
  let supp (z : Fin r → Option Bool) := Finset.univ.filter fun i => z i ≠ none
  have mem (z : Fin r → Option Bool) (j : ℕ) :
      z ∈ sparseCubeGrid r j ↔ (supp z).card ≤ j := by simp [sparseCubeGrid, supp]
  induction k with
  | zero =>
    have sub : sparseCubeGrid r 0 ⊆ {fun _ : Fin r => (none : Option Bool)} := by
      intro z hz
      have hc := (mem z 0).mp hz
      have he : supp z = ∅ := Finset.card_eq_zero.mp (by omega)
      apply Finset.mem_singleton.mpr
      funext i
      by_contra hi
      have hm : i ∈ supp z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      simp [he] at hm
    simpa using Finset.card_le_card sub
  | succ k ih =>
    let A := (Finset.univ : Finset (Option (Fin r × Bool))).product (sparseCubeGrid r k)
    let fill (q : Option (Fin r × Bool) × (Fin r → Option Bool)) : Fin r → Option Bool :=
      match q.1 with
      | none => q.2
      | some (i, b) => Function.update q.2 i (some b)
    have sub : sparseCubeGrid r (k + 1) ⊆ A.image fill := by
      intro z hz
      by_cases h : (supp z).card ≤ k
      · exact Finset.mem_image.mpr ⟨(none, z),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem z k).mpr h⟩, rfl⟩
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (supp z).card)
        have hzi : z i ≠ none := (Finset.mem_filter.mp hi).2
        obtain ⟨b, hb⟩ : ∃ b : Bool, z i = some b := by
          cases he : z i with
          | none => simp_all
          | some b => exact ⟨b, rfl⟩
        let y := Function.update z i none
        have hySupp : supp y = (supp z).erase i := by
          ext j
          by_cases hji : j = i
          · subst j
            simp [supp, y]
          · simp [supp, y, hji, Function.update_of_ne hji]
        have hy : y ∈ sparseCubeGrid r k := by
          apply (mem y k).mpr
          rw [hySupp, Finset.card_erase_of_mem hi]
          have hc := (mem z (k + 1)).mp hz
          omega
        refine Finset.mem_image.mpr ⟨(some (i, b), y),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, hy⟩, ?_⟩
        change Function.update y i (some b) = z
        funext j
        by_cases hji : j = i
        · subst j
          simp [hb]
        · simp [y, Function.update_of_ne hji]
    calc
      _ ≤ (A.image fill).card := Finset.card_le_card sub
      _ ≤ A.card := Finset.card_image_le
      _ = (sparseCubeGrid r k).card * (2 * r + 1) := by
        simp [A, Finset.card_product, Nat.mul_comm, Nat.add_comm]
      _ ≤ (2 * r + 1) ^ (k + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ ih

private theorem cubePad {V : Type} {p : MvPolynomial V ℚ} {s t : ℕ}
    (hp : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let L (i : ℕ) := if i < s then l i else C (0 : ℚ)
  have hold (i : ℕ) (hi : i < s) : L i = l i := by simp [L, hi]
  refine ⟨L, ?_, k, hk.trans_le hst, (hold k hk).trans hout⟩
  intro j hj
  change cubeGate L j (L j)
  by_cases h : j < s
  · rw [hold j h]
    exact cubeCopy id (fun i hi => ⟨hi, hold i (hi.trans h)⟩) (hl j h)
  · exact Or.inr (Or.inl ⟨0, by simp [L, h]⟩)

-- The k repeated witness coordinates need not be the same across monomials.
theorem computes_boolean_sum_of_sparse_nonlinearity {V : Type} [Fintype V] {r k s : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) ℚ) (hs : Computes p s)
    (hk : ∀ d ∈ p.support, (Finset.univ.filter fun i : Fin r => 1 < d (.inr i)).card ≤ k) :
    Computes (∑ e : Fin r → Bool,
      aeval (Sum.elim (X : V → MvPolynomial V ℚ) fun i => if e i then 1 else 0) p)
      (1 + (2 * r + 1) ^ k * (s + 3)) :=
  cubePad (computes_sparse_grid_sum p hs hk)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (sparseCubeGrid_card_le r k)) 1)



end Problem
