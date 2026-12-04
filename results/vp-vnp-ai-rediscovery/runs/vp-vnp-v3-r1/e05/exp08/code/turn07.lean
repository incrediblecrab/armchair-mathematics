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

namespace LineFamilyDescent

variable {F E V : Type} [Field F] [Field E] [Algebra F E]

/-- The gate bound from the coefficient-table construction, expanded so that
this block can be checked independently of the preceding submission. -/
def cost (s d : ℕ) : ℕ :=
  let B := s*d+1
  let N := (d+1)*(B+1)
  s*(N*(1+(d+1)*(2+(B+1)*2))) + (1+N*3)

theorem cost_bound (m : ℕ) :
    m ≤ (m+2)^8 ∧ cost m m ≤ (m+2)^8 := by
  constructor
  · ring_nf <;> omega
  · dsimp [cost]
    ring_nf <;> omega

theorem pow_dom (n : ℕ) (hn : 2 ≤ n) (k : ℕ) : k+1 ≤ n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc
      k+1+1 ≤ (k+1)*2 := by omega
      _ ≤ n^k*n := Nat.mul_le_mul ih hn

theorem budget_exponent (a : ℕ) :
    ∃ w : ℕ, ∀ n : ℕ,
      n^a+a ≤ n^w+w ∧ cost (n^a+a) (n^a+a) ≤ n^w+w := by
  let w := (a+2)*8 + (a+3)^8
  refine ⟨w, fun n => ?_⟩
  let m := n^a+a
  have hm : (m+2)^8 ≤ n^w+w := by
    by_cases hn : 2 ≤ n
    · have hna := pow_dom n hn a
      have hb : m+2 ≤ n^(a+2) := by
        calc
          m+2 ≤ n^a*(2*2) := by dsimp [m]; omega
          _ ≤ n^a*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hn)
          _ = n^(a+2) := by rw [pow_add, pow_two]
      calc
        (m+2)^8 ≤ (n^(a+2))^8 := Nat.pow_le_pow_left hb _
        _ = n^((a+2)*8) := (pow_mul n (a+2) 8).symm
        _ ≤ n^w := by
          have hp : 1 ≤ n^((a+3)^8) := Nat.succ_le_of_lt (pow_pos (by omega : 0 < n) _)
          simpa only [w, pow_add, mul_one] using Nat.mul_le_mul_left (n^((a+2)*8)) hp
        _ ≤ n^w+w := by omega
    · have hn' : n ≤ 1 := by omega
      have hna : n^a ≤ 1 := by simpa using Nat.pow_le_pow_left hn' a
      have hb : m+2 ≤ a+3 := by dsimp [m]; omega
      exact (Nat.pow_le_pow_left hb 8).trans (by dsimp [w]; omega)
  exact ⟨(cost_bound m).1.trans hm, (cost_bound m).2.trans hm⟩

theorem pad {p : MvPolynomial V F} {s t : ℕ} (h : Computes p s) (hst : s ≤ t) :
    Computes p t := by
  obtain ⟨l, hl, o, ho, hout⟩ := h
  let L (i : ℕ) := if i < s then l i else (C 0 : MvPolynomial V F)
  have keep (i : ℕ) (hi : i < s) : L i = l i := if_pos hi
  refine ⟨L, ?_, o, ho.trans_le hst, (keep o ho).trans hout⟩
  intro k _
  by_cases hk : k < s
  · rw [keep k hk]
    rcases hl k hk with hv | hc | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        simpa only [keep i (hi.trans hk), keep j (hj.trans hk)] using ha⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        simpa only [keep i (hi.trans hk), keep j (hj.trans hk)] using hm⟩))
  · exact Or.inr (Or.inl ⟨0, if_neg hk⟩)

def LineCircuit (α : E) (p : MvPolynomial V F) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V E,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ c : E, l k = C c) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    (∃ o < s, l o = MvPolynomial.map (algebraMap F E) p) ∧
    ∀ i < s, ∃ a b : F,
      constantCoeff (l i) = algebraMap F E a + algebraMap F E b * α

def LineFamily (K : Type) [Field K] [Algebra F K] (f : Family F) : Prop :=
  ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n^a+a ∧ (f.poly n).totalDegree ≤ n^a+a ∧
    ∃ α : K, LineCircuit α (f.poly n) (n^a+a)

theorem map_line_zero (p : MvPolynomial V F) {s : ℕ} (h : Computes p s) :
    LineCircuit (0 : E) p s := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  let M := MvPolynomial.map (algebraMap F E) (σ := V)
  refine ⟨fun i => M (l i), ?_, ⟨k, hk, congrArg M hout⟩, ?_⟩
  · intro j hj
    rcases hl j hj with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, k', hk', h'⟩ | ⟨i, hi, k', hk', h'⟩
    · exact Or.inl ⟨v, by simp [M, hv]⟩
    · exact Or.inr (Or.inl ⟨algebraMap F E a, by simp [M, ha]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, k', hk', by simp [M, h']⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, k', hk', by simp [M, h']⟩))
  · have hcc (q : MvPolynomial V F) :
        constantCoeff (M q) = algebraMap F E (constantCoeff q) := by
      induction q using MvPolynomial.induction_on with
      | C c => simp [M]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p v _ => simp [M]
    intro i _
    exact ⟨constantCoeff (l i), 0, by simpa only [map_zero, zero_mul, add_zero] using hcc (l i)⟩

/-- The `descend` premise is the pointwise theorem from turn 6: unpack
`LineCircuit` and apply `DescBuild.computes_descend_lowSpan`. The two
expressions for the budget are definitionally equal. -/
theorem vp_iff_lineFamily_of_pointwise
    (descend : ∀ {W : Type} (α : E) (p : MvPolynomial W F) (s d : ℕ),
      p.totalDegree ≤ d → LineCircuit α p s → Computes p (cost s d))
    (f : Family F) : f ∈ VP F ↔ LineFamily E f := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun n => ?_⟩
    obtain ⟨hv, hd, hc⟩ := ha n
    exact ⟨hv, hd, 0, map_line_zero _ hc⟩
  · rintro ⟨a, ha⟩
    obtain ⟨w, hw⟩ := budget_exponent a
    refine ⟨w, fun n => ?_⟩
    obtain ⟨hv, hd, α, hc⟩ := ha n
    exact ⟨hv.trans (hw n).1, hd.trans (hw n).1,
      pad (descend α (f.poly n) _ _ hd hc) (hw n).2⟩

end LineFamilyDescent



end Problem
