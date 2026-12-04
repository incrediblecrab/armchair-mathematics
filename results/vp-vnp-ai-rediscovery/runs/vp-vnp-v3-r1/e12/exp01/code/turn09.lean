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

namespace Ascent
noncomputable section

variable {V W K L : Type} [Field K] [Field L]

theorem computes_pad {p : MvPolynomial W K} {s t : ℕ} (h : Computes p s) (hst : s ≤ t) :
    Computes p t := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  let q (i : ℕ) := if i < s then l i else 0
  refine ⟨q, ?_, k, hk.trans_le hst, by simpa [q, hk] using hout⟩
  intro u _
  by_cases hu : u < s
  · rcases hl u hu with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl ⟨v, by simpa [q, hu] using hv⟩
    · exact Or.inr (Or.inl ⟨a, by simpa [q, hu] using ha⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj,
        by simpa [q, hu, hi.trans hu, hj.trans hu] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj,
        by simpa [q, hu, hi.trans hu, hj.trans hu] using he⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [q, hu]⟩)

theorem computes_project (ψ : MvPolynomial W K →+* MvPolynomial V L)
    (hx : ∀ w, (∃ v, ψ (X w) = X v) ∨ ∃ c, ψ (X w) = C c)
    (hc : ∀ a, ∃ c, ψ (C a) = C c)
    {p : MvPolynomial W K} {s : ℕ} (hp : Computes p s) : Computes (ψ p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => ψ (l i), ?_, k, hk, congrArg ψ hout⟩
  intro t ht
  rcases hl t ht with ⟨w, hw⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · rcases hx w with ⟨v, hv⟩ | ⟨c, hc'⟩
    · exact Or.inl ⟨v, (congrArg ψ hw).trans hv⟩
    · exact Or.inr (Or.inl ⟨c, (congrArg ψ hw).trans hc'⟩)
  · obtain ⟨c, hc'⟩ := hc a
    exact Or.inr (Or.inl ⟨c, (congrArg ψ ha).trans hc'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [he]⟩))

theorem projection_degree (h : K →+* L) (ρ : W → MvPolynomial V L)
    (hρ : ∀ w, (ρ w).totalDegree ≤ 1) (p : MvPolynomial W K) :
    (eval₂Hom (C.comp h) ρ p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro d hd
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.comp_apply, totalDegree_C, zero_add]
  apply (totalDegree_finsetProd d.support _).trans
  calc
    _ ≤ ∑ v ∈ d.support, d v := by
      apply Finset.sum_le_sum
      intro v _
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d v) (hρ v))
    _ ≤ p.totalDegree := le_totalDegree hd

variable [Algebra K L] {s r : ℕ}

def specialize (θ : Fin s → L) : MvPolynomial (V ⊕ Fin s) K →+* MvPolynomial V L :=
  eval₂Hom (C.comp (algebraMap K L)) (Sum.elim X fun i => C (θ i))

def specializeFull (θ : Fin s → L) :
    MvPolynomial ((V ⊕ Fin s) ⊕ Fin r) K →+* MvPolynomial (V ⊕ Fin r) L :=
  eval₂Hom (C.comp (algebraMap K L))
    (Sum.elim (Sum.elim (fun v => X (.inl v)) (fun i => C (θ i))) (fun b => X (.inr b)))

def bits (R : Type) [Field R] {U : Type} (e : Fin r → Bool) :
    MvPolynomial (U ⊕ Fin r) R →ₐ[R] MvPolynomial U R :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

theorem specialize_bits_comm (θ : Fin s → L) (e : Fin r → Bool) :
    (specialize (V := V) (K := K) θ).comp (bits K e).toRingHom =
      (bits L e).toRingHom.comp (specializeFull θ) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [bits, specialize, specializeFull]
  · rintro ((v | i) | b)
    · simp [bits, specialize, specializeFull]
    · simp [bits, specialize, specializeFull]
    · cases h : e b <;> simp [bits, specialize, specializeFull, h]

theorem specialize_boolean_sum (θ : Fin s → L)
    (p : MvPolynomial ((V ⊕ Fin s) ⊕ Fin r) K) :
    specialize θ (∑ e : Fin r → Bool, bits K e p) =
      ∑ e : Fin r → Bool, bits L e (specializeFull θ p) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun e _ => DFunLike.congr_fun (specialize_bits_comm θ e) p

theorem specialize_degree (θ : Fin s → L) (p : MvPolynomial (V ⊕ Fin s) K) :
    (specialize θ p).totalDegree ≤ p.totalDegree := by
  apply projection_degree
  rintro (v | i) <;> simp

theorem specialize_computes (θ : Fin s → L) {p : MvPolynomial (V ⊕ Fin s) K}
    {m : ℕ} (hp : Computes p m) : Computes (specialize θ p) m := by
  apply computes_project _ _ _ hp
  · rintro (v | i)
    · exact Or.inl ⟨v, by simp [specialize]⟩
    · exact Or.inr ⟨θ i, by simp [specialize]⟩
  · intro a
    exact ⟨algebraMap K L a, by simp [specialize]⟩

def slotCost (d : ℕ) := 1+(d+1)*2
def tapeCost (s d : ℕ) := s*((d+1)*slotCost d) + (1+(d+1))

theorem budget_envelope (m : ℕ) :
    m+m ≤ 8*(m+1)^3 ∧ max 1 (m*m) ≤ 8*(m+1)^3 ∧ tapeCost m m ≤ 8*(m+1)^3 := by
  refine ⟨?_, max_le ?_ ?_, ?_⟩
  all_goals try unfold tapeCost slotCost
  all_goals ring_nf <;> omega

theorem succ_le_two_pow (a : ℕ) : a+1 ≤ 2^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

theorem polynomial_envelope (a c k : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, c*(n^a+a+1)^k ≤ n^A+A := by
  let A := c*(a+2)^k + (c+(a+1)*k)
  refine ⟨A, fun n => ?_⟩
  by_cases hn : 2 ≤ n
  · have hb (b : ℕ) : b+1 ≤ n^b :=
      (succ_le_two_pow b).trans (Nat.pow_le_pow_left hn b)
    have hm : n^a+a+1 ≤ n^(a+1) := calc
      _ ≤ n^a*2 := by have := hb a; omega
      _ ≤ n^a*n := Nat.mul_le_mul_left _ hn
      _ = _ := (pow_succ n a).symm
    have hc : c ≤ n^c := by have := hb c; omega
    calc
      _ ≤ n^c*(n^(a+1))^k := Nat.mul_le_mul hc (Nat.pow_le_pow_left hm k)
      _ = n^(c+(a+1)*k) := by rw [pow_add n c, pow_mul n (a+1) k]
      _ ≤ n^A := Nat.pow_le_pow_right (by omega) (by dsimp [A]; omega)
      _ ≤ _ := Nat.le_add_right _ _
  · have hsmall : n^a ≤ 1 := by
      simpa using Nat.pow_le_pow_left (show n ≤ 1 by omega) a
    calc
      _ ≤ c*(a+2)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ A := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_add_left _ _

theorem collapse_ascent_of_lift
    (liftOne : ∀ {U : Type} {b : ℕ} (m : ℕ) (p : MvPolynomial (U ⊕ Fin b) L),
      p.totalDegree ≤ m → Computes p m →
      ∃ (θ : Fin m → L) (G : MvPolynomial ((U ⊕ Fin m) ⊕ Fin b) K),
        specializeFull θ G = p ∧ G.totalDegree ≤ max 1 (m*m) ∧
          ∃ j ≤ tapeCost m m, Computes G j)
    (hK : VP K = VNP K) : VP L = VNP L := by
  classical
  apply Set.Subset.antisymm (vp_subset_vnp L)
  rintro f ⟨r, g, ⟨a, ha⟩, he⟩
  let m (n : ℕ) := n^a+a
  have lifts (n : ℕ) := liftOne (m n) (g n) (ha n).2.1 (ha n).2.2
  choose θ G h using lifts
  let B : Family K := {
    vars := fun n => f.vars n ⊕ Fin (m n)
    poly := fun n => ∑ e : Fin (r n) → Bool, bits K e (G n) }
  have hB : B ∈ VNP K := by
    obtain ⟨A, hA⟩ := polynomial_envelope a 8 3
    refine ⟨r, G, ⟨A, fun n => ?_⟩, fun _ => rfl⟩
    have hv : Fintype.card (f.vars n ⊕ Fin (r n)) ≤ m n := (ha n).1
    have hv' : Fintype.card (f.vars n) + r n ≤ m n := by simpa using hv
    have hv'' : Fintype.card ((f.vars n ⊕ Fin (m n)) ⊕ Fin (r n)) ≤ m n+m n := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    obtain ⟨j, hj, hc⟩ := (h n).2.2
    obtain ⟨h₁, h₂, h₃⟩ := budget_envelope (m n)
    exact ⟨hv''.trans (h₁.trans (hA n)), (h n).2.1.trans (h₂.trans (hA n)),
      computes_pad hc (hj.trans (h₃.trans (hA n)))⟩
  have hB' : B ∈ VP K := by rw [hK]; exact hB
  obtain ⟨b, hb⟩ := hB'
  refine ⟨b, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := hb n
  have hs : specialize (θ n) (B.poly n) = f.poly n := by
    change specialize (θ n) (∑ e : Fin (r n) → Bool, bits K e (G n)) = f.poly n
    rw [specialize_boolean_sum, (h n).1]
    exact (he n).symm
  have hv' : Fintype.card (f.vars n) + m n ≤ n^b+b := by simpa [B] using hv
  refine ⟨by omega, ?_, ?_⟩
  · rw [← hs]
    exact (specialize_degree _ _).trans hd
  · rw [← hs]
    exact specialize_computes _ hc

end
end Ascent



end Problem
