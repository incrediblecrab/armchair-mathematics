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

inductive GradientProductTower {R A : Type} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (B : Submodule R A) : ℕ → Submodule R A → Prop where
  | base : GradientProductTower B 0 B
  | step {m : ℕ} {W : Submodule R A} {a b : A}
      (prev : GradientProductTower B m W) (ha : a ∈ W) (hb : b ∈ W) :
      GradientProductTower B (m + 1) (W ⊔ Submodule.span R ({a * b} : Set A))

private theorem grad_adjoin {R A : Type} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {B W : Submodule R A} {m : ℕ} {a b : A}
    (h : GradientProductTower B m W) (ha : a ∈ W) (hb : b ∈ W) :
    ∃ T : Submodule R A, GradientProductTower B (m + 1) T ∧ W ≤ T ∧ a * b ∈ T := by
  refine ⟨_, GradientProductTower.step h ha hb, le_sup_left, ?_⟩
  exact (show Submodule.span R ({a * b} : Set A) ≤
      W ⊔ Submodule.span R ({a * b} : Set A) from le_sup_right)
    (Submodule.subset_span (by simp))

private def GradRow {R A I : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (L : Submodule R A) (d : ℕ → I → A) (k : ℕ) : Prop :=
  (∀ v, d k v = 0 ∨ d k v = 1) ∨
    ∃ i < k, ∃ j < k, ∃ a ∈ L, ∃ b ∈ L,
      ∀ v, d k v = a * d i v + b * d j v

private theorem grad_pullback {R A I : Type} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (B L : Submodule R A) (d : ℕ → I → A) (s : ℕ) :
    (∀ k < s, GradRow L d k) →
    ∀ {m : ℕ} {W : Submodule R A}, GradientProductTower B m W → L ≤ W →
      ∀ w : ℕ → A, (∀ j < s, w j ∈ W) →
        ∃ q ≤ m + 2 * s, ∃ T : Submodule R A, GradientProductTower B q T ∧ W ≤ T ∧
          ∀ v, (∑ j ∈ Finset.range s, w j * d j v) ∈ T := by
  classical
  induction s with
  | zero =>
    intro _ m W hW _ w _
    exact ⟨m, by omega, W, hW, le_rfl, fun _ => by simp⟩
  | succ k ih =>
    intro hg m W hW hLW w hw
    have hg' : ∀ j < k, GradRow L d j := fun j hj => hg j (by omega)
    have hwk := hw k (Nat.lt_succ_self k)
    rcases hg k (Nat.lt_succ_self k) with lit | ⟨i, hi, j, hj, a, ha, b, hb, hd⟩
    · obtain ⟨q, hq, T, hT, hWT, hsum⟩ :=
        ih hg' hW hLW w (fun j hj => hw j (by omega))
      refine ⟨q, by omega, T, hT, hWT, ?_⟩
      intro v
      rw [Finset.sum_range_succ]
      apply T.add_mem (hsum v)
      rcases lit v with hv | hv
      · simp [hv]
      · simpa only [hv, mul_one] using hWT hwk
    · obtain ⟨W₁, h₁, hW₁, hwa⟩ := grad_adjoin hW hwk (hLW ha)
      obtain ⟨W₂, h₂, h₁₂, hwb⟩ := grad_adjoin h₁ (hW₁ hwk) (hW₁ (hLW hb))
      let bump (u : ℕ → A) (t : ℕ) (c : A) (z : ℕ) :=
        u z + if z = t then c else 0
      have bump_sum (u : ℕ → A) (t : ℕ) (ht : t < k) (c : A) (v : I) :
          (∑ z ∈ Finset.range k, bump u t c z * d z v) =
            (∑ z ∈ Finset.range k, u z * d z v) + c * d t v := by
        simp [bump, add_mul, Finset.sum_add_distrib, ite_mul, ht]
      have bump_mem (u : ℕ → A) (hu : ∀ z < k, u z ∈ W₂)
          (t : ℕ) (c : A) (hc : c ∈ W₂) : ∀ z < k, bump u t c z ∈ W₂ := by
        intro z hz
        change u z + (if z = t then c else 0) ∈ W₂
        apply W₂.add_mem (hu z hz)
        split
        · exact hc
        · exact W₂.zero_mem
      let w' := bump (bump w i (w k * a)) j (w k * b)
      have hw' : ∀ z < k, w' z ∈ W₂ :=
        bump_mem _ (bump_mem w (fun z hz => h₁₂ (hW₁ (hw z (by omega))))
          i _ (h₁₂ hwa)) j _ hwb
      obtain ⟨q, hq, T, hT, h₂T, hsum⟩ :=
        ih hg' h₂ ((hLW.trans hW₁).trans h₁₂) w' hw'
      refine ⟨q, by omega, T, hT, (hW₁.trans h₁₂).trans h₂T, ?_⟩
      intro v
      have heq : (∑ z ∈ Finset.range (k + 1), w z * d z v) =
          ∑ z ∈ Finset.range k, w' z * d z v := by
        change _ = ∑ z ∈ Finset.range k,
          bump (bump w i (w k * a)) j (w k * b) z * d z v
        rw [Finset.sum_range_succ, bump_sum _ j hj _ v, bump_sum w i hi _ v, hd v]
        ring
      rw [heq]
      exact hsum v

/-- All specialized partial derivatives of an `s`-gate output belong to a
single tower of at most `3*s` products of available linear combinations.
The specialization is applied after differentiation, so it may set the
differentiated variables to zero. -/
theorem computes_specialized_gradient_tower {R V A : Type} [CommRing R] [CommRing A]
    [Algebra R A] [DecidableEq V] (φ : MvPolynomial V R →ₐ[R] A)
    (B : Submodule R A) (hX : ∀ v : V, φ (X v) ∈ B) (hC : ∀ c : R, φ (C c) ∈ B)
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) :
    ∃ q ≤ 3 * s, ∃ T : Submodule R A, GradientProductTower B q T ∧
      φ p ∈ T ∧ ∀ v, φ (MvPolynomial.pderiv v p) ∈ T := by
  classical
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  have pref : ∀ k : ℕ, k ≤ s →
      ∃ m ≤ k, ∃ W : Submodule R A, GradientProductTower B m W ∧ B ≤ W ∧
        ∀ j < k, φ (l j) ∈ W := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, le_rfl, B, .base, le_rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | succ k ih =>
      intro hks
      obtain ⟨m, hm, W, hW, hBW, hval⟩ := ih (by omega)
      have finish {n : ℕ} {T : Submodule R A} (hn : n ≤ k + 1)
          (hT : GradientProductTower B n T) (hWT : W ≤ T) (hlast : φ (l k) ∈ T) :
          ∃ m ≤ k + 1, ∃ W : Submodule R A, GradientProductTower B m W ∧ B ≤ W ∧
            ∀ j < k + 1, φ (l j) ∈ W := by
        refine ⟨n, hn, T, hT, hBW.trans hWT, ?_⟩
        intro j hj
        by_cases e : j = k
        · simpa only [e] using hlast
        · exact hWT (hval j (by omega))
      rcases hl k (by omega) with
        ⟨x, hx⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
      · apply finish (by omega : m ≤ k + 1) hW le_rfl
        simpa only [hx] using hBW (hX x)
      · apply finish (by omega : m ≤ k + 1) hW le_rfl
        simpa only [hc] using hBW (hC c)
      · apply finish (by omega : m ≤ k + 1) hW le_rfl
        simpa only [he, map_add] using W.add_mem (hval i hi) (hval j hj)
      · obtain ⟨T, hT, hWT, hab⟩ := grad_adjoin hW (hval i hi) (hval j hj)
        apply finish (by omega : m + 1 ≤ k + 1) hT hWT
        simpa only [he, map_mul] using hab
  obtain ⟨m, hm, W, hW, hBW, hval⟩ := pref s le_rfl
  have hone : (1 : A) ∈ W := hBW (by simpa using hC 1)
  let d (k : ℕ) (v : V) := φ (MvPolynomial.pderiv v (l k))
  have rows : ∀ k < s, GradRow W d k := by
    intro k hk
    rcases hl k hk with
      ⟨x, hx⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · left
      intro v
      by_cases e : v = x
      · subst x
        right
        first
        | simp [d, hx] <;> done
        | simp [d, hx, MvPolynomial.pderiv_X, Pi.single_apply]
      · left
        first
        | simp [d, hx, e, Ne.symm e] <;> done
        | simp [d, hx, MvPolynomial.pderiv_X, Pi.single_apply, e, Ne.symm e]
    · left
      intro v
      exact Or.inl (by simp [d, hc])
    · right
      refine ⟨i, hi, j, hj, 1, hone, 1, hone, ?_⟩
      intro v
      simp [d, he]
    · right
      refine ⟨i, hi, j, hj, φ (l j), hval j (lt_trans hj hk),
        φ (l i), hval i (lt_trans hi hk), ?_⟩
      intro v
      dsimp only [d]
      rw [he]
      first
      | rw [Derivation.leibniz] <;> simp only [smul_eq_mul, map_mul, map_add] <;> ring
      | simp only [MvPolynomial.pderiv_mul, map_add, map_mul] <;> ring
  let w (j : ℕ) : A := if j = o then 1 else 0
  have hw : ∀ j < s, w j ∈ W := by
    intro j _
    by_cases e : j = o
    · simpa [w, e] using hone
    · simp [w, e]
  obtain ⟨q, hq, T, hT, hWT, hsum⟩ :=
    grad_pullback B W d s rows hW le_rfl w hw
  refine ⟨q, by omega, T, hT, ?_, ?_⟩
  · simpa only [hout] using hWT (hval o ho)
  · intro v
    simpa [w, d, ite_mul, ho, hout] using hsum v



end Problem
