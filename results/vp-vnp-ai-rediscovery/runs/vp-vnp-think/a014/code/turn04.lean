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

open scoped Pointwise

inductive GradientProductTower {R A : Type} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (B : Submodule R A) : ℕ → Submodule R A → Prop where
  | base : GradientProductTower B 0 B
  | step {m : ℕ} {W : Submodule R A} {a b : A}
      (prev : GradientProductTower B m W) (ha : a ∈ W) (hb : b ∈ W) :
      GradientProductTower B (m + 1) (W ⊔ Submodule.span R ({a * b} : Set A))

namespace PowerGrid

private theorem adjoin {R A : Type} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {B W : Submodule R A} {m : ℕ} {a b : A}
    (h : GradientProductTower B m W) (ha : a ∈ W) (hb : b ∈ W) :
    ∃ T : Submodule R A, GradientProductTower B (m + 1) T ∧ W ≤ T ∧ a * b ∈ T := by
  refine ⟨_, GradientProductTower.step h ha hb, le_sup_left, ?_⟩
  exact (show Submodule.span R ({a * b} : Set A) ≤
      W ⊔ Submodule.span R ({a * b} : Set A) from le_sup_right)
    (Submodule.subset_span (by simp))

private def Row {R A I : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (L : Submodule R A) (d : ℕ → I → A) (k : ℕ) : Prop :=
  (∀ v, d k v = 0 ∨ d k v = 1) ∨
    ∃ i < k, ∃ j < k, ∃ a ∈ L, ∃ b ∈ L,
      ∀ v, d k v = a * d i v + b * d j v

private theorem pullback {R A I : Type} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (B L : Submodule R A) (d : ℕ → I → A) (s : ℕ) :
    (∀ k < s, Row L d k) →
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
    have hg' : ∀ j < k, Row L d j := fun j hj => hg j (by omega)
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
    · obtain ⟨W₁, h₁, hW₁, hwa⟩ := adjoin hW hwk (hLW ha)
      obtain ⟨W₂, h₂, h₁₂, hwb⟩ := adjoin h₁ (hW₁ hwk) (hW₁ (hLW hb))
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

private theorem grad {R V A : Type} [CommRing R] [CommRing A]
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
      · obtain ⟨T, hT, hWT, hab⟩ := adjoin hW (hval i hi) (hval j hj)
        apply finish (by omega : m + 1 ≤ k + 1) hT hWT
        simpa only [he, map_mul] using hab
  obtain ⟨m, hm, W, hW, hBW, hval⟩ := pref s le_rfl
  have hone : (1 : A) ∈ W := hBW (by simpa using hC 1)
  let d (k : ℕ) (v : V) := φ (MvPolynomial.pderiv v (l k))
  have rows : ∀ k < s, Row W d k := by
    intro k hk
    rcases hl k hk with
      ⟨x, hx⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · left
      intro v
      by_cases e : v = x
      · subst x
        right
        simp [d, hx]
      · left
        simp [d, hx, Ne.symm e]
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
      rw [he, Derivation.leibniz]
      simp only [smul_eq_mul, map_mul, map_add]
      ring
  let w (j : ℕ) : A := if j = o then 1 else 0
  have hw : ∀ j < s, w j ∈ W := by
    intro j _
    by_cases e : j = o
    · simpa [w, e] using hone
    · simp [w, e]
  obtain ⟨q, hq, T, hT, hWT, hsum⟩ := pullback B W d s rows hW le_rfl w hw
  refine ⟨q, by omega, T, hT, ?_, ?_⟩
  · simpa only [hout] using hWT (hval o ho)
  · intro v
    simpa [w, d, ite_mul, ho, hout] using hsum v

private theorem overlap {K A : Type} [Field K] [AddCommGroup A] [Module K A]
    (P Q D : Submodule K A) [FiniteDimensional K P] [FiniteDimensional K Q]
    (μ : A →ₗ[K] A) (hDQ : D ≤ Q) (hDP : ∀ x ∈ D, μ x ∈ P) :
    FiniteDimensional K ↥(P ⊔ Q.map μ) ∧
      Module.finrank K ↥(P ⊔ Q.map μ) + Module.finrank K D ≤
        Module.finrank K P + Module.finrank K Q := by
  let g : P × Q →ₗ[K] A :=
    P.subtype.comp (LinearMap.fst K P Q) +
      μ.comp (Q.subtype.comp (LinearMap.snd K P Q))
  have hr : LinearMap.range g = P ⊔ Q.map μ := by
    ext x
    constructor
    · rintro ⟨⟨u, v⟩, rfl⟩
      exact Submodule.mem_sup.mpr ⟨_, u.property, _, ⟨_, v.property, rfl⟩, rfl⟩
    · intro hx
      obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  let f : D →ₗ[K] P :=
    (μ.comp D.subtype).codRestrict P (fun x => hDP x x.property)
  let j : D →ₗ[K] P × Q := (-f).prod (Submodule.inclusion hDQ)
  let i : D →ₗ[K] LinearMap.ker g := j.codRestrict _ (fun x => by
    change -μ (x : A) + μ (x : A) = 0
    simp)
  have hi : Function.Injective i := by
    intro x y h
    exact Subtype.ext (congrArg (fun t : LinearMap.ker g => (t.val.2 : A)) h)
  refine ⟨by rw [← hr]; infer_instance, ?_⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  have he := g.finrank_range_add_finrank_ker
  have hprod : Module.finrank K (P × Q) = Module.finrank K P + Module.finrank K Q :=
    Module.finrank_prod
  rw [hr, hprod] at he
  omega

private def hull {K A : Type} [Field K] [AddCommGroup A] [Module K A]
    (H : ℕ → Submodule K A) (μ : A →ₗ[K] A) : ℕ → Submodule K A
  | 0 => H 0
  | n + 1 => H (n + 1) ⊔ (hull H μ n).map μ

private theorem le_hull {K A : Type} [Field K] [AddCommGroup A] [Module K A]
    (H : ℕ → Submodule K A) (μ : A →ₗ[K] A) (n : ℕ) : H n ≤ hull H μ n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_sup_left

private theorem hull_dim {K A : Type} [Field K] [AddCommGroup A] [Module K A]
    (H : ℕ → Submodule K A) (μ : A →ₗ[K] A)
    (hfin : ∀ n, FiniteDimensional K (H n)) (hmono : ∀ n, H n ≤ H (n + 1))
    (hμ : ∀ n, ∀ x ∈ H n, μ x ∈ H (n + 2)) (n : ℕ) :
    FiniteDimensional K (hull H μ (n + 1)) ∧
      Module.finrank K (hull H μ (n + 1)) ≤
        Module.finrank K (H (n + 1)) + Module.finrank K (H n) := by
  induction n with
  | zero =>
    letI := hfin 0
    letI := hfin 1
    obtain ⟨hf, hd⟩ := overlap (H 1) (H 0) ⊥ μ bot_le (by
      intro x hx
      have hx' : x = 0 := by simpa using hx
      simp [hx'])
    refine ⟨hf, ?_⟩
    change Module.finrank K ↥(H 1 ⊔ (H 0).map μ) ≤
      Module.finrank K (H 1) + Module.finrank K (H 0)
    omega
  | succ n ih =>
    obtain ⟨hf, hd⟩ := ih
    letI := hf
    letI := hfin (n + 2)
    obtain ⟨hf', hd'⟩ := overlap (H (n + 2)) (hull H μ (n + 1)) (H n) μ
      ((hmono n).trans (le_hull H μ _)) (hμ n)
    change Module.finrank K (hull H μ (n + 2)) + Module.finrank K (H n) ≤
      Module.finrank K (H (n + 2)) + Module.finrank K (hull H μ (n + 1)) at hd'
    refine ⟨hf', ?_⟩
    change Module.finrank K (hull H μ (n + 2)) ≤
      Module.finrank K (H (n + 2)) + Module.finrank K (H (n + 1))
    omega

private theorem one_product {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (W : Submodule K A) (hone : (1 : A) ∈ W) (a b : A) (ha : a ∈ W) (hb : b ∈ W)
    (hfin : ∀ n : ℕ, FiniteDimensional K ↥(W ^ n)) (n : ℕ) :
    FiniteDimensional K ↥((W ⊔ Submodule.span K ({a * b} : Set A)) ^ n) ∧
      Module.finrank K ↥((W ⊔ Submodule.span K ({a * b} : Set A)) ^ n) ≤
        2 * Module.finrank K ↥(W ^ n) := by
  let H (k : ℕ) : Submodule K A := W ^ k
  let U := W ⊔ Submodule.span K ({a * b} : Set A)
  let μ : A →ₗ[K] A :=
    { toFun := fun x => (a * b) * x
      map_add' := mul_add _
      map_smul' := fun c x => by simp [Algebra.smul_def, mul_left_comm] }
  have hμ (x : A) : μ x = (a * b) * x := rfl
  let E := hull H μ
  have hWE (k : ℕ) : W ^ k ≤ E k := le_hull H μ k
  have shift (k : ℕ) {x : A} (hx : x ∈ E k) : μ x ∈ E (k + 1) :=
    (show (E k).map μ ≤ E (k + 1) from le_sup_right) ⟨_, hx, rfl⟩
  have hm (k : ℕ) : H k ≤ H (k + 1) := by
    intro x hx
    change x ∈ W ^ (k + 1)
    rw [pow_succ]
    simpa only [mul_one] using Submodule.mul_mem_mul hx hone
  have hmμ (k : ℕ) (x : A) (hx : x ∈ H k) : μ x ∈ H (k + 2) := by
    change (a * b) * x ∈ W ^ (k + 2)
    rw [pow_succ, pow_succ]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      Submodule.mul_mem_mul (Submodule.mul_mem_mul hx ha) hb
  have rightW : ∀ k : ℕ, ∀ {x y : A}, x ∈ E k → y ∈ W → x * y ∈ E (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro x y hx hy
      apply hWE 1
      rw [show (1 : ℕ) = 0 + 1 by rfl, pow_succ]
      exact Submodule.mul_mem_mul (show x ∈ W ^ 0 from hx) hy
    | succ k ih =>
      intro x y hx hy
      change x ∈ H (k + 1) ⊔ (E k).map μ at hx
      obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      rw [add_mul]
      apply (E _).add_mem
      · apply hWE
        rw [pow_succ]
        exact Submodule.mul_mem_mul hu hy
      · simpa only [hμ, mul_assoc] using shift (k + 1) (ih hv hy)
  have cover : ∀ k : ℕ, U ^ k ≤ E k := by
    intro k
    induction k with
    | zero => simp [E, hull, H]
    | succ k ih =>
      rw [pow_succ]
      apply Submodule.mul_le.mpr
      intro x hx y hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [mul_add]
      apply (E _).add_mem (rightW k (ih hx) hu)
      simpa only [hμ, Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm] using
        (E (k + 1)).smul_mem c (shift k (ih hx))
  have dims (k : ℕ) : FiniteDimensional K (E k) ∧
      Module.finrank K (E k) ≤ 2 * Module.finrank K (H k) := by
    cases k with
    | zero => exact ⟨hfin 0, by change Module.finrank K (H 0) ≤ _; omega⟩
    | succ k =>
      obtain ⟨hf, hd⟩ := hull_dim H μ hfin hm hmμ k
      letI := hfin (k + 1)
      have hi : Function.Injective (Submodule.inclusion (hm k)) := by
        intro x y h
        exact Subtype.ext (congrArg (fun z : H (k + 1) => (z : A)) h)
      have hle := LinearMap.finrank_le_finrank_of_injective hi
      refine ⟨hf, ?_⟩
      change Module.finrank K (hull H μ (k + 1)) ≤ 2 * Module.finrank K (H (k + 1))
      omega
  obtain ⟨hf, hd⟩ := dims n
  letI := hf
  let i := Submodule.inclusion (cover n)
  have hi : Function.Injective i := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : E n => (z : A)) h)
  exact ⟨FiniteDimensional.of_injective i hi,
    (LinearMap.finrank_le_finrank_of_injective hi).trans hd⟩

private theorem tower_bound {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {B W : Submodule K A} {q : ℕ} (h : GradientProductTower B q W)
    (h1 : (1 : A) ∈ B) (hf : ∀ t : ℕ, FiniteDimensional K ↥(B ^ t)) :
    B ≤ W ∧ ∀ t : ℕ, FiniteDimensional K ↥(W ^ t) ∧
      Module.finrank K ↥(W ^ t) ≤ 2 ^ q * Module.finrank K ↥(B ^ t) := by
  induction h with
  | base => exact ⟨le_rfl, fun t => ⟨hf t, by simp⟩⟩
  | @step m W a b prev ha hb ih =>
    obtain ⟨hBW, hp⟩ := ih
    refine ⟨hBW.trans le_sup_left, fun t => ?_⟩
    obtain ⟨hf', he⟩ := one_product W (hBW h1) a b ha hb (fun j => (hp j).1) t
    refine ⟨hf', he.trans ?_⟩
    calc
      _ ≤ 2 * (2 ^ m * Module.finrank K ↥(B ^ t)) :=
        Nat.mul_le_mul_left 2 (hp t).2
      _ = _ := by rw [pow_succ]; ring

private theorem exponential_wins (M N : ℕ) : ∃ k : ℕ, (k * M + 1) ^ N < 2 ^ k := by
  have lin (u : ℕ) : u + 1 ≤ 2 ^ u := by
    induction u with
    | zero => decide
    | succ u ih => rw [pow_succ]; omega
  let u := M + N + 2
  let b := u + u + 4
  have hM : M + 1 ≤ 2 ^ u := (show M + 1 ≤ u + 1 by dsimp [u]; omega).trans (lin u)
  have hN : N ≤ u := by dsimp [u]; omega
  have hb : 1 ≤ (2 : ℕ) ^ b := by positivity
  have hbase : 2 ^ b * M + 1 ≤ 2 ^ (b + u) := calc
    _ ≤ 2 ^ b * M + 2 ^ b := Nat.add_le_add_left hb _
    _ = 2 ^ b * (M + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ 2 ^ b * 2 ^ u := Nat.mul_le_mul_left _ hM
    _ = 2 ^ (b + u) := (pow_add (2 : ℕ) b u).symm
  have hexp : (b + u) * N < 2 ^ b := by
    calc
      _ ≤ (b + u) * u := Nat.mul_le_mul_left _ hN
      _ < ((u + 1) * (u + 1)) * 16 := by dsimp only [b]; nlinarith
      _ ≤ (2 ^ u * 2 ^ u) * 16 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (lin u) (lin u))
      _ = _ := by simp only [b, pow_add]; ring
  refine ⟨2 ^ b, ?_⟩
  calc
    _ ≤ (2 ^ (b + u)) ^ N := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((b + u) * N) := (pow_mul _ _ _).symm
    _ < 2 ^ (2 ^ b) := by
      first | exact Nat.pow_lt_pow_right (by decide) hexp | exact pow_lt_pow_right₀ (by decide) hexp

private theorem multiplicity (g : ℕ → ℕ) (B D L N : ℕ)
    (hB : 0 < B) (h0 : 1 ≤ g 0) (hup : ∀ t, g t ≤ (t + 1) ^ N)
    (hshift : ∀ t, D * g t ≤ B * g (t + L)) : D ≤ B := by
  by_contra! hDB
  have step (t : ℕ) : (B + 1) * g t ≤ B * g (t + L) :=
    (Nat.mul_le_mul_right _ (show B + 1 ≤ D from hDB)).trans (hshift t)
  have cancel {x y : ℕ} (h : B * x ≤ B * y) : x ≤ y := by
    by_contra! hc
    have h' := Nat.mul_le_mul_left B (show y + 1 ≤ x from hc)
    nlinarith
  have climb (t k : ℕ) : B * g t + k * g t ≤ B * g (t + k * L) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hi := cancel (show B * g t ≤ B * g (t + k * L) by omega)
      have hs := step (t + k * L)
      rw [show t + (k + 1) * L = t + k * L + L by ring]
      nlinarith only [hi, ih, hs]
  have dbl (t : ℕ) : 2 * g t ≤ g (t + B * L) := by
    apply cancel
    nlinarith only [climb t B]
  have grow (j : ℕ) : 2 ^ j ≤ g (j * (B * L)) := by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      rw [pow_succ, Nat.succ_mul]
      have h := dbl (j * (B * L))
      omega
  obtain ⟨j, hj⟩ := exponential_wins (B * L) N
  exact (Nat.not_lt_of_ge ((grow j).trans (hup _))) hj

private abbrev Grid (n t : ℕ) :=
  {e : Fin n → Fin (t + 1) // ∑ i, (e i).val ≤ t}

private def wrap {n t : ℕ} (e : Fin n → ℕ) (h : ∑ i, e i ≤ t) : Grid n t :=
  ⟨fun i => ⟨e i, Nat.lt_succ_of_le ((Finset.single_le_sum
    (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)).trans h)⟩, h⟩

private def word {A : Type} [CommMonoid A] {n : ℕ} (x : Fin n → A)
    (e : Fin n → ℕ) : A := ∏ i, x i ^ e i

private def layer (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (x : Fin n → A) (t : ℕ) : Submodule K A :=
  Submodule.span K (Set.range fun e : Grid n t => word x (fun i => (e.val i).val))

private theorem mem_layer {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {n t : ℕ} (x : Fin n → A) (e : Fin n → ℕ) (he : ∑ i, e i ≤ t) :
    word x e ∈ layer K x t :=
  Submodule.subset_span ⟨wrap e he, rfl⟩

private theorem layer_mul {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (x : Fin n → A) (t u : ℕ) :
    layer K x t * layer K x u ≤ layer K x (t + u) := by
  classical
  unfold layer
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  have h := mem_layer (K := K) x (fun i => (a.val i).val + (b.val i).val)
    (t := t + u) (by rw [Finset.sum_add_distrib]; exact Nat.add_le_add a.property b.property)
  simpa only [word, pow_add, Finset.prod_mul_distrib] using h

private def affine (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (x : Fin n → A) : Submodule K A :=
  Submodule.span K (insert 1 (Set.range x))

private theorem affine_layer {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (x : Fin n → A) (t : ℕ) : affine K x ^ t ≤ layer K x t := by
  classical
  have hone (k : ℕ) : (1 : A) ∈ layer K x k := by
    simpa [word] using (mem_layer (K := K) x (fun _ => 0) (t := k) (by simp))
  have hgen : affine K x ≤ layer K x 1 := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨i, rfl⟩
    · exact hone 1
    · let e (j : Fin n) := if j = i then 1 else 0
      have h : word x e = x i := by
        unfold word
        rw [Finset.prod_eq_single i]
        · simp [e]
        · intro j _ hji
          simp [e, hji]
        · simp
      rw [← h]
      exact mem_layer x e (by simp [e])
  induction t with
  | zero =>
    rw [pow_zero]
    first
    | exact Submodule.one_le.mpr (hone 0)
    | simpa [Submodule.one_eq_span] using hone 0
    | change Submodule.span K ({1} : Set A) ≤ _
      simpa using hone 0
    | have := hone 0; exact?
  | succ t ih =>
    rw [pow_succ]
    apply Submodule.mul_le.mpr
    intro a ha b hb
    exact layer_mul x t 1 (Submodule.mul_mem_mul (ih ha) (hgen hb))

private noncomputable def combine {K A J : Type} [Field K] [AddCommGroup A] [Module K A]
    [Fintype J] (v : J → A) : (J → K) →ₗ[K] A where
  toFun c := ∑ i, c i • v i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, smul_smul]

private theorem affine_dim {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (x : Fin n → A) (t : ℕ) :
    FiniteDimensional K ↥(affine K x ^ t) ∧
      Module.finrank K ↥(affine K x ^ t) ≤ Fintype.card (Grid n t) := by
  classical
  let f (e : Grid n t) := word x (fun i => (e.val i).val)
  let g := combine (K := K) f
  have hs : layer K x t ≤ g.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨fun i => if i = j then 1 else 0, ?_⟩
    change (∑ i, (if i = j then (1 : K) else 0) • f i) = f j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [h]
    · simp
  let inc := Submodule.inclusion ((affine_layer x t).trans hs)
  have hi : Function.Injective inc := by
    intro a b hab
    exact Subtype.ext (congrArg (fun z : g.range => (z : A)) hab)
  refine ⟨FiniteDimensional.of_injective inc hi,
    (LinearMap.finrank_le_finrank_of_injective hi).trans ?_⟩
  have he := g.finrank_range_add_finrank_ker
  have hdom : Module.finrank K (Grid n t → K) = Fintype.card (Grid n t) := by
    first | simp | exact?
  rw [hdom] at he
  omega

private theorem unit_mem {K A : Type} [Field K] [CommRing A] [Algebra K A] :
    (1 : A) ∈ (1 : Submodule K A) := by
  first
  | exact Submodule.one_mem_one
  | exact Submodule.one_le.mp le_rfl
  | simp
  | exact?

private theorem pow_mem {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (W : Submodule K A) {x : A} (hx : x ∈ W) (k : ℕ) : x ^ k ∈ W ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using (unit_mem (K := K) (A := A))
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Submodule.mul_mem_mul ih hx

private theorem word_mem {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (W : Submodule K A) (x : Fin n → A) (hx : ∀ i, x i ∈ W)
    (e : Fin n → ℕ) : word x e ∈ W ^ (∑ i, e i) := by
  classical
  have aux (s : Finset (Fin n)) : (∏ i ∈ s, x i ^ e i) ∈ W ^ (∑ i ∈ s, e i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (unit_mem (K := K) (A := A))
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
      exact Submodule.mul_mem_mul (pow_mem W (hx i) _) ih
  exact aux Finset.univ

private theorem powers_mono {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (W : Submodule K A) (h1 : (1 : A) ∈ W) {i j : ℕ} (h : i ≤ j) : W ^ i ≤ W ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  intro z hz
  rw [pow_add]
  simpa only [one_pow, mul_one] using Submodule.mul_mem_mul hz (pow_mem W h1 k)

private theorem grid_copies {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {n d : ℕ} (hd : 0 < d) (x : Fin n → A)
    (hfree : LinearIndependent K (word x)) (W : Submodule K A) (h1 : (1 : A) ∈ W)
    (hx : ∀ i, x i ∈ W) (hpow : ∀ i, x i ^ d ∈ W) (t : ℕ)
    [FiniteDimensional K ↥(W ^ (t + n * d))] :
    d ^ n * Fintype.card (Grid n t) ≤ Module.finrank K ↥(W ^ (t + n * d)) := by
  classical
  let J := (Fin n → Fin d) × Grid n t
  let enc (z : J) (i : Fin n) := d * (z.2.val i).val + (z.1 i).val
  have hinj : Function.Injective enc := by
    rintro ⟨a, e⟩ ⟨b, f⟩ h
    have he (i : Fin n) : d * (e.val i).val + (a i).val =
        d * (f.val i).val + (b i).val := congrFun h i
    have hab : a = b := by
      funext i
      apply Fin.ext
      have hh := congrArg (fun k : ℕ => k % d) (he i)
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (a i).isLt, Nat.mod_eq_of_lt (b i).isLt] using hh
    subst b
    apply Prod.ext rfl
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel (he i))
  have hm (z : J) : word x (enc z) ∈ W ^ (t + n * d) := by
    have hr : (∑ i, (z.1 i).val) ≤ n * d := calc
      _ ≤ ∑ _ : Fin n, d := Finset.sum_le_sum fun i _ => (z.1 i).isLt.le
      _ = _ := by simp
    apply powers_mono W h1 (Nat.add_le_add z.2.property hr)
    rw [pow_add]
    simpa only [enc, word, pow_add, pow_mul, Finset.prod_mul_distrib] using
      Submodule.mul_mem_mul (word_mem W (fun i => x i ^ d) hpow (fun i => (z.2.val i).val))
        (word_mem W x hx (fun i => (z.1 i).val))
  let v (z : J) : ↥(W ^ (t + n * d)) := ⟨word x (enc z), hm z⟩
  have hlin : LinearIndependent K ((W ^ (t + n * d)).subtype ∘ v) := hfree.comp enc hinj
  have hv : LinearIndependent K v := by
    first
    | exact LinearIndependent.of_comp (W ^ (t + n * d)).subtype hlin
    | exact hlin.of_comp (W ^ (t + n * d)).subtype
    | exact?
  have hcard : Fintype.card J ≤ Module.finrank K ↥(W ^ (t + n * d)) := by
    first | exact hv.fintype_card_le_finrank | exact?
  simpa [J] using hcard

private theorem x_free (K : Type) [Field K] (n : ℕ) :
    LinearIndependent K (word (X : Fin n → MvPolynomial (Fin n) K)) := by
  classical
  let vec (e : Fin n → ℕ) : Fin n →₀ ℕ := ∑ i, Finsupp.single i (e i)
  have hv (e : Fin n → ℕ) (i : Fin n) : vec e i = e i := by
    simp [vec, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hi : Function.Injective vec := by
    intro a b h
    funext i
    rw [← hv a i, h, hv]
  have hm : LinearIndependent K
      (fun m : Fin n →₀ ℕ => (monomial m (1 : K) : MvPolynomial (Fin n) K)) := by
    first
    | simpa using (MvPolynomial.basisMonomials (Fin n) K).linearIndependent
    | simpa using (MvPolynomial.basisMonomials K (Fin n)).linearIndependent
    | exact?
    | rw [linearIndependent_iff']
      intro s c h i hi
      have hh := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff i) h
      first
      | simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hi, mul_ite, ite_mul] using hh
      | simpa [MvPolynomial.coeff_monomial, hi, mul_ite, ite_mul] using hh
  have he (e : Fin n → ℕ) (s : Finset (Fin n)) :
      (∏ i ∈ s, (X i : MvPolynomial (Fin n) K) ^ e i) =
        monomial (∑ i ∈ s, Finsupp.single i (e i)) 1 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      rfl
    | insert i s hi ih =>
      have hp : (X i : MvPolynomial (Fin n) K) ^ e i = monomial (Finsupp.single i (e i)) 1 := by
        first | exact MvPolynomial.X_pow_eq_monomial _ _ | exact?
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, hp, MvPolynomial.monomial_mul]
      simp
  have hw : word (X : Fin n → MvPolynomial (Fin n) K) =
      (fun m : Fin n →₀ ℕ => monomial m (1 : K)) ∘ vec :=
    funext fun e => he e Finset.univ
  rw [hw]
  exact hm.comp vec hi

/-- This lower bound does not require separability, a characteristic
assumption, or an algebraic closure. -/
theorem computes_diagonal_power_sum_lower {K : Type} [Field K] (n d s : ℕ)
    (hd : 0 < d)
    (hc : Computes (∑ i : Fin n,
      (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) K) ^ d * X (Sum.inr i)) s) :
    d ^ n ≤ 2 ^ (3 * s) := by
  classical
  let A := MvPolynomial (Fin n) K
  let x : Fin n → A := X
  let B := affine K x
  let φ : MvPolynomial (Fin n ⊕ Fin n) K →ₐ[K] A :=
    aeval (Sum.elim x (fun _ => 0))
  have h1 : (1 : A) ∈ B := Submodule.subset_span (Set.mem_insert _ _)
  have hx (i : Fin n) : x i ∈ B :=
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hv (i : Fin n ⊕ Fin n) : φ (X i) ∈ B := by
    cases i with
    | inl i => simpa [φ] using hx i
    | inr i => simp [φ]
  have hC (c : K) : φ (C c) ∈ B := by
    simpa [φ, Algebra.smul_def] using B.smul_mem c h1
  obtain ⟨q, hq, W, hW, _, hgrad⟩ := grad φ B hv hC hc
  have hbase (t : ℕ) : FiniteDimensional K ↥(B ^ t) ∧
      Module.finrank K ↥(B ^ t) ≤ Fintype.card (Grid n t) := affine_dim x t
  obtain ⟨hBW, hdim⟩ := tower_bound hW h1 (fun t => (hbase t).1)
  have hxd (i : Fin n) : x i ^ d ∈ W := by
    have hh := hgrad (Sum.inr i)
    have hterm (j : Fin n) :
        φ (MvPolynomial.pderiv (Sum.inr i)
          ((X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin n) K) ^ d * X (Sum.inr j))) =
          if j = i then x j ^ d else 0 := by
      by_cases hj : j = i
      · subst j
        simp [φ, Derivation.leibniz, smul_eq_mul]
      · simp [φ, Derivation.leibniz, smul_eq_mul, hj, Ne.symm hj]
    simpa only [map_sum, hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hh
  have hmult : d ^ n ≤ 2 ^ q := by
    apply multiplicity (fun t => Fintype.card (Grid n t)) (2 ^ q) (d ^ n) (n * d) n
    · positivity
    · letI : Nonempty (Grid n 0) := ⟨wrap (fun _ => 0) (by simp)⟩
      exact Fintype.card_pos
    · intro t
      have h : Fintype.card (Grid n t) ≤ Fintype.card (Fin n → Fin (t + 1)) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      simpa using h
    · intro t
      letI := (hdim (t + n * d)).1
      exact (grid_copies hd x (x_free K n) W (hBW h1) (fun i => hBW (hx i)) hxd t).trans
        (((hdim _).2).trans (Nat.mul_le_mul_left _ (hbase _).2))
  exact hmult.trans (Nat.pow_le_pow_right (by decide) hq)

end PowerGrid



end Problem
