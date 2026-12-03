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

theorem exists_boolean_multilinear_extension_verifier
    {F V : Type} [Field F] {r s : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) (hp : Computes p s) :
    ∃ q : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F,
      Computes q (s + 16 * r + 2) ∧
      q.totalDegree ≤ p.totalDegree + 2 * r ∧
      ∀ e : Fin r → Bool,
        aeval (Sum.elim (X : V ⊕ Fin r → MvPolynomial (V ⊕ Fin r) F)
          (fun i => if e i then 1 else 0)) q =
        aeval (Sum.elim (fun v : V => (X (.inl v) : MvPolynomial (V ⊕ Fin r) F))
          (fun i => if e i then 1 else 0)) p *
          ∏ i : Fin r, (if e i then X (.inr i) else 1 - X (.inr i)) := by
  classical
  let W := (V ⊕ Fin r) ⊕ Fin r
  let A := MvPolynomial W F
  have leaf {z : A}
      (hz : (∃ v : W, z = X v) ∨ ∃ a : F, z = C a) : Computes z 1 := by
    refine ⟨fun _ => z, fun _ _ => ?_, 0, by decide, rfl⟩
    exact hz.elim Or.inl (fun h => Or.inr (Or.inl h))
  have cg (a : F) : Computes (C a : A) 1 := leaf (Or.inr ⟨a, rfl⟩)
  have xg (v : W) : Computes (X v : A) 1 := leaf (Or.inl ⟨v, rfl⟩)
  have join {u v : A} {n m : ℕ} (hu : Computes u n) (hv : Computes v m)
      (mult : Bool) : Computes (if mult then u * v else u + v) (n + m + 1) := by
    obtain ⟨l, hl, a, ha, hout⟩ := hu
    obtain ⟨g, hg, b, hb, gout⟩ := hv
    let L (t : ℕ) : A :=
      if t < n then l t else if t < n + m then g (t - n)
      else if mult then u * v else u + v
    have left (i : ℕ) (hi : i < n) : L i = l i := by simp [L, hi]
    have right (j : ℕ) (hj : j < m) : L (n + j) = g j := by
      simp [L, show ¬ n + j < n by omega, show n + j < n + m by omega]
    have last : L (n + m) = (if mult then u * v else u + v) := by
      simp [L, show ¬ n + m < n by omega]
    refine ⟨L, ?_, n + m, by omega, last⟩
    intro t ht
    by_cases h₁ : t < n
    · rw [left t h₁]
      rcases hl t h₁ with h | h | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
          simpa only [left i (hi.trans h₁), left j (hj.trans h₁)] using h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
          simpa only [left i (hi.trans h₁), left j (hj.trans h₁)] using h⟩))
    · by_cases h₂ : t < n + m
      · let d := t - n
        have hd : d < m := by dsimp [d]; omega
        have he : t = n + d := by dsimp [d]; omega
        rw [he, right d hd]
        rcases hg d hd with h | h | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨n + i, by omega, n + j, by omega, by
            simpa only [right i (hi.trans hd), right j (hj.trans hd)] using h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨n + i, by omega, n + j, by omega, by
            simpa only [right i (hi.trans hd), right j (hj.trans hd)] using h⟩))
      · have he : t = n + m := by omega
        subst t
        have hu' := (left a ha).trans hout
        have hv' := (right b hb).trans gout
        cases mult with
        | false =>
          exact Or.inr (Or.inr (Or.inl ⟨a, by omega, n + b, by omega, by
            rw [last, hu', hv'] <;> simp⟩))
        | true =>
          exact Or.inr (Or.inr (Or.inr ⟨a, by omega, n + b, by omega, by
            rw [last, hu', hv'] <;> simp⟩))
  have ag {u v : A} {n m : ℕ} (hu : Computes u n) (hv : Computes v m) :
      Computes (u + v) (n + m + 1) := join hu hv false
  have mg {u v : A} {n m : ℕ} (hu : Computes u n) (hv : Computes v m) :
      Computes (u * v) (n + m + 1) := join hu hv true
  let y (i : Fin r) : A := X (.inl (.inr i))
  let b (i : Fin r) : A := X (.inr i)
  let compl (z : A) : A := C (1 : F) + C (-1 : F) * z
  let factor (i : Fin r) := y i * b i + compl (y i) * compl (b i)
  have complG {z : A} (hz : Computes z 1) : Computes (compl z) 5 :=
    ag (cg 1) (mg (cg (-1)) hz)
  have factorG (i : Fin r) : Computes (factor i) 15 :=
    ag (mg (xg (.inl (.inr i))) (xg (.inr i)))
      (mg (complG (xg (.inl (.inr i)))) (complG (xg (.inr i))))
  have md (u v : A) : (u * v).totalDegree ≤ u.totalDegree + v.totalDegree := by
    first | exact MvPolynomial.totalDegree_mul _ _ | exact MvPolynomial.totalDegree_mul_le _ _
  have ad (u v : A) : (u + v).totalDegree ≤ max u.totalDegree v.totalDegree := by
    first | exact MvPolynomial.totalDegree_add _ _ | exact MvPolynomial.totalDegree_add_le _ _
  have complD {z : A} (hz : z.totalDegree ≤ 1) : (compl z).totalDegree ≤ 1 := by
    apply (ad _ _).trans
    apply max_le
    · simp
    · exact (md _ _).trans (by simpa using hz)
  have factorD (i : Fin r) : (factor i).totalDegree ≤ 2 := by
    have hy : (y i).totalDegree ≤ 1 := by simp [y]
    have hb : (b i).totalDegree ≤ 1 := by simp [b]
    exact (ad _ _).trans (max_le ((md _ _).trans (Nat.add_le_add hy hb))
      ((md _ _).trans (Nat.add_le_add (complD hy) (complD hb))))
  have prodBounds (t : Finset (Fin r)) :
      Computes (∏ i ∈ t, factor i) (1 + 16 * t.card) ∧
      (∏ i ∈ t, factor i).totalDegree ≤ 2 * t.card := by
    induction t using Finset.induction_on with
    | empty =>
      simpa using (show Computes (1 : A) 1 ∧ (1 : A).totalDegree ≤ 0 from
        ⟨by simpa using cg 1, by simp⟩)
    | @insert i t hi ih =>
      have hcard : (insert i t).card = t.card + 1 := by simp [hi]
      simp only [Finset.prod_insert hi, hcard]
      constructor
      · convert mg (factorG i) ih.1 using 1 <;> omega
      · exact (md _ _).trans (by have h := factorD i; have h' := ih.2; omega)
  let emb : V ⊕ Fin r → W := Sum.elim (fun v => .inl (.inl v)) Sum.inr
  obtain ⟨hG, hD⟩ := prodBounds Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hG hD
  refine ⟨rename emb p * ∏ i, factor i, ?_, ?_, ?_⟩
  · convert mg (computes_rename emb hp) hG using 1 <;> omega
  · exact (md _ _).trans (Nat.add_le_add (MvPolynomial.totalDegree_rename_le _ _) hD)
  · intro e
    let plug : W → MvPolynomial (V ⊕ Fin r) F :=
      Sum.elim (X : V ⊕ Fin r → MvPolynomial (V ⊕ Fin r) F)
        (fun i : Fin r => if e i then 1 else 0)
    let args : V ⊕ Fin r → MvPolynomial (V ⊕ Fin r) F :=
      Sum.elim (fun v : V => X (.inl v)) (fun i => if e i then 1 else 0)
    let φ : A →ₐ[F] MvPolynomial (V ⊕ Fin r) F := aeval plug
    let ψ : MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial (V ⊕ Fin r) F := aeval args
    have φX (j : W) : φ (X j) = plug j := by
      change aeval plug (X j : MvPolynomial W F) = plug j
      simp only [MvPolynomial.aeval_X]
    have ψX (j : V ⊕ Fin r) : ψ (X j) = args j := by
      change aeval args (X j : MvPolynomial (V ⊕ Fin r) F) = args j
      simp only [MvPolynomial.aeval_X]
    have hcomp : φ.comp (rename emb) = ψ := by
      apply MvPolynomial.algHom_ext
      intro j
      change φ (rename emb (X j)) = ψ (X j)
      rw [MvPolynomial.rename_X, φX, ψX] <;> cases j <;> rfl
    have hp' : φ (rename emb p) = ψ p := DFunLike.congr_fun hcomp p
    have hy' (i : Fin r) : φ (y i) = X (.inr i) := φX (.inl (.inr i))
    have hb' (i : Fin r) : φ (b i) = (if e i then 1 else 0) := φX (.inr i)
    have hcompl (z : A) : φ (compl z) = 1 - φ z := by
      simp only [compl, map_add, map_mul, map_neg, map_one, neg_one_mul, sub_eq_add_neg]
    change φ (rename emb p * ∏ i, factor i) = ψ p * _
    rw [map_mul, hp', map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    calc
      φ (factor i) =
          φ (y i) * φ (b i) + φ (compl (y i)) * φ (compl (b i)) := by
            simp only [factor, map_add, map_mul]
      _ = _ := by
        simp only [hcompl, hy', hb']
        cases h : e i <;> simp [h]



end Problem
