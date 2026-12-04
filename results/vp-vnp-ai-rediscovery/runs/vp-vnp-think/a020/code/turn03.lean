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

namespace AdaptiveCube

-- The program sees the scaled answers X * y i, including at its query sites.
noncomputable def path {F I : Type} [Field F]
    (q : MvPolynomial I (Polynomial F)) (y : I → Polynomial F) : Polynomial F :=
  MvPolynomial.eval (fun i => y i * Polynomial.X) q

private def coord {F I : Type} [Field F] (i : I) : (I → F) →ₗ[F] F where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem firstJet {F I : Type} [Field F] (q : MvPolynomial I (Polynomial F)) :
    ∃ c b : F, ∃ l : (I → F) →ₗ[F] F, ∀ y : I → Polynomial F,
      (path q y).coeff 0 = c ∧
      (path q y).coeff 1 = b + l (fun i => (y i).coeff 0) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a =>
      exact ⟨a.coeff 0, a.coeff 1, 0, fun y => by simp [path]⟩
  | add p q ip iq =>
      obtain ⟨c, b, l, hl⟩ := ip
      obtain ⟨c', b', l', hl'⟩ := iq
      refine ⟨c + c', b + b', l + l', fun y => ?_⟩
      have ha : path (p + q) y = path p y + path q y := by
        simp only [path, map_add]
      constructor
      · simp only [ha, Polynomial.coeff_add, (hl y).1, (hl' y).1]
      · simp only [ha, Polynomial.coeff_add, (hl y).2, (hl' y).2, LinearMap.add_apply]
        abel
  | mul_X p i ip =>
      obtain ⟨c, b, l, hl⟩ := ip
      refine ⟨0, 0, c • coord i, fun y => ?_⟩
      have hm : path (p * X i) y = (path p y * y i) * Polynomial.X := by
        simp [path, mul_assoc]
      constructor
      · simp [hm]
      · rw [hm]
        change ((_ * Polynomial.X).coeff (0 + 1)) = _
        rw [Polynomial.coeff_mul_X]
        simp [Polynomial.coeff_mul, (hl y).1, coord]

noncomputable def corner {R : Type} [CommRing R] {r : ℕ}
    (e : Fin r → Bool) (x : Fin r → R) : R :=
  ∏ i, if e i then x i else 1 - x i

private theorem map_corner {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {r : ℕ} (e : Fin r → Bool) (x : Fin r → R) :
    f (corner e x) = corner e (fun i => f (x i)) := by
  classical
  unfold corner
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases hi : e i <;> simp [hi]

private theorem corner_bit {F : Type} [Field F] {r : ℕ} (e w : Fin r → Bool) :
    corner e (fun i => if w i then (1 : F) else 0) = if e = w then 1 else 0 := by
  classical
  unfold corner
  by_cases h : e = w
  · subst w
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i _
    cases hi : e i <;> simp [hi]
  · rw [if_neg h]
    have hn : ¬ ∀ i, e i = w i := fun hall => h (funext hall)
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases he : e i <;> cases hw : w i <;> simp_all

noncomputable def pairSum (F : Type) [Field F] {r : ℕ} (e d : Fin r → Bool) : F :=
  ∑ w : Fin r → Bool, corner e (fun i => if w i then (1 : F) else 0) *
    corner d (fun i => if w i then (1 : F) else 0)

private theorem pairSum_eq (F : Type) [Field F] {r : ℕ} (e d : Fin r → Bool) :
    pairSum F e d = if e = d then 1 else 0 := by
  classical
  simp only [pairSum, corner_bit]
  rw [Finset.sum_eq_single e]
  · by_cases h : e = d
    · subst d
      simp
    · simp [h, Ne.symm h]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem adaptive_probe_lower_bound {F : Type} [Field F] {r m : ℕ}
    (sites : Fin m → Fin r → MvPolynomial (Fin m) (Polynomial F))
    (num den : MvPolynomial (Fin m) (Polynomial F))
    (hzero : path num 0 = 0) (hden : (path den 0).coeff 0 ≠ 0)
    (hexact : ∀ e d : Fin r → Bool, ∃ y : Fin m → Polynomial F,
      (∀ j, y j = corner e (fun i => path (sites j i) y) *
        corner d (fun i => path (sites j i) y)) ∧
      path num y = (Polynomial.C (pairSum F e d) * path den y) * Polynomial.X) :
    2 ^ r ≤ m := by
  classical
  have fixed (p : MvPolynomial (Fin m) (Polynomial F)) (y : Fin m → Polynomial F) :
      (path p y).coeff 0 = (path p 0).coeff 0 := by
    obtain ⟨_, _, _, h⟩ := firstJet p
    exact (h y).1.trans (h 0).1.symm
  obtain ⟨_, b, l, hl⟩ := firstJet num
  have hb : b = 0 := by
    have hv : (fun i : Fin m => ((0 : Fin m → Polynomial F) i).coeff 0) = 0 := by
      funext i
      simp
    have h := (hl 0).2
    rw [hzero, hv, map_zero, add_zero] at h
    simpa using h.symm
  let D : F := (path den 0).coeff 0
  let z (j : Fin m) (i : Fin r) : F := (path (sites j i) 0).coeff 0
  let L (e : Fin r → Bool) (j : Fin m) : F := corner e (z j)
  have gram (e d : Fin r → Bool) :
      l (L e * L d) = if e = d then D else 0 := by
    obtain ⟨y, hy, hout⟩ := hexact e d
    let cc : Polynomial F →+* F := Polynomial.constantCoeff
    have hv (j : Fin m) : (y j).coeff 0 = (L e * L d) j := by
      have hx : (fun i => cc (path (sites j i) y)) = z j :=
        funext fun i => fixed (sites j i) y
      change cc (y j) = corner e (z j) * corner d (z j)
      simp only [hy j, map_mul, map_corner, hx]
    have hc : ((Polynomial.C (pairSum F e d) * path den y) * Polynomial.X).coeff 1 =
        pairSum F e d * D := by
      change ((_ * Polynomial.X).coeff (0 + 1)) = _
      rw [Polynomial.coeff_mul_X]
      simp [Polynomial.coeff_mul, fixed den y, D]
    have h := (hl y).2
    rw [hout, hc, funext hv, hb, zero_add] at h
    rw [← h, pairSum_eq]
    by_cases he : e = d <;> simp [he]
  have hind : LinearIndependent F L := by
    apply Fintype.linearIndependent_iff.mpr
    intro k hk d
    have h : k d * D = 0 := by
      calc
        k d * D = ∑ i, k i * l (L i * L d) := by simp [gram, mul_ite]
        _ = l ((∑ i, k i • L i) * L d) := by
          simp [Finset.sum_mul, smul_mul_assoc, smul_eq_mul]
        _ = 0 := by rw [hk, zero_mul, map_zero]
    exact (mul_eq_zero.mp h).resolve_right hden
  simpa using hind.fintype_card_le_finrank

end AdaptiveCube



end Problem
