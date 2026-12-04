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

namespace BorderCube

noncomputable def pos {A : Type} [CommRing A] {r : ℕ}
    (s : Finset (Fin r)) (z : Fin r → A) : A :=
  ∏ i ∈ s, z i

noncomputable def neg {A : Type} [CommRing A] {r : ℕ}
    (s : Finset (Fin r)) (z : Fin r → A) : A :=
  ∏ i ∈ (Finset.univ \ s), (1 - z i)

private theorem cube_entry (F : Type) [Field F] {r : ℕ}
    (s t : Finset (Fin r)) (hc : s.card = t.card) :
    (∑ w : Fin r → Bool, pos s (fun i => if w i then (1 : F) else 0) *
      neg t (fun i => if w i then (1 : F) else 0)) =
      if s = t then 1 else 0 := by
  classical
  let bit (w : Fin r → Bool) (i : Fin r) : F := if w i then 1 else 0
  let v : Fin r → Bool := fun i => decide (i ∈ s)
  change (∑ w : Fin r → Bool, pos s (bit w) * neg t (bit w)) = _
  have nz (w : Fin r → Bool) (hw : pos s (bit w) * neg t (bit w) ≠ 0) :
      s = t ∧ w = v := by
    have hs (i : Fin r) (hi : i ∈ s) : w i = true := by
      cases h : w i with
      | true => rfl
      | false =>
        exfalso
        apply hw
        have h0 : pos s (bit w) = 0 := by
          unfold pos
          exact Finset.prod_eq_zero hi (by simp [bit, h])
        rw [h0, zero_mul]
    have ht (i : Fin r) (hi : i ∉ t) : w i = false := by
      cases h : w i with
      | false => rfl
      | true =>
        exfalso
        apply hw
        have hi' : i ∈ (Finset.univ \ t) := by simp [hi]
        have h0 : neg t (bit w) = 0 := by
          unfold neg
          exact Finset.prod_eq_zero hi' (by simp [bit, h])
        rw [h0, mul_zero]
    have hsub : s ⊆ t := by
      intro i hi
      by_contra hn
      have hh := (hs i hi).symm.trans (ht i hn)
      cases hh
    have he : s = t := Finset.eq_of_subset_of_card_le hsub (le_of_eq hc.symm)
    refine ⟨he, ?_⟩
    funext i
    by_cases hi : i ∈ s
    · simp [v, hi, hs i hi]
    · have hi' : i ∉ t := by rwa [← he]
      simp [v, hi, ht i hi']
  rw [Finset.sum_eq_single v]
  · by_cases h : s = t
    · subst t
      rw [if_pos rfl]
      have hp : pos s (bit v) = 1 := by
        unfold pos
        apply Finset.prod_eq_one
        intro i hi
        simp [bit, v, hi]
      have hn : neg s (bit v) = 1 := by
        unfold neg
        apply Finset.prod_eq_one
        intro i hi
        have hi' : i ∉ s := (Finset.mem_sdiff.mp hi).2
        simp [bit, v, hi']
      rw [hp, hn, one_mul]
    · rw [if_neg h]
      by_contra hh
      exact h (nz v hh).1
  · intro w _ hw
    by_contra hh
    exact hw (nz w hh).2
  · simp

private theorem dimension_of_specialized_pairing
    {R F K A J : Type} [CommRing R] [Field F] [Field K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] [Fintype J] [DecidableEq J]
    (sp : R →+* F) (inc : R →+* K) (hinj : Function.Injective inc)
    (u v : J → A) (readout : A →ₗ[K] K)
    (h : ∀ i j : J, ∃ c : R, inc c = readout (u i * v j) ∧
      sp c = if i = j then 1 else 0) :
    Fintype.card J ≤ Module.finrank K A := by
  classical
  choose c hc hsp using h
  let B : Matrix J J R := Matrix.of c
  let N : Matrix J J K := B.map inc
  have hb : B.map sp = (1 : Matrix J J F) := by
    ext i j
    change sp (c i j) = _
    rw [hsp i j]
    by_cases he : i = j <;> simp [Matrix.one_apply, he]
  have spdet : sp B.det = (B.map sp).det := by
    first | exact sp.map_det B | exact?
  have incdet : inc B.det = N.det := by
    first | exact inc.map_det B | exact?
  have hnz : B.det ≠ 0 := by
    intro hz
    exact zero_ne_one (calc
      (0 : F) = sp B.det := by rw [hz, map_zero]
      _ = (B.map sp).det := spdet
      _ = 1 := by rw [hb, Matrix.det_one])
  have hunit : IsUnit N.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact hnz (hinj (incdet.trans (hz.trans (map_zero inc).symm)))
  have hind : LinearIndependent K u := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha d
    let H : Matrix J J K := Matrix.of (fun _ j => a j)
    have hHN : H * N = 0 := by
      ext i t
      change (∑ j, a j * inc (c j t)) = 0
      simp only [hc]
      calc
        _ = readout ((∑ j, a j • u j) * v t) := by
          simp [Finset.sum_mul, smul_mul_assoc, smul_eq_mul]
        _ = 0 := by rw [ha, zero_mul, map_zero]
    have hI : N * N⁻¹ = 1 := by
      first | exact Matrix.mul_nonsing_inv N hunit | exact?
    have hH : H = 0 := by
      calc
        H = H * (N * N⁻¹) := by rw [hI, mul_one]
        _ = (H * N) * N⁻¹ := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hHN, zero_mul]
    exact congrArg (fun G : Matrix J J K => G d d) hH
  exact hind.fintype_card_le_finrank

-- Only the readout values must specialize; the sites and weights may have poles.
-- Each tested product has total degree r: k positive and r-k negative factors.
theorem degree_r_border_probe_bound
    {R F K A : Type} [CommRing R] [Field F] [Field K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] {r k : ℕ}
    (sp : R →+* F) (inc : R →+* K) (hinj : Function.Injective inc)
    (z : Fin r → A) (readout : A →ₗ[K] K)
    (hexact : ∀ s t : Finset (Fin r), s.card = k → t.card = k →
      ∃ c : R, inc c = readout (pos s z * neg t z) ∧
        sp c = ∑ w : Fin r → Bool, pos s (fun i => if w i then (1 : F) else 0) *
          neg t (fun i => if w i then (1 : F) else 0)) :
    r.choose k ≤ Module.finrank K A := by
  classical
  let E := (Finset.univ : Finset (Fin r)).powersetCard k
  let u (s : ↥E) := pos s.val z
  let v (t : ↥E) := neg t.val z
  have h (s t : ↥E) : ∃ c : R, inc c = readout (u s * v t) ∧
      sp c = if s = t then 1 else 0 := by
    have hs : s.val.card = k := (Finset.mem_powersetCard.mp s.property).2
    have ht : t.val.card = k := (Finset.mem_powersetCard.mp t.property).2
    obtain ⟨c, hinc, hsp⟩ := hexact s.val t.val hs ht
    refine ⟨c, hinc, ?_⟩
    have heq : s.val = t.val ↔ s = t := ⟨Subtype.ext, congrArg Subtype.val⟩
    simpa only [heq] using hsp.trans (cube_entry F s.val t.val (hs.trans ht.symm))
  have bound := dimension_of_specialized_pairing sp inc hinj u v readout h
  simpa [E, Finset.card_powersetCard] using bound

end BorderCube



end Problem
