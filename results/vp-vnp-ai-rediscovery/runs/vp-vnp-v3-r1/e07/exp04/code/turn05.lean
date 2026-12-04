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

section
variable {K V : Type} [Field K]

noncomputable def bpCoord (K : Type) [Field K] (s : Finset V) : Ideal (MvPolynomial V K) :=
  Ideal.span (X '' (s : Set V))

noncomputable def bpKill (K : Type) [Field K] (s : Finset V) :
    MvPolynomial V K →ₐ[K] MvPolynomial V K := by
  classical
  exact aeval (fun v => if v ∈ s then 0 else X v)

theorem bpCoord_eq_ker (s : Finset V) :
    bpCoord K s = RingHom.ker (bpKill K s).toRingHom := by
  classical
  let q := Ideal.Quotient.mkₐ K (bpCoord K s)
  have he : q.comp (bpKill K s) = q := by
    ext1 v
    by_cases hv : v ∈ s
    · have hq : q (X v) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span ⟨v, hv, rfl⟩)
      simp [bpKill, hv, hq]
    · simp [bpKill, hv]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change bpKill K s (X v) = 0
    simpa [bpKill] using hv
  · intro p hp
    change bpKill K s p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← he, AlgHom.comp_apply, hp, map_zero]

theorem bpCoord_height [Fintype V] (s : Finset V) :
    (s.card : ℕ∞) ≤ (bpCoord K s).height := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    letI : (bpCoord K s).IsPrime := by rw [bpCoord_eq_ker]; apply RingHom.ker_isPrime
    letI : (bpCoord K (insert v s)).IsPrime := by rw [bpCoord_eq_ker]; apply RingHom.ker_isPrime
    have hlt : bpCoord K s < bpCoord K (insert v s) := by
      apply lt_of_le_of_ne
      · exact Ideal.span_mono (Set.image_mono (by intro x hx; exact Finset.mem_insert_of_mem hx))
      · intro he
        have hx : X v ∈ bpCoord K (insert v s) :=
          Ideal.subset_span ⟨v, Finset.mem_insert_self _ _, rfl⟩
        rw [← he, bpCoord_eq_ker] at hx
        change bpKill K s (X v) = 0 at hx
        simp [bpKill, hv] at hx
    rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    exact (add_le_add ih (le_refl (1 : ℕ∞))).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

noncomputable def bpTerm (K : Type) [Field K] {h : ℕ} (i : Fin h) :
    MvPolynomial (Fin h × Fin 4) K :=
  X (i, 0) * X (i, 1) * X (i, 2) * X (i, 3)

noncomputable def bpQuart (K : Type) [Field K] (h : ℕ) :
    MvPolynomial (Fin h × Fin 4) K := ∑ i, bpTerm K i

theorem bpQuart_deriv {h : ℕ} (i : Fin h) (j : Fin 4) :
    pderiv (i,j) (bpQuart K h) = pderiv (i,j) (bpTerm K i) := by
  classical
  rw [bpQuart, map_sum]
  apply Finset.sum_eq_single i
  · intro k _ hk
    simp [bpTerm, pderiv_mul, pderiv_X, Pi.single_apply, hk, Ne.symm hk]
  · simp

theorem bpQuart_two {h : ℕ} (p : Ideal (MvPolynomial (Fin h × Fin 4) K))
    (hp : p.IsPrime) (hg : ∀ i j, pderiv (i,j) (bpQuart K h) ∈ p) (i : Fin h) :
    ∃ a b : Fin 4, a ≠ b ∧ X (i,a) ∈ p ∧ X (i,b) ∈ p := by
  classical
  have hex (j : Fin 4) : ∃ k : Fin 4, k ≠ j ∧ X (i,k) ∈ p := by
    have hh := hg i j
    rw [bpQuart_deriv] at hh
    fin_cases j <;>
      simp +decide [bpTerm, pderiv_mul, pderiv_X, Pi.single_apply,
        hp.mul_mem_iff_mem_or_mem, or_assoc] at hh <;>
      rcases hh with ha | ha | ha <;>
      first | exact ⟨0, by decide, ha⟩ | exact ⟨1, by decide, ha⟩
            | exact ⟨2, by decide, ha⟩ | exact ⟨3, by decide, ha⟩
  obtain ⟨a, _, ha⟩ := hex 0
  obtain ⟨b, hba, hb⟩ := hex a
  exact ⟨a, b, Ne.symm hba, ha, hb⟩

theorem bpQuart_height {h : ℕ} (p : Ideal (MvPolynomial (Fin h × Fin 4) K))
    (hp : p.IsPrime) (hg : ∀ i j, pderiv (i,j) (bpQuart K h) ∈ p) :
    ((h * 2 : ℕ) : ℕ∞) ≤ p.height := by
  classical
  choose a b hab ha hb using bpQuart_two p hp hg
  let f (z : Fin h × Bool) : Fin h × Fin 4 := (z.1, if z.2 then a z.1 else b z.1)
  have hf : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    have hij : i = j := congrArg Prod.fst he
    subst j
    have hs := congrArg Prod.snd he
    cases u <;> cases v <;> first | rfl | simp [f, hab i, Ne.symm (hab i)] at hs
  let s := Finset.univ.image f
  have hc : s.card = h * 2 := by simp [s, Finset.card_image_of_injective _ hf]
  have hle : bpCoord K s ≤ p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨⟨i,t⟩, _, rfl⟩ := Finset.mem_image.mp (show v ∈ Finset.univ.image f from hv)
    cases t
    · exact hb i
    · exact ha i
  rw [← hc]
  exact (bpCoord_height (K := K) s).trans (Ideal.height_mono hle)

theorem bpQuart_product_lb {h t : ℕ}
    (u w : Fin t → MvPolynomial (Fin h × Fin 4) K)
    (hu : ∀ k, constantCoeff (u k) = 0) (hw : ∀ k, constantCoeff (w k) = 0)
    (he : bpQuart K h = ∑ k, u k * w k) : h ≤ t := by
  classical
  let g (z : Fin t × Bool) := if z.2 then u z.1 else w z.1
  let s := Finset.univ.image g
  let I : Ideal (MvPolynomial (Fin h × Fin 4) K) := Ideal.span (s : Set _)
  have hm (k : Fin t) (b : Bool) : g (k,b) ∈ I :=
    Ideal.subset_span (show g (k,b) ∈ s from Finset.mem_image.mpr ⟨(k,b), Finset.mem_univ _, rfl⟩)
  let c := (constantCoeff : MvPolynomial (Fin h × Fin 4) K →+* K)
  have hle : I ≤ RingHom.ker c := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨⟨k,b⟩, _, rfl⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image g from hx)
    cases b
    · exact hw k
    · exact hu k
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_isPrime c).ne_top hle
  obtain ⟨⟨p,hp⟩⟩ := Ideal.nonempty_minimalPrimes hI
  have hpP : p.IsPrime := hp.1.1
  have hIp : I ≤ p := hp.1.2
  have hgrad (i : Fin h) (j : Fin 4) : pderiv (i,j) (bpQuart K h) ∈ p := by
    rw [he, map_sum]
    apply p.sum_mem
    intro k _
    rw [pderiv_mul]
    exact p.add_mem (p.mul_mem_left _ (hIp (hm k false))) (p.mul_mem_right _ (hIp (hm k true)))
  have hub : p.height ≤ (s.card : ℕ∞) := by
    simpa using Ideal.height_le_card_of_mem_minimalPrimes_span s.finite_toSet hp
  have hc : h * 2 ≤ s.card := ENat.coe_le_coe.mp ((bpQuart_height p hpP hgrad).trans hub)
  have hs : s.card ≤ t * 2 := by
    calc
      _ ≤ (Finset.univ : Finset (Fin t × Bool)).card := Finset.card_image_le
      _ = _ := by simp
  omega
end



end Problem
