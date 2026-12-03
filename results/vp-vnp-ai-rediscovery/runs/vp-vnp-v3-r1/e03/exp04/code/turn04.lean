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

noncomputable section

section
variable {F E V I : Type} [Field F] [Field E] [Algebra F E] [Fintype I]

def polyCoord (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E) :
    MvPolynomial V F := ∑ m ∈ p.support, monomial m (b.coord i (p.coeff m))

theorem coeff_polyCoord (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E)
    (m : V →₀ ℕ) : (polyCoord b i p).coeff m = b.coord i (p.coeff m) := by
  classical
  by_cases hm : m ∈ p.support
  · simp [polyCoord, coeff_monomial, hm]
  · have h0 : p.coeff m = 0 := by simpa only [mem_support_iff, not_not] using hm
    simp [polyCoord, coeff_monomial, hm, h0]

def assembleCoords (b : Module.Basis I F E) (u : I → MvPolynomial V F) :
    MvPolynomial V E := ∑ i, C (b i) * map (algebraMap F E) (u i)

theorem assemble_polyCoord (b : Module.Basis I F E) (p : MvPolynomial V E) :
    assembleCoords b (fun i => polyCoord b i p) = p := by
  classical
  apply MvPolynomial.ext
  intro m
  simpa [assembleCoords, coeff_sum, coeff_C_mul, coeff_map, coeff_polyCoord,
    Module.Basis.coord_apply, Algebra.smul_def, mul_comm] using b.sum_repr (p.coeff m)

theorem polyCoord_sum (b : Module.Basis I F E) (i : I) {J : Type} (t : Finset J)
    (p : J → MvPolynomial V E) :
    polyCoord b i (∑ j ∈ t, p j) = ∑ j ∈ t, polyCoord b i (p j) := by
  apply MvPolynomial.ext
  intro m
  simp [coeff_polyCoord]

theorem polyCoord_add (b : Module.Basis I F E) (i : I) (p q : MvPolynomial V E) :
    polyCoord b i (p + q) = polyCoord b i p + polyCoord b i q := by
  ext m
  simp [coeff_polyCoord]

theorem polyCoord_C_mul_map (b : Module.Basis I F E) (i : I) (z : E)
    (p : MvPolynomial V F) :
    polyCoord b i (C z * map (algebraMap F E) p) = C (b.coord i z) * p := by
  apply MvPolynomial.ext
  intro m
  have h : z * algebraMap F E (p.coeff m) = p.coeff m • z := by
    rw [Algebra.smul_def, mul_comm]
  rw [coeff_polyCoord, coeff_C_mul, coeff_map, h, map_smul, smul_eq_mul, coeff_C_mul, mul_comm]

theorem polyCoord_X (b : Module.Basis I F E) (i : I) (v : V) :
    polyCoord b i (X v) = C (b.coord i 1) * X v := by
  simpa using polyCoord_C_mul_map b i 1 (X v : MvPolynomial V F)

theorem polyCoord_C (b : Module.Basis I F E) (i : I) (z : E) :
    polyCoord b i (C z : MvPolynomial V E) = C (b.coord i z) := by
  simpa using polyCoord_C_mul_map b i z (1 : MvPolynomial V F)

theorem polyCoord_mul (b : Module.Basis I F E) (i : I) (p q : MvPolynomial V E) :
    polyCoord b i (p*q) = ∑ j, ∑ k, C (b.coord i (b j * b k)) *
      (polyCoord b j p * polyCoord b k q) := by
  let u := fun j => polyCoord b j p
  let v := fun k => polyCoord b k q
  have h : p*q = ∑ j, ∑ k, C (b j * b k) * map (algebraMap F E) (u j * v k) := by
    calc
      _ = assembleCoords b u * assembleCoords b v := by simp [u, v, assemble_polyCoord]
      _ = _ := by
        unfold assembleCoords
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [map_mul]
        ring
  rw [h]
  simp only [u, v, polyCoord_sum, polyCoord_C_mul_map]

theorem totalDegree_polyCoord_le (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E) :
    (polyCoord b i p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_le_of_support_subset
  intro m hm
  rw [mem_support_iff, coeff_polyCoord] at hm
  rw [mem_support_iff]
  exact fun h => hm (by rw [h, map_zero])
end

section
variable {R V : Type} [CommSemiring R]

inductive Ready (S : Set (MvPolynomial V R)) : MvPolynomial V R → Prop
  | var (v : V) : Ready S (X v)
  | con (c : R) : Ready S (C c)
  | plus {p q} : p ∈ S → q ∈ S → Ready S (p + q)
  | times {p q} : p ∈ S → q ∈ S → Ready S (p * q)

theorem Ready.enlarge {S T : Set (MvPolynomial V R)} (h : S ⊆ T)
    {p} (hp : Ready S p) : Ready T p := by
  cases hp with
  | var v => exact .var v
  | con c => exact .con c
  | plus hp hq => exact .plus (h hp) (h hq)
  | times hp hq => exact .times (h hp) (h hq)

structure GateBank (V R : Type) [CommSemiring R] where
  size : ℕ
  line : ℕ → MvPolynomial V R
  legal : ∀ k < size, Ready {p | ∃ j < k, line j = p} (line k)

namespace GateBank

def seen (b : GateBank V R) : Set (MvPolynomial V R) :=
  {p | ∃ j < b.size, b.line j = p}

def empty : GateBank V R := ⟨0, fun _ => 0, by simp⟩

def push (b : GateBank V R) (p : MvPolynomial V R) (h : Ready b.seen p) : GateBank V R where
  size := b.size + 1
  line := fun j => if j < b.size then b.line j else p
  legal := by
    intro k hk
    by_cases hlt : k < b.size
    · rw [if_pos hlt]
      apply (b.legal k hlt).enlarge
      rintro q ⟨j, hj, he⟩
      exact ⟨j, hj, by simpa [hj.trans hlt] using he⟩
    · have heq : k = b.size := by omega
      subst k
      simp only [lt_irrefl, if_false]
      apply h.enlarge
      rintro q ⟨j, hj, he⟩
      exact ⟨j, hj, by simpa [hj] using he⟩

def Grow (b : GateBank V R) (fuel : ℕ) (Q : GateBank V R → Prop) : Prop :=
  ∃ c : GateBank V R, c.size ≤ b.size + fuel ∧ b.seen ⊆ c.seen ∧ Q c

theorem grow_one (b : GateBank V R) {p : MvPolynomial V R} (h : Ready b.seen p) :
    b.Grow 1 (fun c => p ∈ c.seen) := by
  refine ⟨b.push p h, le_rfl, ?_, b.size, Nat.lt_succ_self _, ?_⟩
  · rintro q ⟨j, hj, he⟩
    exact ⟨j, Nat.lt_succ_of_lt hj, by simpa [push, hj] using he⟩
  · simp [push]

theorem grow_weaken {b : GateBank V R} {n m : ℕ} {P Q : GateBank V R → Prop}
    (h : b.Grow n P) (hle : n ≤ m) (hi : ∀ c, P c → Q c) : b.Grow m Q := by
  obtain ⟨c, hc, hs, hp⟩ := h
  exact ⟨c, by omega, hs, hi c hp⟩

theorem grow_bind {b : GateBank V R} {n m : ℕ} {P Q : GateBank V R → Prop}
    (h : b.Grow n P) (next : ∀ c, b.seen ⊆ c.seen → P c → c.Grow m Q) :
    b.Grow (n+m) Q := by
  obtain ⟨c, hc, hs, hp⟩ := h
  obtain ⟨d, hd, ht, hq⟩ := next c hs hp
  exact ⟨d, by omega, hs.trans ht, hq⟩

theorem grow_all {J : Type} (b : GateBank V R) (t : Finset J) (p : J → MvPolynomial V R)
    (n : ℕ) (h : ∀ j ∈ t, ∀ c : GateBank V R, b.seen ⊆ c.seen →
      c.Grow n (fun d => p j ∈ d.seen)) :
    b.Grow (t.card * n) (fun d => ∀ j ∈ t, p j ∈ d.seen) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨b, by simp, fun _ hx => hx, by simp⟩
  | @insert j t hj ih =>
    obtain ⟨c, hc, hbc, ht⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨d, hd, hcd, hp⟩ := h j (Finset.mem_insert_self ..) c hbc
    refine ⟨d, ?_, hbc.trans hcd, ?_⟩
    · rw [Finset.card_insert_of_notMem hj, Nat.add_mul]
      omega
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hp
      · exact hcd (ht i hi)

theorem grow_sum {J : Type} (b : GateBank V R) (t : Finset J) (p : J → MvPolynomial V R)
    (n : ℕ) (h : ∀ j ∈ t, ∀ c : GateBank V R, b.seen ⊆ c.seen →
      c.Grow n (fun d => p j ∈ d.seen)) :
    b.Grow (1 + t.card * (n+1)) (fun d => (∑ i ∈ t, p i) ∈ d.seen) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using b.grow_one (.con 0)
  | @insert j t hj ih =>
    obtain ⟨c, hc, hbc, ht⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨d, hd, hcd, hp⟩ := h j (Finset.mem_insert_self ..) c hbc
    obtain ⟨e, he, hde, hsum⟩ := d.grow_one (.plus hp (hcd ht))
    refine ⟨e, ?_, hbc.trans (hcd.trans hde), ?_⟩
    · rw [Finset.card_insert_of_notMem hj, Nat.add_mul]
      omega
    · simpa [Finset.sum_insert hj] using hsum

theorem computes_seen (b : GateBank V R) {p : MvPolynomial V R} {s : ℕ}
    (hs : b.size ≤ s) (hp : p ∈ b.seen) : Computes p s := by
  obtain ⟨i, hi, he⟩ := hp
  let l := fun j => if j < b.size then b.line j else C (0 : R)
  refine ⟨l, ?_, i, hi.trans_le hs, by simpa [l, hi] using he⟩
  intro k hk
  by_cases h : k < b.size
  · change (∃ v, l k = X v) ∨ _
    simp only [l, if_pos h]
    have hready := b.legal k h
    generalize hval : b.line k = q at hready ⊢
    cases hready with
    | var v => exact Or.inl ⟨v, rfl⟩
    | con c => exact Or.inr (Or.inl ⟨c, rfl⟩)
    | plus ha hb =>
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj', rfl⟩ := hb
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj', by simp [hi.trans h, hj'.trans h]⟩))
    | times ha hb =>
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj', rfl⟩ := hb
      exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj', by simp [hi.trans h, hj'.trans h]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [l, h]⟩)

theorem grow_simulation {A W I : Type} [CommSemiring A]
    (out : I → MvPolynomial W A → MvPolynomial V R) (B : ℕ)
    (step : ∀ (c : GateBank V R) (S : Set (MvPolynomial W A)),
      (∀ p ∈ S, ∀ i, out i p ∈ c.seen) → ∀ p, Ready S p →
        c.Grow B (fun d => ∀ i, out i p ∈ d.seen))
    (b : GateBank V R) {p : MvPolynomial W A} {s : ℕ} (hp : Computes p s) :
    b.Grow (s*B) (fun c => ∀ i, out i p ∈ c.seen) := by
  obtain ⟨l, hl, o, ho, rfl⟩ := hp
  have hr (j : ℕ) (hj : j < s) : Ready {p | ∃ i < j, l i = p} (l j) := by
    rcases hl j hj with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨k, hk, t, ht, h⟩ | ⟨k, hk, t, ht, h⟩
    · rw [hv]; exact .var _
    · rw [ha]; exact .con _
    · rw [h]; exact .plus ⟨k,hk,rfl⟩ ⟨t,ht,rfl⟩
    · rw [h]; exact .times ⟨k,hk,rfl⟩ ⟨t,ht,rfl⟩
  have aux (k : ℕ) : k ≤ s → b.Grow (k*B) (fun c => ∀ j < k, ∀ i, out i (l j) ∈ c.seen) := by
    induction k with
    | zero => exact fun _ => ⟨b, by simp, fun _ h => h, by simp⟩
    | succ k ih =>
      intro hk
      rw [Nat.succ_mul]
      apply grow_bind (ih (by omega))
      intro c _ hc
      obtain ⟨d, hd, hcd, hnew⟩ := step c _ (by rintro _ ⟨j,hj,rfl⟩; exact hc j hj) _ (hr k hk)
      refine ⟨d, hd, hcd, ?_⟩
      intro j hj i
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact hcd (hc j h i)
      · exact hnew i
  exact grow_weaken (aux s le_rfl) le_rfl (fun c hc => hc o ho)
end GateBank
end

section
variable {F E V I : Type} [Field F] [Field E] [Algebra F E] [Fintype I]

theorem coord_step (b : Module.Basis I F E) (c : GateBank V F) (S : Set (MvPolynomial V E))
    (hS : ∀ p ∈ S, ∀ i, polyCoord b i p ∈ c.seen) (p : MvPolynomial V E) (hp : Ready S p) :
    c.Grow (7*(Fintype.card I+1)^3) (fun a => ∀ i, polyCoord b i p ∈ a.seen) := by
  classical
  let d := Fintype.card I
  have par (n : ℕ) (h : ∀ i, ∀ a : GateBank V F, c.seen ⊆ a.seen →
      a.Grow n (fun a' => polyCoord b i p ∈ a'.seen)) :
      c.Grow (d*n) (fun a => ∀ i, polyCoord b i p ∈ a.seen) := by
    simpa [d] using c.grow_all Finset.univ (fun i => polyCoord b i p) n (fun i _ => h i)
  cases hp with
  | var x =>
    apply GateBank.grow_weaken (par 3 ?_) (by dsimp [d]; ring_nf; omega) (fun _ h => h)
    intro i a _
    rw [polyCoord_X]
    exact GateBank.grow_bind (a.grow_one (.con _)) (fun a' _ hC =>
      GateBank.grow_bind (a'.grow_one (.var x)) (fun a'' hh hX =>
        a''.grow_one (.times (hh hC) hX)))
  | con z =>
    apply GateBank.grow_weaken (par 1 ?_) (by dsimp [d]; ring_nf; omega) (fun _ h => h)
    intro i a _
    rw [polyCoord_C]
    exact a.grow_one (.con _)
  | plus hp hq =>
    apply GateBank.grow_weaken (par 1 ?_) (by dsimp [d]; ring_nf; omega) (fun _ h => h)
    intro i a hca
    rw [polyCoord_add]
    exact a.grow_one (.plus (hca (hS _ hp i)) (hca (hS _ hq i)))
  | times hp hq =>
    apply GateBank.grow_weaken (par (1+d*((1+d*(3+1))+1)) ?_)
      (by dsimp [d]; ring_nf; omega) (fun _ h => h)
    intro i a hca
    rw [polyCoord_mul]
    apply a.grow_sum Finset.univ _ (1+d*(3+1))
    intro j _ a' haa'
    apply a'.grow_sum Finset.univ _ 3
    intro k _ a'' ha'a''
    have inc := hca.trans (haa'.trans ha'a'')
    exact GateBank.grow_bind (a''.grow_one (.con _)) (fun t _ hC =>
      GateBank.grow_bind (t.grow_one (.times (by exact ‹a''.seen ⊆ t.seen› (inc (hS _ hp j)))
        (by exact ‹a''.seen ⊆ t.seen› (inc (hS _ hq k))))) (fun w htw hprod =>
          w.grow_one (.times (htw hC) hprod)))

theorem computes_allCoords (b : Module.Basis I F E) {p : MvPolynomial V E} {s : ℕ}
    (hp : Computes p s) : ∃ c : GateBank V F, c.size ≤ s*(7*(Fintype.card I+1)^3) ∧
      ∀ i, polyCoord b i p ∈ c.seen := by
  obtain ⟨c, hc, _, hall⟩ := GateBank.grow_simulation (polyCoord b) _ (coord_step b)
    GateBank.empty hp
  exact ⟨c, hc, hall⟩

end
end



end Problem
