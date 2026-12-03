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

theorem polyCoord_assemble (b : Module.Basis I F E) (u : I → MvPolynomial V F) (i : I) :
    polyCoord b i (assembleCoords b u) = u i := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [coeff_polyCoord]
  simp only [assembleCoords, coeff_sum, coeff_C_mul, coeff_map]
  have h (j : I) : b j * algebraMap F E ((u j).coeff m) = (u j).coeff m • b j := by
    rw [Algebra.smul_def, mul_comm]
  simp [h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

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

def bitEval {K W : Type} [Field K] {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (W ⊕ Fin r) K →ₐ[K] MvPolynomial W K :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

theorem bitEval_map (r : ℕ) (e : Fin r → Bool)
    (p : MvPolynomial (V ⊕ Fin r) F) :
    bitEval e (map (algebraMap F E) p) = map (algebraMap F E) (bitEval e p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [bitEval]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with v | j
    · simp [bitEval] at hp ⊢
      rw [hp]
    · cases h : e j <;> simp [bitEval, h] at hp ⊢ <;> exact hp

theorem polyCoord_bitSum (b : Module.Basis I F E) (i : I) (r : ℕ)
    (p : MvPolynomial (V ⊕ Fin r) E) :
    polyCoord b i (∑ e : Fin r → Bool, bitEval e p) =
      ∑ e : Fin r → Bool, bitEval e (polyCoord b i p) := by
  rw [polyCoord_sum]
  apply Finset.sum_congr rfl
  intro e _
  have he : bitEval e p = assembleCoords b (fun j => bitEval e (polyCoord b j p)) := by
    conv_lhs => rw [← assemble_polyCoord b p]
    simp only [assembleCoords, map_sum, map_mul, bitEval_map]
    simp [bitEval]
  rw [he, polyCoord_assemble]

theorem degree_le_of_support_incl {A B W : Type} [CommSemiring A] [CommSemiring B]
    {p : MvPolynomial W A} {q : MvPolynomial W B} (h : p.support ⊆ q.support) :
    p.totalDegree ≤ q.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono h

theorem totalDegree_polyCoord_le (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E) :
    (polyCoord b i p).totalDegree ≤ p.totalDegree := by
  apply degree_le_of_support_incl
  intro m hm
  rw [mem_support_iff, coeff_polyCoord] at hm
  rw [mem_support_iff]
  exact fun h => hm (by rw [h, map_zero])

theorem degree_of_coordinates (b : Module.Basis I F E) (p : MvPolynomial V E) (s : ℕ)
    (h : ∀ i, (polyCoord b i p).totalDegree ≤ s) : p.totalDegree ≤ s := by
  apply Finset.sup_le
  intro m hm
  have hex : ∃ i, (b.repr (p.coeff m)) i ≠ 0 := by
    by_contra! hz
    have hh := b.sum_repr (p.coeff m)
    simp [hz] at hh
    exact mem_support_iff.mp hm hh.symm
  obtain ⟨i, hi⟩ := hex
  apply le_trans _ (h i)
  apply le_totalDegree
  simpa [mem_support_iff, coeff_polyCoord, Module.Basis.coord_apply] using hi

theorem map_degree_exact (p : MvPolynomial V F) :
    (map (algebraMap F E) p).totalDegree = p.totalDegree := by
  have h : (map (algebraMap F E) p).support = p.support := by
    ext m
    simp [mem_support_iff, coeff_map]
  unfold MvPolynomial.totalDegree
  rw [h]

theorem computes_map_fwd {p : MvPolynomial V F} {s : ℕ} (hp : Computes p s) :
    Computes (map (algebraMap F E) p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let φ := map (algebraMap F E) (σ := V)
  refine ⟨fun i => φ (l i), ?_, k, hk, congrArg φ hout⟩
  intro t ht
  rcases hl t ht with ⟨v,h⟩ | ⟨z,h⟩ | ⟨j,hj,k,hk,h⟩ | ⟨j,hj,k,hk,h⟩
  · exact Or.inl ⟨v, by simp [φ,h]⟩
  · exact Or.inr (Or.inl ⟨algebraMap F E z, by simp [φ,h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j,hj,k,hk,by simp [φ,h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j,hj,k,hk,by simp [φ,h]⟩))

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
  · simp only [l, if_pos h]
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

theorem grow_copy (b : GateBank V R) {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) :
    b.Grow s (fun c => p ∈ c.seen) := by
  have step (c : GateBank V R) (S : Set (MvPolynomial V R))
      (hs : ∀ q ∈ S, ∀ _i : Unit, q ∈ c.seen) (q : MvPolynomial V R) (hq : Ready S q) :
      c.Grow 1 (fun d => ∀ _i : Unit, q ∈ d.seen) :=
    grow_weaken (c.grow_one (hq.enlarge fun t ht => hs t ht ())) le_rfl (fun _ h _ => h)
  exact grow_weaken (grow_simulation (fun (_ : Unit) q => q) 1 step b hp)
    (by simp) (fun _ h => h ())

end GateBank
end

def coordCost (I : Type) [Fintype I] := 7*(Fintype.card I+1)^3

section
variable {F E V I : Type} [Field F] [Field E] [Algebra F E] [Fintype I]

theorem coord_step (b : Module.Basis I F E) (c : GateBank V F) (S : Set (MvPolynomial V E))
    (hS : ∀ p ∈ S, ∀ i, polyCoord b i p ∈ c.seen) (p : MvPolynomial V E) (hp : Ready S p) :
    c.Grow (coordCost I) (fun a => ∀ i, polyCoord b i p ∈ a.seen) := by
  classical
  let d := Fintype.card I
  have par (n : ℕ) (h : ∀ i, ∀ a : GateBank V F, c.seen ⊆ a.seen →
      a.Grow n (fun a' => polyCoord b i p ∈ a'.seen)) :
      c.Grow (d*n) (fun a => ∀ i, polyCoord b i p ∈ a.seen) := by
    simpa [d] using c.grow_all Finset.univ (fun i => polyCoord b i p) n (fun i _ => h i)
  cases hp with
  | var x =>
    apply GateBank.grow_weaken (par 3 ?_) (by dsimp [d,coordCost]; ring_nf; omega) (fun _ h => h)
    intro i a _
    rw [polyCoord_X]
    exact GateBank.grow_bind (a.grow_one (.con _)) (fun a' _ hC =>
      GateBank.grow_bind (a'.grow_one (.var x)) (fun a'' hh hX =>
        a''.grow_one (.times (hh hC) hX)))
  | con z =>
    apply GateBank.grow_weaken (par 1 ?_) (by dsimp [d,coordCost]; ring_nf; omega) (fun _ h => h)
    intro i a _
    rw [polyCoord_C]
    exact a.grow_one (.con _)
  | plus hp hq =>
    apply GateBank.grow_weaken (par 1 ?_) (by dsimp [d,coordCost]; ring_nf; omega) (fun _ h => h)
    intro i a hca
    rw [polyCoord_add]
    exact a.grow_one (.plus (hca (hS _ hp i)) (hca (hS _ hq i)))
  | times hp hq =>
    apply GateBank.grow_weaken (par (1+d*((1+d*(3+1))+1)) ?_)
      (by dsimp [d,coordCost]; ring_nf; omega) (fun _ h => h)
    intro i a hca
    rw [polyCoord_mul]
    apply a.grow_sum Finset.univ _ (1+d*(3+1))
    intro j _ a' haa'
    apply a'.grow_sum Finset.univ _ 3
    intro k _ a'' ha'a''
    have inc := hca.trans (haa'.trans ha'a'')
    exact GateBank.grow_bind (a''.grow_one (.con _)) (fun t ht hC =>
      GateBank.grow_bind (t.grow_one (.times (ht (inc (hS _ hp j)))
        (ht (inc (hS _ hq k))))) (fun w htw hprod =>
          w.grow_one (.times (htw hC) hprod)))

theorem computes_allCoords (b : Module.Basis I F E) {p : MvPolynomial V E} {s : ℕ}
    (hp : Computes p s) : ∃ c : GateBank V F, c.size ≤ s*coordCost I ∧
      ∀ i, polyCoord b i p ∈ c.seen := by
  obtain ⟨c, hc, _, hall⟩ := GateBank.grow_simulation (polyCoord b) _ (coord_step b)
    GateBank.empty hp
  exact ⟨c, by simpa [GateBank.empty] using hc, hall⟩

theorem exists_one_coord (b : Module.Basis I F E) : ∃ i, b.coord i 1 ≠ 0 := by
  by_contra! hz
  have h := b.sum_repr (1 : E)
  simp only [← Module.Basis.coord_apply, hz, zero_smul, Finset.sum_const_zero] at h
  exact zero_ne_one h

theorem computes_descend (b : Module.Basis I F E) {p : MvPolynomial V F} {s : ℕ}
    (hp : Computes (map (algebraMap F E) p) s) : Computes p ((s+1)*coordCost I) := by
  obtain ⟨i,hi⟩ := exists_one_coord b
  obtain ⟨c,hc,hs⟩ := computes_allCoords b hp
  have hform : polyCoord b i (map (algebraMap F E) p) = C (b.coord i 1)*p := by
    simpa using polyCoord_C_mul_map b i 1 p
  have hv := hs i
  rw [hform] at hv
  obtain ⟨t,ht,hct,hinv⟩ := c.grow_one (.con (b.coord i 1)⁻¹)
  obtain ⟨u,hu,_,hout⟩ := t.grow_one (.times hinv (hct hv))
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hi, map_one, one_mul] at hout
  apply u.computes_seen _ hout
  have h2 : 2 ≤ coordCost I := by unfold coordCost; ring_nf; omega
  rw [Nat.add_mul, one_mul]
  omega

theorem computes_assemble (b : Module.Basis I F E) {p : MvPolynomial V E} {s : ℕ}
    (hp : ∀ i, Computes (polyCoord b i p) s) : Computes p ((s+1)*coordCost I) := by
  let z : GateBank V E := GateBank.empty
  let term := fun i => C (b i) * map (algebraMap F E) (polyCoord b i p)
  have step (i : I) (c : GateBank V E) : c.Grow (s+2) (fun t => term i ∈ t.seen) :=
    GateBank.grow_bind (c.grow_copy (computes_map_fwd (E := E) (hp i))) (fun t _ hx =>
      GateBank.grow_bind (t.grow_one (.con (b i))) (fun w htw hC =>
        w.grow_one (.times hC (htw hx))))
  obtain ⟨c,hc,_,hs⟩ := z.grow_sum Finset.univ term (s+2) (fun i _ c _ => step i c)
  apply c.computes_seen _ _
  · simp only [z, GateBank.empty, Nat.zero_add, Finset.card_univ] at hc
    apply hc.trans
    unfold coordCost
    ring_nf
    omega
  · change assembleCoords b (fun i => polyCoord b i p) ∈ c.seen at hs
    rwa [assemble_polyCoord] at hs
end

theorem budget_pad {V R : Type} [CommSemiring R] {p : MvPolynomial V R}
    {s t : ℕ} (hp : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, k, hk, he⟩ := hp
  refine ⟨fun j => if j<s then l j else C 0, ?_, k, hk.trans_le hst, by simpa [hk] using he⟩
  intro j hj
  by_cases h : j < s
  · simp only [if_pos h]
    rcases hl j h with hv | hz | ⟨i,hi,k,hk,hp⟩ | ⟨i,hi,k,hk,hp⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (Or.inl ⟨i,hi,k,hk,by simpa [hi.trans h,hk.trans h] using hp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i,hi,k,hk,by simpa [hi.trans h,hk.trans h] using hp⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [h]⟩)

theorem budget_exponent_mono (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    n^a+a ≤ n^b+b := by
  cases n with
  | zero => cases a <;> cases b <;> simp_all
  | succ n => exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) hab) hab

theorem absorb_budget (a K : ℕ) : ∃ A : ℕ, ∀ n : ℕ, (n^a+a+1)*K ≤ n^A+A := by
  let A := a+K+(a+2)*K
  refine ⟨A, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have h : n^a ≤ 1 := by simpa using Nat.pow_le_pow_left hn a
    have H : (n^a+a+1)*K ≤ (a+2)*K := Nat.mul_le_mul_right _ (by omega)
    dsimp [A]
    omega
  · have hpow (m : ℕ) : m ≤ n^m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have hpos : 0 < n^m := pow_pos (by omega) _
        nlinarith
    calc
      _ = n^a*K + (a+1)*K := by ring
      _ ≤ n^a*n^K + A := Nat.add_le_add (Nat.mul_le_mul_left _ (hpow K)) (by dsimp [A]; nlinarith)
      _ ≤ _ := by rw [← pow_add]; exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by dsimp [A]; omega)) _

theorem vp_of_linear_budget {K : Type} [Field K] (f : Family K) (a M : ℕ)
    (h : ∀ n, let s := (n^a+a+1)*M
              Fintype.card (f.vars n) ≤ s ∧ (f.poly n).totalDegree ≤ s ∧ Computes (f.poly n) s) :
    f ∈ VP K := by
  obtain ⟨A,hA⟩ := absorb_budget a M
  refine ⟨A, fun n => ?_⟩
  obtain ⟨hv,hd,hc⟩ := h n
  exact ⟨hv.trans (hA n), hd.trans (hA n), budget_pad hc (hA n)⟩

section Families
variable {F E I : Type} [Field F] [Field E] [Algebra F E] [Fintype I]

def changeFieldFam (E : Type) [Field E] [Algebra F E] (f : Family F) : Family E :=
  { vars := f.vars, poly := fun n => map (algebraMap F E) (f.poly n) }

def coordinateFam (b : Module.Basis I F E) (i : I) (f : Family E) : Family F :=
  { vars := f.vars, poly := fun n => polyCoord b i (f.poly n) }

theorem changeField_vp {f : Family F} (h : f ∈ VP F) : changeFieldFam E f ∈ VP E := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv,hd,hc⟩ := ha n
  exact ⟨hv, (map_degree_exact _).le.trans hd, computes_map_fwd hc⟩

theorem changeField_vnp {f : Family F} (h : f ∈ VNP F) : changeFieldFam E f ∈ VNP E := by
  obtain ⟨r,g,hg,he⟩ := h
  refine ⟨r, fun n => map (algebraMap F E) (g n), changeField_vp hg, fun n => ?_⟩
  change map _ (f.poly n) = ∑ e, bitEval e (map _ (g n))
  rw [he n, map_sum]
  exact Finset.sum_congr rfl fun e _ => (bitEval_map (E := E) _ e (g n)).symm

theorem enlargement (s M : ℕ) (hM : 1 ≤ M) : s ≤ (s+1)*M := by nlinarith

theorem collapse_iff_of_basis (b : Module.Basis I F E) :
    VP E = VNP E ↔ VP F = VNP F := by
  classical
  obtain ⟨i₀,_⟩ := exists_one_coord b
  let M := coordCost I
  have hM : 1 ≤ M := by dsimp [M,coordCost]; ring_nf; omega
  have cvp {f : Family E} (h : f ∈ VP E) (i : I) : coordinateFam b i f ∈ VP F := by
    obtain ⟨a,ha⟩ := h
    apply vp_of_linear_budget _ a M
    intro n
    obtain ⟨hv,hd,hc⟩ := ha n
    have H := enlargement (n^a+a) M hM
    obtain ⟨c,hs,hall⟩ := computes_allCoords b hc
    exact ⟨hv.trans H, (totalDegree_polyCoord_le _ _ _).trans (hd.trans H),
      c.computes_seen (hs.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) (hall i)⟩
  have cvnp {f : Family E} (h : f ∈ VNP E) (i : I) : coordinateFam b i f ∈ VNP F := by
    obtain ⟨r,g,hg,he⟩ := h
    refine ⟨r,fun n => polyCoord b i (g n), cvp hg i,fun n => ?_⟩
    change polyCoord b i (f.poly n) = _
    rw [he n]
    exact polyCoord_bitSum b i (r n) (g n)
  constructor
  · intro eqE
    apply Set.Subset.antisymm (vp_subset_vnp F)
    intro f hf
    have h := changeField_vnp (E := E) hf
    rw [← eqE] at h
    obtain ⟨a,ha⟩ := h
    apply vp_of_linear_budget _ a M
    intro n
    obtain ⟨hv,hd,hc⟩ := ha n
    have H := enlargement (n^a+a) M hM
    change (map (algebraMap F E) (f.poly n)).totalDegree ≤ _ at hd
    rw [map_degree_exact] at hd
    exact ⟨hv.trans H,hd.trans H,computes_descend b hc⟩
  · intro eqF
    apply Set.Subset.antisymm (vp_subset_vnp E)
    intro f hf
    have H (i : I) : coordinateFam b i f ∈ VP F := eqF.symm ▸ cvnp hf i
    choose a ha using H
    let A := Finset.univ.sup a
    apply vp_of_linear_budget _ A M
    intro n
    let s := n^A+A
    have hab (i : I) : n^(a i)+a i ≤ s :=
      budget_exponent_mono n (Finset.le_sup (f := a) (Finset.mem_univ i))
    have hsm := enlargement s M hM
    have hv := (ha i₀ n).1
    refine ⟨(hv.trans (hab i₀)).trans hsm, (degree_of_coordinates b _ s ?_).trans hsm,
      computes_assemble b (s := s) ?_⟩
    · intro i
      exact (ha i n).2.1.trans (hab i)
    · intro i
      exact budget_pad (ha i n).2.2 (hab i)

theorem finite_extension_collapse_iff (F E : Type) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] : VP E = VNP E ↔ VP F = VNP F :=
  collapse_iff_of_basis (Module.finBasis F E)

end Families
end



end Problem
