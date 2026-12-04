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

section BinaryResiduals

-- A squarefree tag in a product of independent two-term factors is either
-- constant or reads one free bit, possibly complemented.
def brRead {B : Type} (v : Option B) (p : Bool) (x : B → Bool) : Bool :=
  match v with
  | none => p
  | some b => if p then !(x b) else x b

theorem br_unary {B : Type} (i : B) (f : Bool → Bool) :
    ∃ (v : Option B) (p : Bool), ∀ x : B → Bool, f (x i) = brRead v p x := by
  refine ⟨if f false = f true then none else some i, f false, ?_⟩
  intro x
  cases hb : x i <;> cases h₀ : f false <;> cases h₁ : f true <;>
    simp [brRead, h₀, h₁, hb]

theorem br_squarefree_tag {B : Type} [Fintype B] (d : ℕ) (w : B → Bool → ℕ)
    (sq : ∀ x : B → Bool, d + ∑ i, w i (x i) ≤ 1) :
    ∃ (v : Option B) (p : Bool), ∀ x : B → Bool,
      decide (d + ∑ i, w i (x i) = 1) = brRead v p x := by
  classical
  let z (i : B) := if w i false ≤ w i true then true else false
  have hz (i : B) (b : Bool) : w i b ≤ w i (z i) := by
    by_cases hc : w i false ≤ w i true <;> cases b <;> simp [z, hc] <;> omega
  by_cases h : ∃ j, 0 < w j (z j)
  · obtain ⟨j, hj⟩ := h
    have htotal := sq z
    have he := Finset.sum_erase_add (Finset.univ : Finset B)
      (fun i => w i (z i)) (Finset.mem_univ j)
    have hrest : (∑ i ∈ (Finset.univ : Finset B).erase j, w i (z i)) = 0 := by omega
    have ho (i : B) (hi : i ≠ j) (b : Bool) : w i b = 0 := by
      have hle : w i (z i) ≤ ∑ k ∈ (Finset.univ : Finset B).erase j, w k (z k) :=
        Finset.single_le_sum (f := fun k => w k (z k)) (fun _ _ => Nat.zero_le _)
          (by simp [hi])
      have := hz i b
      omega
    have eqn (x : B → Bool) : (∑ i, w i (x i)) = w j (x j) :=
      Finset.sum_eq_single j (fun i _ hi => ho i hi _) (by simp)
    obtain ⟨v, p, hp⟩ := br_unary j (fun b => decide (d + w j b = 1))
    exact ⟨v, p, fun x => by rw [eqn x]; exact hp x⟩
  · have hall (i : B) (b : Bool) : w i b = 0 := by
      have hn : ¬ 0 < w i (z i) := fun hi => h ⟨i, hi⟩
      have := hz i b
      omega
    exact ⟨none, decide (d = 1), fun x => by simp [brRead, hall]⟩

-- A clause of three literals that is true for every free-bit assignment
-- must contain a constant true or two opposite literals on the same bit.
theorem br_obstruction {B : Type} (v : Fin 3 → Option B) (p : Fin 3 → Bool)
    (valid : ∀ x : B → Bool, ∃ i, brRead (v i) (p i) x = true) :
    (∃ i, v i = none ∧ p i = true) ∨
      ∃ i j b, v i = some b ∧ v j = some b ∧ p i ≠ p j := by
  classical
  by_cases pin : ∃ i, v i = none ∧ p i = true
  · exact Or.inl pin
  right
  by_contra hn
  let x (b : B) : Bool := decide (∃ j, v j = some b ∧ p j = true)
  obtain ⟨i, hh⟩ := valid x
  cases hi : v i with
  | none => exact pin ⟨i, hi, by simpa [brRead, hi] using hh⟩
  | some b =>
    cases hp : p i with
    | false =>
      have hb : x b = true := by simpa [brRead, hi, hp] using hh
      obtain ⟨j, hj, hjp⟩ : ∃ j, v j = some b ∧ p j = true := of_decide_eq_true hb
      exact hn ⟨i, j, b, hi, hj, by simp [hp, hjp]⟩
    | true =>
      have ex : ∃ j, v j = some b ∧ p j = true := ⟨i, hi, hp⟩
      have hb : x b = true := by simp [x, ex]
      simp [brRead, hi, hp, hb] at hh

def brOdd : Fin 4 → Fin 3 → Bool :=
  ![![true,false,false], ![false,true,false], ![false,false,true], ![true,true,true]]

theorem br_pin_count : ∀ i : Fin 3,
    ((Finset.univ : Finset (Fin 4)).filter fun q => brOdd q i = true).card ≤ 2 := by decide

theorem br_pair_count : ∀ i j : Fin 3,
    ((Finset.univ : Finset (Fin 4)).filter fun q => brOdd q i ≠ brOdd q j).card ≤ 2 := by decide

noncomputable def brAdmit {B : Type} (v : Fin 3 → Option B) (p : Fin 3 → Bool) :
    Finset (Fin 4) := by
  classical
  exact Finset.univ.filter fun q => ∃ x : B → Bool, ∀ i, brRead (v i) (p i) x = brOdd q i

theorem br_opposite {B : Type} (b : B) (x : B → Bool) {a c : Bool} (h : a ≠ c) :
    brRead (some b) a x ≠ brRead (some b) c x := by
  cases a <;> cases c <;> cases hb : x b <;> simp_all [brRead]

theorem br_local_bound {B : Type} (v : Fin 3 → Option B) (p : Fin 3 → Bool)
    (valid : ∀ x : B → Bool, ∃ i, brRead (v i) (p i) x = true) :
    (brAdmit v p).card ≤ 2 := by
  classical
  rcases br_obstruction v p valid with ⟨i, hi, hp⟩ | ⟨i, j, b, hi, hj, hp⟩
  · apply le_trans _ (br_pin_count i)
    apply Finset.card_le_card
    intro q hq
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hx i).symm.trans (by simp [brRead, hi, hp])⟩
  · apply le_trans _ (br_pair_count i j)
    apply Finset.card_le_card
    intro q hq
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hq).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hx i, ← hx j, hi, hj]
    exact br_opposite b x hp

-- C indexes consistent conditioned residuals. Their free bits may be
-- shared across clauses in any fashion; different residuals may overlap.
theorem br_branch_lower {C : Type} [Fintype C] {m : ℕ} (B : C → Type)
    (v : (c : C) → Fin m → Fin 3 → Option (B c)) (p : C → Fin m → Fin 3 → Bool)
    (valid : ∀ c j (x : B c → Bool), ∃ i, brRead (v c j i) (p c j i) x = true)
    (cover : ∀ y : Fin m → Fin 4, ∃ c, ∃ x : B c → Bool,
      ∀ j i, brRead (v c j i) (p c j i) x = brOdd (y j) i) :
    2^m ≤ Fintype.card C := by
  classical
  let D (c : C) (j : Fin m) := brAdmit (v c j) (p c j)
  let E := Σ c : C, (j : Fin m) → ↥(D c j)
  let proj (e : E) (j : Fin m) : Fin 4 := (e.2 j).val
  have hs : Function.Surjective proj := by
    intro y
    obtain ⟨c, x, hx⟩ := cover y
    have hy (j : Fin m) : y j ∈ D c j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx j⟩
    exact ⟨⟨c, fun j => ⟨y j, hy j⟩⟩, rfl⟩
  have bound : 4^m ≤ Fintype.card C * 2^m := calc
    4^m = Fintype.card (Fin m → Fin 4) := by simp
    _ ≤ Fintype.card E := Fintype.card_le_of_surjective proj hs
    _ = ∑ c : C, ∏ j : Fin m, (D c j).card := by
      simp [E, Fintype.card_sigma, Fintype.card_pi]
    _ ≤ ∑ _c : C, ∏ _j : Fin m, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro c _
      exact Finset.prod_le_prod' fun j _ => br_local_bound _ _ (valid c j)
    _ = Fintype.card C * 2^m := by simp
  have he : (2 : ℕ)^m * 2^m = 4^m := by rw [← mul_pow]; norm_num
  by_contra! h
  have ht := mul_lt_mul_of_pos_right h (by positivity : 0 < (2 : ℕ)^m)
  omega

end BinaryResiduals



end Problem
