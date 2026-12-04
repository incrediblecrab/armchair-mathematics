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

def lbScan {A : Type} [CommRing A] :
    (n : ℕ) → (Fin n → A) → (Fin n → A) → A × A
  | 0, _, _ => (1, 0)
  | n + 1, b, y =>
    let t := lbScan n (fun i => b i.succ) (fun i => y i.succ)
    (t.1 * (1 - b 0), t.2 * (1 - b 0) + t.1 * y 0 * b 0)

def lbBit {A : Type} [CommRing A] (e : Bool) : A := if e then 1 else 0

def lbRaw {A : Type} [CommRing A] {n : ℕ} (b x : Fin n → A) : A :=
  ∑ i, b i * x i

def lbDot {A : Type} [CommRing A] {n : ℕ} (e : Fin n → Bool) (x : Fin n → A) : A :=
  ∑ i, lbBit (e i) * x i

theorem lbScan_fst {A : Type} [CommRing A] (n : ℕ) (e : Fin n → Bool)
    (y : Fin n → A) :
    (lbScan n (fun i => lbBit (e i)) y).1 =
      if (∀ i, e i = false) then 1 else 0 := by
  classical
  induction n with
  | zero => simp [lbScan]
  | succ n ih =>
    simp only [lbScan, ih, Fin.forall_fin_succ]
    cases e 0 <;> simp [lbBit]

theorem lbScan_sum {A : Type} [CommRing A] (n d : ℕ) (x y : Fin n → A) :
    (∑ e : Fin n → Bool, (lbDot e x)^d *
      (lbScan n (fun i => lbBit (e i)) y).2) = ∑ i, (x i)^d * y i := by
  classical
  induction n with
  | zero => simp [lbScan]
  | succ n ih =>
    let T := fun (e : Fin (n+1) → Bool) =>
      (lbDot e x)^d * (lbScan (n+1) (fun i => lbBit (e i)) y).2
    change (∑ e, T e) = _
    let c : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [← c.sum_comp T, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ]
    have hf (e : Fin n → Bool) :
        T (c (false, e)) = (lbDot e (fun i => x i.succ))^d *
          (lbScan n (fun i => lbBit (e i)) (fun i => y i.succ)).2 := by
      simp [T, c, lbDot, Fin.sum_univ_succ, lbScan, lbBit]
    have ht (e : Fin n → Bool) :
        T (c (true, e)) = if (∀ i, e i = false) then (x 0)^d * y 0 else 0 := by
      simp only [T, c, lbDot, Fin.sum_univ_succ, lbScan, Fin.consEquiv_apply,
        Fin.cons_zero, Fin.cons_succ]
      rw [lbScan_fst]
      by_cases he : ∀ i, e i = false <;> simp [he, lbBit]
    have hall (e : Fin n → Bool) :
        (∀ i, e i = false) ↔ e = fun _ => false :=
      ⟨fun h => funext h, fun h i => congrFun h i⟩
    simp_rw [ht, hf, hall]
    simp [ih]

theorem lbScan_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (n : ℕ) (b y : Fin n → A) :
    φ (lbScan n b y).1 = (lbScan n (fun i => φ (b i)) (fun i => φ (y i))).1 ∧
    φ (lbScan n b y).2 = (lbScan n (fun i => φ (b i)) (fun i => φ (y i))).2 := by
  induction n with
  | zero => simp [lbScan]
  | succ n ih =>
    obtain ⟨ha, hl⟩ := ih (fun i => b i.succ) (fun i => y i.succ)
    simp [lbScan, ha, hl]

def lbWitness {F V : Type} [Field F] {n : ℕ} (d : ℕ) (b x y : Fin n → V) :
    MvPolynomial V F :=
  (lbRaw (fun i => X (b i)) (fun i => X (x i)))^d *
    (lbScan n (fun i => X (b i)) (fun i => X (y i))).2

theorem lbWitness_sum {F V : Type} [Field F] {n : ℕ} (d : ℕ) (x y : Fin n → V) :
    (∑ e : Fin n → Bool, aeval (Sum.elim (X : V → MvPolynomial V F)
      (fun i => if e i then 1 else 0))
      (lbWitness (F := F) d Sum.inr (fun i => Sum.inl (x i)) (fun i => Sum.inl (y i)))) =
      ∑ i, (X (x i))^d * X (y i) := by
  classical
  rw [← lbScan_sum (A := MvPolynomial V F) n d (fun i => X (x i)) (fun i => X (y i))]
  apply Finset.sum_congr rfl
  intro e _
  let φ : MvPolynomial (V ⊕ Fin n) F →ₐ[F] MvPolynomial V F :=
    aeval (Sum.elim X (fun i => if e i then 1 else 0))
  have hs := (lbScan_map φ.toRingHom n (fun i => X (Sum.inr i))
    (fun i => X (Sum.inl (y i)))).2
  change φ (lbWitness (F := F) d Sum.inr _ _) = _
  simp only [lbWitness, map_mul, map_pow, lbRaw, map_sum]
  change φ (lbScan n _ _).2 = _ at hs
  rw [hs]
  simp [φ, lbDot, lbBit]

theorem lbRaw_degree {F V : Type} [Field F] (n : ℕ) (b x : Fin n → V) :
    (lbRaw (fun i => (X (b i) : MvPolynomial V F)) (fun i => X (x i))).totalDegree ≤ 2 := by
  induction n with
  | zero => simp [lbRaw]
  | succ n ih =>
    rw [lbRaw, Fin.sum_univ_succ]
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · simpa using (MvPolynomial.totalDegree_mul (X (b 0) : MvPolynomial V F) (X (x 0)))
    · exact ih (fun i => b i.succ) (fun i => x i.succ)

theorem lbScan_degree {F V : Type} [Field F] (n : ℕ) (b y : Fin n → V) :
    (lbScan n (fun i => (X (b i) : MvPolynomial V F)) (fun i => X (y i))).1.totalDegree ≤ n ∧
    (lbScan n (fun i => (X (b i) : MvPolynomial V F)) (fun i => X (y i))).2.totalDegree ≤ n+1 := by
  induction n with
  | zero => simp [lbScan]
  | succ n ih =>
    obtain ⟨ha,hl⟩ := ih (fun i => b i.succ) (fun i => y i.succ)
    have hc : (1 - (X (b 0) : MvPolynomial V F)).totalDegree ≤ 1 := by
      simpa using (MvPolynomial.totalDegree_sub (1 : MvPolynomial V F) (X (b 0)))
    have hy : (X (y 0) : MvPolynomial V F).totalDegree ≤ 1 := by simp
    have hb : (X (b 0) : MvPolynomial V F).totalDegree ≤ 1 := by simp
    constructor
    · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ha hc)
    · apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hl hc)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
          ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ha hy)) hb)

theorem lbWitness_degree {F V : Type} [Field F] {n : ℕ} (d : ℕ) (b x y : Fin n → V) :
    (lbWitness (F := F) d b x y).totalDegree ≤ d * 2 + (n+1) := by
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
    ((MvPolynomial.totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ (lbRaw_degree (F := F) n b x)))
    (lbScan_degree (F := F) n b y).2)

def lbGate {R V : Type} [CommSemiring R] (avail : MvPolynomial V R → Prop)
    (z : MvPolynomial V R) : Prop :=
  (∃ v, z = X v) ∨ (∃ c, z = C c) ∨
  (∃ a b, avail a ∧ avail b ∧ z = a + b) ∨
  (∃ a b, avail a ∧ avail b ∧ z = a * b)

theorem lbGate_mono {R V : Type} [CommSemiring R] {S T : MvPolynomial V R → Prop}
    (h : ∀ p, S p → T p) {z} (hz : lbGate S z) : lbGate T z := by
  rcases hz with hX | hC | ⟨a,b,ha,hb,he⟩ | ⟨a,b,ha,hb,he⟩
  · exact Or.inl hX
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr (Or.inl ⟨a,b,h _ ha,h _ hb,he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,b,h _ ha,h _ hb,he⟩))

def lbIdx {A : Type} (l : ℕ → A) (s : ℕ) (p : A) : Prop := ∃ i < s, l i = p

def lbPool {R V : Type} [CommSemiring R] (S : List (MvPolynomial V R)) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R, (∀ k < s, lbGate (lbIdx l k) (l k)) ∧
    ∀ p ∈ S, lbIdx l s p

theorem lbPool_nil {R V : Type} [CommSemiring R] :
    lbPool ([] : List (MvPolynomial V R)) 0 := by
  exact ⟨fun _ => 0, by simp, by simp⟩

theorem lbPool_keep {R V : Type} [CommSemiring R] {S T : List (MvPolynomial V R)} {s}
    (h : lbPool S s) (hT : ∀ p ∈ T, p ∈ S) : lbPool T s := by
  obtain ⟨l,hl,hm⟩ := h
  exact ⟨l,hl,fun p hp => hm p (hT p hp)⟩

theorem lbPool_push {R V : Type} [CommSemiring R] {S : List (MvPolynomial V R)} {s z}
    (h : lbPool S s) (hg : lbGate (fun p => p ∈ S) z) : lbPool (z :: S) (s+1) := by
  obtain ⟨l,hl,hm⟩ := h
  let L := fun i => if i = s then z else l i
  have liftIdx {k p} (hk : k ≤ s) (hp : lbIdx l k p) : lbIdx L k p := by
    obtain ⟨i,hi,he⟩ := hp
    exact ⟨i,hi,by simpa [L, show i ≠ s by omega] using he⟩
  refine ⟨L, ?_, ?_⟩
  · intro k hk
    by_cases hks : k = s
    · subst k
      simpa only [L, if_pos rfl] using
        lbGate_mono (T := lbIdx L s) (fun p hp => liftIdx (le_refl s) (hm p hp)) hg
    · have hlt : k < s := by omega
      change lbGate (lbIdx L k) (if k = s then z else l k)
      rw [if_neg hks]
      exact lbGate_mono (fun _ => liftIdx hlt.le) (hl k hlt)
  · intro p hp
    rcases List.mem_cons.mp hp with he | ho
    · exact ⟨s,by omega,by simp [L, he]⟩
    · obtain ⟨i,hi,he⟩ := liftIdx (le_refl s) (hm p ho)
      exact ⟨i,by omega,he⟩

theorem lbPool_out {R V : Type} [CommSemiring R] {S : List (MvPolynomial V R)} {s p}
    (h : lbPool S s) (hp : p ∈ S) : Computes p s := by
  obtain ⟨l, hl, hm⟩ := h
  refine ⟨l, ?_, hm p hp⟩
  intro k hk
  rcases hl k hk with hX | hC |
    ⟨a,b,⟨i,hi,hai⟩,⟨j,hj,hbj⟩,he⟩ | ⟨a,b,⟨i,hi,hai⟩,⟨j,hj,hbj⟩,he⟩
  · exact Or.inl hX
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr (Or.inl ⟨i,hi,j,hj,by simpa [hai,hbj] using he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,by simpa [hai,hbj] using he⟩))

section PoolOps
variable {R V : Type} [CommSemiring R] {S : List (MvPolynomial V R)} {s : ℕ}
theorem lbPX (h : lbPool S s) (v : V) : lbPool (X v :: S) (s+1) :=
  lbPool_push h (Or.inl ⟨v,rfl⟩)
theorem lbPC (h : lbPool S s) (a : R) : lbPool (C a :: S) (s+1) :=
  lbPool_push h (Or.inr (Or.inl ⟨a,rfl⟩))
theorem lbPMul (h : lbPool S s) (p q : MvPolynomial V R) (hp : p ∈ S) (hq : q ∈ S) :
    lbPool ((p*q) :: S) (s+1) :=
  lbPool_push h (Or.inr (Or.inr (Or.inr ⟨p,q,hp,hq,rfl⟩)))
theorem lbPAdd (h : lbPool S s) (p q : MvPolynomial V R) (hp : p ∈ S) (hq : q ∈ S) :
    lbPool ((p+q) :: S) (s+1) :=
  lbPool_push h (Or.inr (Or.inr (Or.inl ⟨p,q,hp,hq,rfl⟩)))
end PoolOps

set_option maxHeartbeats 2000000 in
theorem lbBuild {F V : Type} [Field F] (n : ℕ) (b x y : Fin n → V) :
    lbPool (R := F) [(lbScan n (fun i => X (b i)) (fun i => X (y i))).1,
      (lbScan n (fun i => X (b i)) (fun i => X (y i))).2,
      lbRaw (fun i => X (b i)) (fun i => X (x i)), 1, -1] (3 + 12*n) := by
  induction n with
  | zero =>
    have H := lbPC (lbPC (lbPC (lbPool_nil (R := F) (V := V)) 1) (-1)) 0
    simp only [map_neg, map_one, map_zero] at H
    apply lbPool_keep H
    simp [lbScan, lbRaw] <;> tauto
  | succ n ih =>
    let B : MvPolynomial V F := X (b 0)
    let U : MvPolynomial V F := X (x 0)
    let Y : MvPolynomial V F := X (y 0)
    let t := lbScan n (fun i => (X (b i.succ) : MvPolynomial V F)) (fun i => X (y i.succ))
    let u : MvPolynomial V F := lbRaw (fun i => X (b i.succ)) (fun i => X (x i.succ))
    have H : lbPool [t.1,t.2,u,1,-1] (3 + 12*n) :=
      ih (fun i => b i.succ) (fun i => x i.succ) (fun i => y i.succ)
    have h3 := lbPX (lbPX (lbPX H (b 0)) (x 0)) (y 0)
    have h4 := lbPMul h3 (-1) B (by simp) (by simp [B])
    have h5 := lbPAdd h4 1 ((-1)*B) (by simp) (by simp)
    rw [show 1 + (-1 : MvPolynomial V F)*B = 1-B by ring] at h5
    have h6 := lbPMul h5 t.1 (1-B) (by simp) (by simp)
    have h7 := lbPMul h6 t.2 (1-B) (by simp) (by simp)
    have h8 := lbPMul h7 t.1 Y (by simp) (by simp [Y])
    have h9 := lbPMul h8 (t.1*Y) B (by simp) (by simp [B])
    have h10 := lbPAdd h9 (t.2*(1-B)) (t.1*Y*B) (by simp) (by simp)
    have h11 := lbPMul h10 B U (by simp [B]) (by simp [U])
    have h12 := lbPAdd h11 (B*U) u (by simp) (by simp)
    simp only [lbScan, lbRaw, Fin.sum_univ_succ, Nat.mul_succ, ← Nat.add_assoc]
    change lbPool [t.1*(1-B),t.2*(1-B)+t.1*Y*B,B*U+u,1,-1] (3+12*n+12)
    apply lbPool_keep h12
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
    tauto

theorem lbSquares {F V : Type} [Field F] {p l : MvPolynomial V F} {s : ℕ}
    (h : lbPool [p,l] s) (k : ℕ) : lbPool [p^(2^k),l] (s+k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have H := lbPMul ih (p^(2^k)) (p^(2^k)) (by simp) (by simp)
    rw [pow_succ (2 : ℕ) k, pow_mul, pow_two]
    apply lbPool_keep H
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    tauto

theorem lbPad {F V : Type} [Field F] {p : MvPolynomial V F} {s t : ℕ}
    (h : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l,hl,k,hk,he⟩ := h
  let L i := if i < s then l i else 0
  refine ⟨L, ?_,k,hk.trans_le hst,by simpa [L,hk] using he⟩
  intro i _
  by_cases hi : i < s
  · rcases hl i hi with ⟨v,hv⟩ | ⟨a,ha⟩ | ⟨j,hj,k',hk',ha⟩ | ⟨j,hj,k',hk',hm⟩
    · exact Or.inl ⟨v,by simpa [L,hi] using hv⟩
    · exact Or.inr (Or.inl ⟨a,by simpa [L,hi] using ha⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j,hj,k',hk',by
        simpa [L,hi,hj.trans hi,hk'.trans hi] using ha⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j,hj,k',hk',by
        simpa [L,hi,hj.trans hi,hk'.trans hi] using hm⟩))
  · exact Or.inr (Or.inl ⟨0,by simp [L,hi]⟩)

theorem lbWitness_size {F V : Type} [Field F] (k : ℕ) (b x y : Fin (2^k) → V) :
    Computes (lbWitness (F := F) (2^k) b x y) (16 * 2^k) := by
  have H := lbBuild (F := F) (2^k) b x y
  let t := lbScan (2^k) (fun i => (X (b i) : MvPolynomial V F)) (fun i => X (y i))
  let u : MvPolynomial V F := lbRaw (fun i => X (b i)) (fun i => X (x i))
  change lbPool [t.1,t.2,u,1,-1] _ at H
  have H0 : lbPool [u,t.2] (3 + 12 * 2^k) := by
    apply lbPool_keep H
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    tauto
  have H1 := lbSquares H0 k
  have H2 := lbPMul H1 (u^(2^k)) t.2 (by simp) (by simp)
  have hk : ∀ j : ℕ, j+1 ≤ 2^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  apply lbPad (lbPool_out H2 (List.mem_cons_self ..))
  have := hk k
  omega

theorem lbVerifier16 {F : Type} [Field F] (k : ℕ) (x y : Fin (2^k) → Fin (2^k+2^k)) :
    ∃ g : MvPolynomial (Fin (2^k+2^k) ⊕ Fin (2^k)) F,
      Fintype.card (Fin (2^k+2^k) ⊕ Fin (2^k)) ≤ 16 * 2^k ∧
      g.totalDegree ≤ 16 * 2^k ∧ Computes g (16 * 2^k) ∧
      (∑ e : Fin (2^k) → Bool, aeval (Sum.elim
        (X : Fin (2^k+2^k) → MvPolynomial (Fin (2^k+2^k)) F)
        (fun i => if e i then 1 else 0)) g) =
        ∑ i, (X (x i))^(2^k) * X (y i) := by
  let b : Fin (2^k) → Fin (2^k+2^k) ⊕ Fin (2^k) := Sum.inr
  let xx : Fin (2^k) → Fin (2^k+2^k) ⊕ Fin (2^k) := fun i => Sum.inl (x i)
  let yy : Fin (2^k) → Fin (2^k+2^k) ⊕ Fin (2^k) := fun i => Sum.inl (y i)
  refine ⟨lbWitness (F := F) (2^k) b xx yy, ?_, ?_,
    lbWitness_size k b xx yy, lbWitness_sum (F := F) _ x y⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · apply (lbWitness_degree (F := F) (2^k) b xx yy).trans
    have h : 0 < (2:ℕ)^k := by positivity
    omega

def lbCovers (F : Type) [Field F] (m s : ℕ) : Prop :=
  ∀ (v r : ℕ) (g : MvPolynomial (Fin v ⊕ Fin r) F),
    v+r ≤ m → g.totalDegree ≤ m → Computes g m →
    Computes (∑ e : Fin r → Bool, aeval
      (Sum.elim (X : Fin v → MvPolynomial (Fin v) F) (fun i => if e i then 1 else 0)) g) s

theorem lbCover_target {F : Type} [Field F] {k s : ℕ} (h : lbCovers F (16 * 2^k) s)
    (x y : Fin (2^k) → Fin (2^k+2^k)) :
    Computes (∑ i, (X (x i) : MvPolynomial (Fin (2^k+2^k)) F)^(2^k) * X (y i)) s := by
  obtain ⟨g,hv,hd,hs,he⟩ := lbVerifier16 (F := F) k x y
  rw [← he]
  exact h _ _ g (by simpa only [Fintype.card_sum, Fintype.card_fin] using hv) hd hs

theorem lbTarget_upper {F V : Type} [Field F] (n k : ℕ) (x y : Fin n → V) :
    Computes (∑ i, (X (x i) : MvPolynomial V F)^(2^k) * X (y i)) (1+n*(k+4)) := by
  suffices hh : lbPool (R := F) [∑ i, (X (x i))^(2^k) * X (y i)] (1+n*(k+4)) from
    lbPool_out hh (List.mem_cons_self ..)
  induction n with
  | zero =>
    simpa using lbPC (lbPool_nil (R := F) (V := V)) (0 : F)
  | succ n ih =>
    let t : MvPolynomial V F := ∑ i : Fin n, (X (x i.succ))^(2^k) * X (y i.succ)
    have ht : lbPool [t] (1+n*(k+4)) := ih (fun i => x i.succ) (fun i => y i.succ)
    have h1 := lbSquares (lbPX ht (x 0)) k
    have h2 := lbPX h1 (y 0)
    have h3 := lbPMul h2 ((X (x 0))^(2^k)) (X (y 0)) (by simp) (by simp)
    have h4 := lbPAdd h3 ((X (x 0))^(2^k) * X (y 0)) t (by simp) (by simp)
    rw [Fin.sum_univ_succ, Nat.succ_mul]
    rw [show 1+(n*(k+4)+(k+4)) = 1+n*(k+4)+1+k+1+1+1 by omega]
    apply lbPool_keep h4
    simp [t]

end



end Problem
