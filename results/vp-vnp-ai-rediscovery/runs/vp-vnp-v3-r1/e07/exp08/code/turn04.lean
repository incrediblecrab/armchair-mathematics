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

def fcLit {A : Type} [CommRing A] (b : Bool) (x : A) : A := if b then x else 1 - x

def fcBit {A : Type} [CommRing A] (b : Bool) : A := if b then 1 else 0

def fcHit {A : Type} [CommRing A] {n : ℕ}
    (s : Finset (Fin n)) (b : Fin n → Bool) (y : Fin n → A) : A :=
  ∏ i ∈ s, fcLit (b i) (y i)

def fcRest {A : Type} [CommRing A] {n : ℕ}
    (s : Finset (Fin n)) (x y : Fin n → A) : A :=
  ∏ i ∈ Finset.univ \ s, (y i * x i + (1 - y i) * (1 - x i))

def fcScan {A J : Type} [CommRing A] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (y : Fin n → A) : List J → A
  | [] => 0
  | j :: js =>
    fcHit (s j) (b j) y * (u j * fcRest (s j) x y) +
      (1 - fcHit (s j) (b j) y) * fcScan s b x u y js

def fcG (R : Type) [CommRing R] {J : Type} {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool) (js : List J) :
    MvPolynomial ((Fin n ⊕ J) ⊕ Fin n) R :=
  fcScan s b (fun i => X (.inl (.inl i))) (fun j => X (.inl (.inr j)))
    (fun i => X (.inr i)) js

def fcH (R : Type) [CommRing R] {J : Type} {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool) (js : List J) :
    MvPolynomial (Fin n ⊕ J) R :=
  ∑ e : Fin n → Bool, fcScan s b (fun i => X (.inl i)) (fun j => X (.inr j))
    (fun i => fcBit (e i)) js

theorem fcLit_map {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (b : Bool) (x : A) : φ (fcLit b x) = fcLit b (φ x) := by
  cases b <;> simp [fcLit]

theorem fcScan_map {A B J : Type} [CommRing A] [CommRing B] (φ : A →+* B) {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (y : Fin n → A) (js : List J) :
    φ (fcScan s b x u y js) =
      fcScan s b (fun i => φ (x i)) (fun j => φ (u j)) (fun i => φ (y i)) js := by
  induction js with
  | nil => simp [fcScan]
  | cons j js ih =>
    simp only [fcScan, fcHit, fcRest, map_add, map_mul, map_prod, fcLit_map,
      map_sub, map_one, ih]

theorem fcG_sum (R : Type) [CommRing R] {J : Type} {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool) (js : List J) :
    fcH R s b js = ∑ e : Fin n → Bool,
      aeval (Sum.elim X fun i => if e i then 1 else 0) (fcG R s b js) := by
  classical
  unfold fcH
  apply Finset.sum_congr rfl
  intro e _
  let φ : MvPolynomial ((Fin n ⊕ J) ⊕ Fin n) R →ₐ[R] MvPolynomial (Fin n ⊕ J) R :=
    aeval (Sum.elim X fun i => if e i then 1 else 0)
  simpa [φ, fcG, fcBit] using
    (fcScan_map φ.toRingHom s b (fun i => X (.inl (.inl i)))
      (fun j => X (.inl (.inr j))) (fun i => X (.inr i)) js).symm

def fcGate {F V : Type} [CommSemiring F] (l : ℕ → MvPolynomial V F) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : F, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)

theorem fcGate_copy {F V : Type} [CommSemiring F] {l L : ℕ → MvPolynomial V F}
    (φ : ℕ → ℕ) {k : ℕ} (ht : ∀ i < k, φ i < φ k)
    (hc : ∀ i ≤ k, L (φ i) = l i) (hg : fcGate l k) : fcGate L (φ k) := by
  rcases hg with ⟨v, h⟩ | ⟨c, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨v, (hc k le_rfl).trans h⟩
  · exact Or.inr (Or.inl ⟨c, (hc k le_rfl).trans h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨φ i, ht i hi, φ j, ht j hj, by
      rw [hc k le_rfl, hc i hi.le, hc j hj.le, h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨φ i, ht i hi, φ j, ht j hj, by
      rw [hc k le_rfl, hc i hi.le, hc j hj.le, h]⟩))

theorem fcComputes_pad {F V : Type} [CommSemiring F] {p : MvPolynomial V F}
    {s t : ℕ} (hp : Computes p s) (hst : s ≤ t) : Computes p t := by
  classical
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  let L (k : ℕ) := if k < s then l k else C (0 : F)
  refine ⟨L, ?_, o, lt_of_lt_of_le ho hst, by simp [L, ho, hout]⟩
  intro k _
  by_cases hk : k < s
  · exact fcGate_copy (L := L) id (fun _ hi => hi)
      (fun i hi => by simp [L, hi.trans_lt hk]) (hl k hk)
  · exact Or.inr (Or.inl ⟨0, by simp [L, hk]⟩)

theorem fcComputes_join {F V : Type} [CommSemiring F] {p q z : MvPolynomial V F}
    {s t : ℕ} (hp : Computes p s) (hq : Computes q t)
    (hz : z = p + q ∨ z = p * q) : Computes z (s + t + 1) := by
  classical
  obtain ⟨l, hl, a, ha, hout⟩ := hp
  obtain ⟨m, hm, b, hb, mout⟩ := hq
  let L (k : ℕ) := if k < s then l k else if k < s + t then m (k - s) else z
  have hL (i : ℕ) (hi : i < s) : L i = l i := by simp [L, hi]
  have hM (i : ℕ) (hi : i < t) : L (s + i) = m i := by
    simp [L, show ¬ s + i < s by omega, show s + i < s + t by omega]
  have hZ : L (s + t) = z := by simp [L]
  refine ⟨L, ?_, s+t, by omega, hZ⟩
  intro k hk
  by_cases h₁ : k < s
  · exact fcGate_copy (L := L) id (fun _ hi => hi)
      (fun i hi => hL i (hi.trans_lt h₁)) (hl k h₁)
  by_cases h₂ : k < s + t
  · let i := k - s
    have hi : i < t := by dsimp [i]; omega
    have he : s + i = k := by dsimp [i]; omega
    rw [← he]
    exact fcGate_copy (L := L) (s + ·) (fun j hj => Nat.add_lt_add_left hj s)
      (fun j hj => hM j (hj.trans_lt hi)) (hm i hi)
  have he : k = s+t := by omega
  subst k
  rcases hz with h | h
  · exact Or.inr (Or.inr (Or.inl ⟨a, by omega, s+b, by omega, by
      rw [hZ, hL a ha, hM b hb, hout, mout, h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, by omega, s+b, by omega, by
      rw [hZ, hL a ha, hM b hb, hout, mout, h]⟩))

def fcCost {F V : Type} [Field F] (p : MvPolynomial V F) (s : ℕ) : Prop :=
  Computes p s ∧ p.totalDegree ≤ s

theorem fcCost_mono {F V : Type} [Field F] {p : MvPolynomial V F} {s t : ℕ}
    (h : fcCost p s) (hst : s ≤ t) : fcCost p t :=
  ⟨fcComputes_pad h.1 hst, h.2.trans hst⟩

theorem fcCost_X {F V : Type} [Field F] (v : V) : fcCost (X v : MvPolynomial V F) 1 :=
  ⟨⟨fun _ => X v, fun _ _ => Or.inl ⟨v,rfl⟩, 0, by decide, rfl⟩, by simp⟩

theorem fcCost_C {F : Type} (V : Type) [Field F] (c : F) :
    fcCost (C c : MvPolynomial V F) 1 :=
  ⟨⟨fun _ => C c, fun _ _ => Or.inr (Or.inl ⟨c,rfl⟩), 0, by decide, rfl⟩, by simp⟩

theorem fcCost_add {F V : Type} [Field F] {p q : MvPolynomial V F} {s t : ℕ}
    (hp : fcCost p s) (hq : fcCost q t) : fcCost (p+q) (s+t+1) := by
  refine ⟨fcComputes_join hp.1 hq.1 (Or.inl rfl), (MvPolynomial.totalDegree_add _ _).trans ?_⟩
  have := hp.2
  have := hq.2
  omega

theorem fcCost_mul {F V : Type} [Field F] {p q : MvPolynomial V F} {s t : ℕ}
    (hp : fcCost p s) (hq : fcCost q t) : fcCost (p*q) (s+t+1) := by
  refine ⟨fcComputes_join hp.1 hq.1 (Or.inr rfl), (MvPolynomial.totalDegree_mul _ _).trans ?_⟩
  exact (Nat.add_le_add hp.2 hq.2).trans (by omega)

theorem fcCost_compl {F V : Type} [Field F] {p : MvPolynomial V F} {s : ℕ}
    (hp : fcCost p s) : fcCost (1-p) (s+4) := by
  have h := fcCost_add (fcCost_C V (1:F)) (fcCost_mul (fcCost_C V (-1:F)) hp)
  simpa [sub_eq_add_neg, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

theorem fcCost_prod {F V I : Type} [Field F] (S : Finset I)
    (p : I → MvPolynomial V F) (K : ℕ) (h : ∀ i, fcCost (p i) K) :
    fcCost (∏ i ∈ S, p i) (1 + S.card * (K+1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using fcCost_C V (1:F)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    apply fcCost_mono (fcCost_mul (h i) ih)
    rw [Nat.add_mul]
    omega

theorem fcCost_scan {F V J : Type} [Field F] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → V) (u : J → V) (y : Fin n → V) (js : List J) :
    fcCost (fcScan s b (fun i => X (x i)) (fun j => X (u j))
      (fun i => X (y i)) js : MvPolynomial V F) (1 + js.length * (12 + 28*n)) := by
  classical
  have hit (j : J) :
      fcCost (fcHit (s j) (b j) (fun i => X (y i)) : MvPolynomial V F) (1 + n*6) := by
    have hl (i : Fin n) : fcCost (fcLit (b j i) (X (y i)) : MvPolynomial V F) 5 := by
      cases hb : b j i
      · exact fcCost_compl (fcCost_X (y i))
      · exact fcCost_mono (fcCost_X (y i)) (by decide)
    apply fcCost_mono (fcCost_prod (s j) _ 5 hl)
    have hc := Finset.card_le_univ (s j)
    simp only [Fintype.card_fin] at hc
    omega
  have rest (j : J) :
      fcCost (fcRest (s j) (fun i => X (x i)) (fun i => X (y i)) : MvPolynomial V F)
        (1 + n*16) := by
    let S := Finset.univ \ s j
    have hl (i : Fin n) : fcCost
        (X (y i) * X (x i) + (1-X (y i)) * (1-X (x i)) : MvPolynomial V F) 15 :=
      fcCost_add (fcCost_mul (fcCost_X _) (fcCost_X _))
        (fcCost_mul (fcCost_compl (fcCost_X _)) (fcCost_compl (fcCost_X _)))
    apply fcCost_mono (fcCost_prod S _ 15 hl)
    have hc := Finset.card_le_univ S
    simp only [Fintype.card_fin] at hc
    omega
  induction js with
  | nil => simpa [fcScan] using fcCost_C V (0:F)
  | cons j js ih =>
    apply fcCost_mono (fcCost_add (fcCost_mul (hit j) (fcCost_mul (fcCost_X (u j)) (rest j)))
      (fcCost_mul (fcCost_compl (hit j)) ih))
    simp only [List.length_cons, Nat.add_mul, one_mul]
    omega

theorem fcSize_bound (n : ℕ) : 1 + n*(12+28*n) ≤ n^64+64 := by
  by_cases h : n < 2
  · interval_cases n <;> decide
  have h₆ : 64 ≤ n^6 := calc
    64 = 2^6 := by decide
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have h₈ : n^8 ≤ n^64 := Nat.pow_le_pow_right (by omega) (by decide)
  have hu := Nat.mul_le_mul_left n (show 12+28*n ≤ 64*n by omega)
  calc
    1+n*(12+28*n) ≤ n*(64*n)+64 := by omega
    _ = n^2*64+64 := by ring
    _ ≤ n^2*n^6+64 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h₆) _
    _ = n^8+64 := by ring
    _ ≤ _ := Nat.add_le_add_right h₈ _

def fcFamily (F : Type) [Field F] (v m : ℕ → ℕ)
    (s : ∀ t, Fin (m t) → Finset (Fin (v t)))
    (b : ∀ t, Fin (m t) → Fin (v t) → Bool) (js : ∀ t, List (Fin (m t))) : Family F :=
  { vars := fun t => Fin (v t) ⊕ Fin (m t), poly := fun t => fcH F (s t) (b t) (js t) }

theorem fcFamily_vnp (F : Type) [Field F] (v m : ℕ → ℕ)
    (s : ∀ t, Fin (m t) → Finset (Fin (v t)))
    (b : ∀ t, Fin (m t) → Fin (v t) → Bool) (js : ∀ t, List (Fin (m t)))
    (hv : ∀ t, v t ≤ t) (hm : ∀ t, m t ≤ t) (hl : ∀ t, (js t).length ≤ t) :
    fcFamily F v m s b js ∈ VNP F := by
  refine ⟨v, fun t => fcG F (s t) (b t) (js t), ⟨64, fun t => ?_⟩,
    fun t => fcG_sum F (s t) (b t) (js t)⟩
  have hv' := hv t
  have hm' := hm t
  have hs := fcSize_bound t
  have hcost : fcCost (fcG F (s t) (b t) (js t)) (t^64+64) := by
    apply fcCost_mono (fcCost_scan (F := F) (s t) (b t) _ _ _ (js t))
    have hh := Nat.mul_le_mul (hl t) (show 12+28*v t ≤ 12+28*t by omega)
    omega
  refine ⟨?_, hcost.2, hcost.1⟩
  change Fintype.card ((Fin (v t) ⊕ Fin (m t)) ⊕ Fin (v t)) ≤ _
  simp only [Fintype.card_sum, Fintype.card_fin]
  have hh := Nat.mul_le_mul_left t (show 3 ≤ 12+28*t by omega)
  omega

end



end Problem
