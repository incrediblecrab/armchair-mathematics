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

set_option maxHeartbeats 1500000 in
theorem booleanInterpolant_mem_vnp {F : Type} [Field F]
    {V : ℕ → Type} [∀ n, Fintype (V n)] {r : ℕ → ℕ}
    (g : ∀ n, MvPolynomial (V n ⊕ Fin (r n)) F)
    (hg : ({ vars := fun n => V n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F) :
    ({ vars := fun n => V n ⊕ Fin (r n)
       poly := fun n => ∑ e : Fin (r n) → Bool,
         aeval (Sum.elim (fun v => (X (Sum.inl v) : MvPolynomial (V n ⊕ Fin (r n)) F))
           (fun i => if e i then 1 else 0)) (g n) *
         ∏ i : Fin (r n), if e i then X (Sum.inr i) else 1 - X (Sum.inr i) } :
      Family F) ∈ VNP F := by
  classical
  let Gate {W : Type} (l : ℕ → MvPolynomial W F) (k : ℕ) : Prop :=
    (∃ v : W, l k = X v) ∨ (∃ c : F, l k = C c) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨
    (∃ i < k, ∃ j < k, l k = l i * l j)
  have copyGate {W : Type} {l L : ℕ → MvPolynomial W F} {s k : ℕ}
      (φ : ℕ → ℕ) (hφ : StrictMono φ) (hL : ∀ j < s, L (φ j) = l j)
      (hk : k < s) (h : Gate l k) : Gate L (φ k) := by
    rcases h with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl ⟨v, (hL k hk).trans hv⟩
    · exact Or.inr (Or.inl ⟨c, (hL k hk).trans hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨φ i, hφ hi, φ j, hφ hj, by
        rw [hL k hk, hL i (hi.trans hk), hL j (hj.trans hk), he]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨φ i, hφ hi, φ j, hφ hj, by
        rw [hL k hk, hL i (hi.trans hk), hL j (hj.trans hk), he]⟩))
  have pad {W : Type} {p : MvPolynomial W F} {s t : ℕ}
      (h : Computes p s) (hst : s ≤ t) : Computes p t := by
    obtain ⟨l, hl, k, hk, he⟩ := h
    let L (i : ℕ) := if i < s then l i else C (0 : F)
    have hL (i : ℕ) (hi : i < s) : L i = l i := if_pos hi
    refine ⟨L, ?_, k, hk.trans_le hst, (hL k hk).trans he⟩
    intro i _
    by_cases hi : i < s
    · exact copyGate (l := l) (L := L) id strictMono_id hL hi (hl i hi)
    · exact Or.inr (Or.inl ⟨0, if_neg hi⟩)
  have joinGate {W : Type} {p q : MvPolynomial W F} {s t : ℕ}
      (hp : Computes p s) (hq : Computes q t) (b : Bool) :
      Computes (if b then p * q else p + q) (s + t + 1) := by
    obtain ⟨l, hl, i, hi, he⟩ := hp
    obtain ⟨m, hm, j, hj, hf⟩ := hq
    let L (k : ℕ) := if k < s then l k else if k < s + t then m (k - s)
      else if b then p * q else p + q
    have hleft (k : ℕ) (hk : k < s) : L k = l k := if_pos hk
    have hright (k : ℕ) (hk : k < t) : L (s + k) = m k := by
      have h₀ : ¬ s + k < s := by omega
      have h₁ : s + k < s + t := by omega
      simp [L, h₀, h₁]
    have hlast : L (s + t) = (if b then p * q else p + q) := by
      have h₀ : ¬ s + t < s := by omega
      simp [L, h₀]
    refine ⟨L, ?_, s + t, by omega, hlast⟩
    intro k hk
    by_cases hs : k < s
    · exact copyGate (l := l) (L := L) id strictMono_id hleft hs (hl k hs)
    · by_cases ht : k < s + t
      · obtain ⟨u, rfl⟩ : ∃ u, k = s + u := ⟨k - s, by omega⟩
        have hu : u < t := by omega
        exact copyGate (l := m) (L := L) (fun a => s + a)
          (by intro a b hab; exact Nat.add_lt_add_left hab s) hright hu (hm u hu)
      · have h : k = s + t := by omega
        subst k
        have hi' : L i = p := (hleft i hi).trans he
        have hj' : L (s + j) = q := (hright j hj).trans hf
        by_cases hb : b = true
        · exact Or.inr (Or.inr (Or.inr ⟨i, by omega, s + j, by omega, by
            simp [hlast, hi', hj', hb]⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨i, by omega, s + j, by omega, by
            simp [hlast, hi', hj', hb]⟩))
  have addGate {W : Type} {p q : MvPolynomial W F} {s t : ℕ}
      (hp : Computes p s) (hq : Computes q t) :
      Computes (p + q) (s + t + 1) := joinGate hp hq false
  have mulGate {W : Type} {p q : MvPolynomial W F} {s t : ℕ}
      (hp : Computes p s) (hq : Computes q t) :
      Computes (p * q) (s + t + 1) := joinGate hp hq true
  have varGate {W : Type} (w : W) : Computes (X w : MvPolynomial W F) 1 :=
    ⟨fun _ => X w, fun _ _ => Or.inl ⟨w, rfl⟩, 0, by decide, rfl⟩
  have constGate {W : Type} (c : F) : Computes (C c : MvPolynomial W F) 1 :=
    ⟨fun _ => C c, fun _ _ => Or.inr (Or.inl ⟨c, rfl⟩), 0, by decide, rfl⟩
  have subGate {W : Type} (w : W) : Computes (1 - X w : MvPolynomial W F) 5 := by
    simpa [sub_eq_add_neg] using addGate (constGate (W := W) 1)
      (mulGate (constGate (W := W) (-1)) (varGate w))
  -- At a Boolean value of b, this selects either z or its complement.
  let K {W : Type} (z b : W) : MvPolynomial W F :=
    X z * X b + (1 - X z) * (1 - X b)
  have sizeK {W : Type} (z b : W) : Computes (K z b) 15 :=
    addGate (mulGate (varGate z) (varGate b)) (mulGate (subGate z) (subGate b))
  have degreeK {W : Type} (z b : W) : (K z b).totalDegree ≤ 2 := by
    have hs (w : W) : (1 - X w : MvPolynomial W F).totalDegree ≤ 1 := by
      calc
        _ = (1 + C (-1 : F) * X w : MvPolynomial W F).totalDegree := by
          simp [sub_eq_add_neg]
        _ ≤ max _ _ := MvPolynomial.totalDegree_add _ _
        _ ≤ 1 := max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hs z) (hs b))))
  have accumulate {I W : Type} (z b : I → W) (p : MvPolynomial W F) {s : ℕ}
      (hp : Computes p s) (t : Finset I) :
      Computes (p * ∏ i ∈ t, K (z i) (b i)) (s + 16 * t.card) ∧
      (p * ∏ i ∈ t, K (z i) (b i)).totalDegree ≤ p.totalDegree + 2 * t.card := by
    induction t using Finset.induction_on with
    | empty => simpa using And.intro hp (Nat.le_refl p.totalDegree)
    | @insert i t hi ih =>
      have hprod : p * ∏ j ∈ insert i t, K (z j) (b j) =
          (p * ∏ j ∈ t, K (z j) (b j)) * K (z i) (b i) := by
        rw [Finset.prod_insert hi]
        ac_rfl
      have hcard : (insert i t).card = t.card + 1 := by simp [hi]
      rw [hprod, hcard]
      obtain ⟨hc, hd⟩ := ih
      constructor
      · convert mulGate hc (sizeK (z i) (b i)) using 1 <;> omega
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          have := degreeK (z i) (b i)
          omega)
  obtain ⟨a, ha⟩ := hg
  let A := a + 5 + 17 * (a + 1)
  have budget (n : ℕ) : 17 * (n ^ a + a) ≤ n ^ A + A := by
    by_cases hn : n ≤ 1
    · have h : n ^ a ≤ 1 := by simpa using Nat.pow_le_pow_left hn a
      dsimp [A]
      omega
    · have hpow : 17 ≤ n ^ 5 := calc
        17 ≤ 2 ^ 5 := by decide
        _ ≤ n ^ 5 := Nat.pow_le_pow_left (by omega) _
      have hmain : n ^ a * 17 ≤ n ^ A := calc
        _ ≤ n ^ a * n ^ 5 := Nat.mul_le_mul_left _ hpow
        _ = n ^ (a + 5) := (pow_add n a 5).symm
        _ ≤ n ^ A := Nat.pow_le_pow_right (by omega) (by dsimp [A]; omega)
      dsimp [A] at hmain ⊢
      omega
  let embed (n : ℕ) : V n ⊕ Fin (r n) → (V n ⊕ Fin (r n)) ⊕ Fin (r n) :=
    Sum.elim (fun v => Sum.inl (Sum.inl v)) Sum.inr
  let z (n : ℕ) (i : Fin (r n)) : (V n ⊕ Fin (r n)) ⊕ Fin (r n) := .inl (.inr i)
  let b (n : ℕ) (i : Fin (r n)) : (V n ⊕ Fin (r n)) ⊕ Fin (r n) := .inr i
  let G (n : ℕ) := rename (embed n) (g n) * ∏ i : Fin (r n), K (z n i) (b n i)
  refine ⟨r, G, ⟨A, ?_⟩, ?_⟩
  · intro n
    obtain ⟨hv, hd, hs⟩ := ha n
    change Fintype.card (V n ⊕ Fin (r n)) ≤ n ^ a + a at hv
    have hcount : Fintype.card (V n) + r n ≤ n ^ a + a := by simpa using hv
    have hren : (rename (embed n) (g n)).totalDegree ≤ n ^ a + a :=
      (MvPolynomial.totalDegree_rename_le _ _).trans hd
    obtain ⟨hgate, hdeg⟩ := accumulate (z n) (b n) (rename (embed n) (g n))
      (computes_rename (embed n) hs) Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hgate hdeg
    have hbig := budget n
    refine ⟨?_, hdeg.trans (by omega), pad hgate (by omega)⟩
    change Fintype.card ((V n ⊕ Fin (r n)) ⊕ Fin (r n)) ≤ n ^ A + A
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · intro n
    apply Finset.sum_congr rfl
    intro e _
    let E : MvPolynomial ((V n ⊕ Fin (r n)) ⊕ Fin (r n)) F →ₐ[F]
        MvPolynomial (V n ⊕ Fin (r n)) F :=
      aeval (Sum.elim X fun i => if e i then 1 else 0)
    let E₀ : MvPolynomial (V n ⊕ Fin (r n)) F →ₐ[F] MvPolynomial (V n ⊕ Fin (r n)) F :=
      aeval (Sum.elim (fun v => X (Sum.inl v)) fun i => if e i then 1 else 0)
    have evalRename (p : MvPolynomial (V n ⊕ Fin (r n)) F) :
        E (rename (embed n) p) = E₀ p := by
      induction p using MvPolynomial.induction_on with
      | C c => simp [E, E₀]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v ih =>
        simp only [map_mul, MvPolynomial.rename_X, ih]
        cases v <;> simp [E, E₀, embed]
    change E₀ (g n) * (∏ i : Fin (r n), if e i then X (Sum.inr i) else 1 - X (Sum.inr i)) =
      E (G n)
    simp only [G, map_mul, map_prod, evalRename]
    apply congrArg (fun q => E₀ (g n) * q)
    apply Finset.prod_congr rfl
    intro i _
    cases he : e i <;> simp [K, E, z, b, he]



end Problem
