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

namespace MomentCubature

variable {R S : Type} [CommRing R] [CommRing S]

-- At m = -1 over ZMod 3, a power x^j is defective exactly when j is positive and even.
noncomputable def momentDefects {n : ℕ} (m : R) (u : Fin n → R → R) : ℕ := by
  classical
  exact ∑ i, if u i 0 + u i 1 = 2 * u i m then 0 else 1

private abbrev Probes (R : Type) (n : ℕ) := List (R × (Fin n → R))

private def pushNode {n : ℕ} (a x : R) (q : Probes R n) : Probes R (n+1) :=
  q.map fun z => (a * z.1, Fin.cons x z.2)

private def probes (m : R) : (n t : ℕ) → Probes R n
  | 0, _ => [(1, Fin.elim0)]
  | n+1, 0 => pushNode 2 m (probes m n 0)
  | n+1, t+1 =>
      pushNode 2 m (probes m n (t+1)) ++
      pushNode 1 0 (probes m n t) ++
      pushNode 1 1 (probes m n t) ++
      pushNode (-2) m (probes m n t)

private theorem probes_length (m : R) (n t : ℕ) :
    (probes m n t).length ≤ (1 + 3*n)^t := by
  induction n generalizing t with
  | zero => simp [probes]
  | succ n ih =>
    cases t with
    | zero => simpa [probes, pushNode] using ih 0
    | succ t =>
      simp only [probes, List.length_append, pushNode, List.length_map]
      have h₀ := ih t
      have h₁ := ih (t+1)
      have hp : (1 + 3*n)^t ≤ (1 + 3*(n+1))^t :=
        Nat.pow_le_pow_left (by omega) _
      calc
        _ ≤ (1 + 3*n)^(t+1) + (1 + 3*n)^t + (1 + 3*n)^t + (1 + 3*n)^t := by
          omega
        _ = (1 + 3*n)^t * (1 + 3*(n+1)) := by rw [pow_succ]; ring
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hp

private def measure {n : ℕ} (φ : R →+* S) (q : Probes R n)
    (f : (Fin n → R) → S) : S :=
  (q.map fun z => φ z.1 * f z.2).sum

private def sample {n : ℕ} (q : Probes R n) (f : (Fin n → R) → R) : R :=
  measure (RingHom.id R) q f

private def tensor {n : ℕ} (u : Fin n → R → R) (z : Fin n → R) : R :=
  ∏ i, u i (z i)

private theorem sample_append {n : ℕ} (q l : Probes R n) (f : (Fin n → R) → R) :
    sample (q ++ l) f = sample q f + sample l f := by
  simp [sample, measure]

private theorem sample_pushNode {n : ℕ} (a x : R) (q : Probes R n)
    (u : Fin (n+1) → R → R) :
    sample (pushNode a x q) (tensor u) =
      (a * u 0 x) * sample q (tensor (fun i => u i.succ)) := by
  induction q with
  | nil => simp [pushNode, sample, measure]
  | cons z q ih =>
    change (a * z.1) * tensor u (Fin.cons x z.2) +
        sample (pushNode a x q) (tensor u) =
      (a * u 0 x) * (z.1 * tensor (fun i => u i.succ) z.2 +
        sample q (tensor (fun i => u i.succ)))
    have hh : tensor u (Fin.cons x z.2) = u 0 x * tensor (fun i => u i.succ) z.2 := by
      simp only [tensor, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ih, hh]
    ring

private theorem sparse_tensor (m : R) (n t : ℕ) (u : Fin n → R → R)
    (h : momentDefects m u ≤ t) :
    sample (probes m n t) (tensor u) = ∏ i, (u i 0 + u i 1) := by
  classical
  induction n generalizing t with
  | zero => simp [probes, sample, measure, tensor]
  | succ n ih =>
    let v : Fin n → R → R := fun i => u i.succ
    have hs : momentDefects m u =
        (if u 0 0 + u 0 1 = 2 * u 0 m then 0 else 1) + momentDefects m v := by
      simp only [momentDefects, Fin.sum_univ_succ, v]
    have ht : momentDefects m v ≤ t := by omega
    rw [Fin.prod_univ_succ]
    cases t with
    | zero =>
      have good : u 0 0 + u 0 1 = 2 * u 0 m := by
        by_contra hb
        rw [if_neg hb] at hs
        omega
      rw [probes, sample_pushNode]
      change (2 * u 0 m) * sample (probes m n 0) (tensor v) = _
      rw [ih 0 v ht, good]
    | succ t =>
      have step : sample (probes m (n+1) (t+1)) (tensor u) =
          (2 * u 0 m) * sample (probes m n (t+1)) (tensor v) +
          ((u 0 0 + u 0 1) - 2 * u 0 m) * sample (probes m n t) (tensor v) := by
        simp only [probes, sample_append, sample_pushNode, v]
        ring
      rw [step, ih (t+1) v ht]
      by_cases good : u 0 0 + u 0 1 = 2 * u 0 m
      · rw [good, sub_self, zero_mul, add_zero]
      · rw [if_neg good] at hs
        have ht' : momentDefects m v ≤ t := by omega
        rw [ih t v ht']
        ring

private theorem cube_tensor {n : ℕ} (u : Fin n → R → R) :
    (∑ e : Fin n → Bool, tensor u (fun i => if e i then 1 else 0)) =
      ∏ i, (u i 0 + u i 1) := by
  classical
  let a (i : Fin n) (b : Bool) : R := u i (if b then 1 else 0)
  have hu : (Finset.univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  have ha (i : Fin n) : u i 0 + u i 1 = ∑ b : Bool, a i b := by
    simp [hu, a, add_comm]
  simp only [ha]
  change (∑ e : Fin n → Bool, ∏ i, a i (e i)) = ∏ i, ∑ b : Bool, a i b
  symm
  first
  | exact Fintype.prod_sum _
  | exact Finset.prod_univ_sum _
  | exact?

private theorem measure_factor {n : ℕ} (φ : R →+* S) (q : Probes R n)
    (c : S) (g : (Fin n → R) → R) :
    measure φ q (fun z => c * φ (g z)) = c * φ (sample q g) := by
  induction q with
  | nil => simp [measure, sample]
  | cons z q ih =>
    change φ z.1 * (c * φ (g z.2)) + measure φ q (fun z => c * φ (g z)) =
      c * φ (z.1 * g z.2 + sample q g)
    rw [ih, map_add, map_mul]
    ring

private theorem measure_sum {n : ℕ} {ι : Type} (φ : R →+* S) (q : Probes R n)
    (s : Finset ι) (f : ι → (Fin n → R) → S) :
    measure φ q (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, measure φ q (f i) := by
  induction q with
  | nil => simp [measure]
  | cons z q ih =>
    change φ z.1 * (∑ i ∈ s, f i z.2) + measure φ q (fun y => ∑ i ∈ s, f i y) =
      ∑ i ∈ s, (φ z.1 * f i z.2 + measure φ q (f i))
    rw [ih, Finset.mul_sum, Finset.sum_add_distrib]

private theorem monomial_tensor {V : Type} [Fintype V] {n : ℕ} (z : Fin n → R)
    (d : (V ⊕ Fin n) →₀ ℕ) (c : R) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => C (z i))) (monomial d c) =
      (C c * ∏ j : V, X j ^ d (.inl j)) *
        C (tensor (fun i x => x ^ d (.inr i)) z) := by
  classical
  let w : V ⊕ Fin n → MvPolynomial V R := Sum.elim X (fun i => C (z i))
  change aeval w (monomial d c) = _
  rw [aeval_monomial]
  have hp : d.prod (fun j k => w j ^ k) = ∏ j, w j ^ d j := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : d j = 0 := by simpa [Finsupp.mem_support_iff] using hj
    simp [hz]
  change C c * d.prod (fun j k => w j ^ k) = _
  rw [hp, Fintype.prod_sum_type]
  simp [w, tensor, mul_assoc]

-- The same polynomial-size list works for every verifier at this arity and
-- defect budget. The exceptional indices need not be shared by its monomials.
theorem sparse_boolean_cubature (m : R) (n t : ℕ) :
    ∃ q : List (R × (Fin n → R)), q.length ≤ (1 + 3*n)^t ∧
      ∀ {V : Type} [Fintype V] (p : MvPolynomial (V ⊕ Fin n) R),
        (∀ d ∈ p.support, momentDefects m (fun i x => x ^ d (.inr i)) ≤ t) →
        (∑ e : Fin n → Bool, aeval (Sum.elim (X : V → MvPolynomial V R)
          (fun i => if e i then 1 else 0)) p) =
          (q.map fun z => C z.1 * aeval (Sum.elim (X : V → MvPolynomial V R)
            (fun i => C (z.2 i))) p).sum := by
  classical
  refine ⟨probes m n t, probes_length m n t, ?_⟩
  intro V inst p h
  let φ : R →+* MvPolynomial V R := C
  let A (z : Fin n → R) : MvPolynomial (V ⊕ Fin n) R →ₐ[R] MvPolynomial V R :=
    aeval (Sum.elim X (fun i => C (z i)))
  let B (e : Fin n → Bool) (i : Fin n) : R := if e i then 1 else 0
  let c : ((V ⊕ Fin n) →₀ ℕ) → R := by
    first | exact fun d => p.coeff d | exact fun d => coeff d p
  let W (d : (V ⊕ Fin n) →₀ ℕ) : MvPolynomial V R :=
    C (c d) * ∏ j : V, X j ^ d (.inl j)
  let u (d : (V ⊕ Fin n) →₀ ℕ) (i : Fin n) (x : R) := x ^ d (.inr i)
  let term (d : (V ⊕ Fin n) →₀ ℕ) (z : Fin n → R) := W d * φ (tensor (u d) z)
  have expand (z : Fin n → R) : A z p = ∑ d ∈ p.support, term d z := by
    calc
      _ = A z (∑ d ∈ p.support, monomial d (c d)) := congrArg (A z) p.as_sum
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun d _ => monomial_tensor z d (c d)
  have bits (e : Fin n → Bool) :
      aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0)) p =
        A (B e) p := by
    have hh : (fun i : Fin n => if e i then (1 : MvPolynomial V R) else 0) =
        fun i => C (B e i) := by
      funext i
      cases he : e i <;> simp [B, he]
    rw [hh]
  change (∑ e : Fin n → Bool, _) = measure φ (probes m n t) (fun z => A z p)
  simp_rw [bits, expand]
  rw [Finset.sum_comm, measure_sum]
  apply Finset.sum_congr rfl
  intro d hd
  change (∑ e : Fin n → Bool, W d * φ (tensor (u d) (B e))) =
    measure φ (probes m n t) (fun z => W d * φ (tensor (u d) z))
  rw [← Finset.mul_sum, ← map_sum, measure_factor, sparse_tensor m n t (u d) (h d hd)]
  exact congrArg (fun x : R => W d * φ x) (cube_tensor (u d))

end MomentCubature



end Problem
