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

namespace ML
noncomputable section

variable {F V W : Type} [Field F] {r : ℕ}

def bit (w : Fin r → Bool) : MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
  aeval (Sum.elim X fun i => if w i then 1 else 0)

def factor (b : Bool) (i : Fin r) : MvPolynomial (V ⊕ Fin r) F :=
  if b then X (.inr i) else 1 - X (.inr i)

def table (f : (Fin r → Bool) → MvPolynomial V F) : MvPolynomial (V ⊕ Fin r) F :=
  ∑ e, rename Sum.inl (f e) * ∏ i, factor (e i) i

def oldVar : V ⊕ Fin r → (V ⊕ Fin r) ⊕ Fin r :=
  Sum.elim (fun v => .inl (.inl v)) Sum.inr

def kernel (i : Fin r) : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F :=
  let y := X (Sum.inr i)
  let z := X (Sum.inl (Sum.inr i))
  (1-y)*(1-z) + y*z

def verifier (q : MvPolynomial (V ⊕ Fin r) F) :=
  rename oldVar q * ∏ i : Fin r, kernel i

theorem bit_old (w : Fin r → Bool) (q : MvPolynomial (V ⊕ Fin r) F) :
    bit w (rename oldVar q) = rename Sum.inl (bit w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [bit]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp]
    congr 1
    cases v with
    | inl v => simp [bit, oldVar]
    | inr i => cases h : w i <;> simp [bit, oldVar, h]

theorem bit_kernel (w : Fin r → Bool) (i : Fin r) :
    bit (F := F) (V := V ⊕ Fin r) w (kernel i) = factor (w i) i := by
  cases h : w i <;> simp [bit, factor, kernel, h]

theorem verifier_sum (q : MvPolynomial (V ⊕ Fin r) F) :
    table (fun e => bit e q) = ∑ e, bit e (verifier q) := by
  classical
  simp only [table, verifier, map_mul, bit_old, map_prod, bit_kernel]

theorem sum_deg {I : Type} (u : Finset I) (p : I → MvPolynomial V F) (d : ℕ)
    (h : ∀ i ∈ u, (p i).totalDegree ≤ d) : (∑ i ∈ u, p i).totalDegree ≤ d := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem prod_deg {I : Type} (u : Finset I) (p : I → MvPolynomial V F) (d : I → ℕ)
    (h : ∀ i ∈ u, (p i).totalDegree ≤ d i) : (∏ i ∈ u, p i).totalDegree ≤ ∑ i ∈ u, d i := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem degree_subst (σ : W → MvPolynomial V F) (hσ : ∀ i, (σ i).totalDegree ≤ 1)
    (p : MvPolynomial W F) : (aeval σ p).totalDegree ≤ p.totalDegree := by
  classical
  have hp (i : W) (n : ℕ) : ((σ i)^n).totalDegree ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add ih (hσ i))
  have eqn : aeval σ p = ∑ d ∈ p.support, aeval σ (monomial d (p.coeff d)) := by
    rw [← map_sum]
    exact congrArg (aeval σ) p.as_sum
  rw [eqn]
  apply sum_deg
  intro d hd
  rw [aeval_monomial]
  apply (totalDegree_mul _ _).trans
  change (C (p.coeff d) : MvPolynomial V F).totalDegree + _ ≤ _
  simp only [totalDegree_C, Nat.zero_add]
  exact (prod_deg d.support (fun i => (σ i)^(d i)) (fun i => d i)
    (fun i _ => hp i (d i))).trans (le_totalDegree hd)

theorem bit_degree (e : Fin r → Bool) (p : MvPolynomial (V ⊕ Fin r) F) :
    (bit e p).totalDegree ≤ p.totalDegree := by
  apply degree_subst
  rintro (v | i)
  · simp
  · cases h : e i <;> simp [h]

theorem pad {p : MvPolynomial V F} {s t : ℕ} (h : Computes p s) (hst : s ≤ t) :
    Computes p t := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  let L := fun i => if i < s then l i else C 0
  refine ⟨L, ?_, k, hk.trans_le hst, by simpa [L, hk] using hout⟩
  intro i _
  by_cases hi : i < s
  · rcases hl i hi with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩
    · exact Or.inl ⟨v, by simpa [L,hi] using hv⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [L,hi] using hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a,ha,b,hb,by simpa [L,hi,ha.trans hi,hb.trans hi] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a,ha,b,hb,by simpa [L,hi,ha.trans hi,hb.trans hi] using he⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [L,hi]⟩)

theorem subst_cost (σ : W → MvPolynomial V F)
    (hσ : ∀ v, (∃ i, σ v = X i) ∨ ∃ c, σ v = C c)
    {p : MvPolynomial W F} {s : ℕ} (h : Computes p s) : Computes (aeval σ p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  refine ⟨fun i => aeval σ (l i), ?_, k, hk, congrArg (aeval σ) hout⟩
  intro i hi
  rcases hl i hi with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩
  · rw [hv, aeval_X]
    exact (hσ v).elim Or.inl (Or.inr ∘ Or.inl)
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a,ha,b,hb,by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,ha,b,hb,by simp [he]⟩))

theorem absorb (a c k : ℕ) : ∃ b : ℕ, ∀ n : ℕ, c*(n^a+a+1)^k ≤ n^b+b := by
  let M := c*(a+2)^k
  let b := a*k+M
  refine ⟨b, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have hpow : n^a ≤ 1^a := by gcongr
    simp only [one_pow] at hpow
    have hu : n^a+a+1 ≤ a+2 := by omega
    have hM : c*(n^a+a+1)^k ≤ M := by dsimp [M]; gcongr
    dsimp [b]
    omega
  · have hn' : 2 ≤ n := by omega
    have hpos : 0 < n := by omega
    have ha : 1 ≤ n^a := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    have hmul := Nat.mul_le_mul_right (a+1) ha
    have hu : n^a+a+1 ≤ n^a*(a+2) := by nlinarith
    have hM : M ≤ n^M := calc
      M ≤ 2^M := Nat.lt_two_pow_self.le
      _ ≤ n^M := by gcongr
    calc
      c*(n^a+a+1)^k ≤ c*(n^a*(a+2))^k := by gcongr
      _ = n^(a*k)*M := by dsimp [M]; rw [mul_pow, pow_mul]; ring
      _ ≤ n^(a*k)*n^M := Nat.mul_le_mul_left _ hM
      _ = n^b := (pow_add _ _ _).symm
      _ ≤ n^b+b := by omega

def TableClosure (F : Type) [Field F] : Prop :=
  ∀ (V : ℕ → Type) [∀ n, Fintype (V n)] (r : ℕ → ℕ)
    (q : ∀ n, MvPolynomial (V n ⊕ Fin (r n)) F),
    ({vars := fun n => V n ⊕ Fin (r n), poly := q} : Family F) ∈ VP F →
    ({vars := fun n => V n ⊕ Fin (r n), poly := fun n => table (fun e => bit e (q n))} :
      Family F) ∈ VP F

theorem closure_iff_of_bounds
    (enc : ∀ {V : Type} {r s : ℕ} {q : MvPolynomial (V ⊕ Fin r) F},
      Computes q s → Computes (verifier q) (s+(r*16+1)+1))
    (deg : ∀ {V : Type} {r : ℕ} (q : MvPolynomial (V ⊕ Fin r) F),
      (verifier q).totalDegree ≤ q.totalDegree+r*2)
    (dec : ∀ {V : Type} {r s : ℕ} (f : (Fin r → Bool) → MvPolynomial V F),
      Computes (table f) s → Computes (∑ e, f e) (s*((r+1)*(2*(r+1)+1))+2)) :
    VP F = VNP F ↔ TableClosure F := by
  classical
  constructor
  · intro eqc V inst r q hq
    rw [eqc]
    refine ⟨r, fun n => verifier (q n), ?_, fun n => verifier_sum (q n)⟩
    obtain ⟨a, ha⟩ := hq
    obtain ⟨b, hb⟩ := absorb a 32 1
    refine ⟨b, fun n => ?_⟩
    obtain ⟨hv, hd, hs⟩ := ha n
    change Fintype.card (V n ⊕ Fin (r n)) ≤ n^a+a at hv
    change (q n).totalDegree ≤ n^a+a at hd
    change Computes (q n) (n^a+a) at hs
    simp only [Fintype.card_sum, Fintype.card_fin] at hv
    have h := hb n
    simp only [pow_one] at h
    change Fintype.card ((V n ⊕ Fin (r n)) ⊕ Fin (r n)) ≤ _ ∧
      (verifier (q n)).totalDegree ≤ _ ∧ Computes (verifier (q n)) _
    simp only [Fintype.card_sum, Fintype.card_fin]
    refine ⟨by omega, (deg _).trans (by omega), pad (enc hs) (by omega)⟩
  · intro hc
    apply Set.Subset.antisymm (vp_subset_vnp F)
    intro f hf
    obtain ⟨r, q, hq, he⟩ := hf
    let vals (n : ℕ) (e : Fin (r n) → Bool) := bit e (q n)
    have htab := hc f.vars r q hq
    obtain ⟨a, ha⟩ := htab
    obtain ⟨a₀, ha₀⟩ := hq
    let A := max a a₀
    obtain ⟨b, hb⟩ := absorb A 32 3
    refine ⟨b, fun n => ?_⟩
    let s := n^a+a
    let S := n^A+A
    obtain ⟨hv, _, hs⟩ := ha n
    change Fintype.card (f.vars n ⊕ Fin (r n)) ≤ s at hv
    simp only [Fintype.card_sum, Fintype.card_fin] at hv
    change Computes (table (vals n)) s at hs
    have mono (k : ℕ) (hk : k ≤ A) : n^k+k ≤ S := by
      by_cases hn : n = 0
      · subst n
        by_cases hk0 : k = 0
        · subst k
          cases hA : A <;> simp [S, hA]
        · have hA : A ≠ 0 := by omega
          simp [S, hk0, hA, hk]
      · exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) hk) hk
    have hsS : s ≤ S := mono a (le_max_left ..)
    have hqS := mono a₀ (le_max_right ..)
    have hd := (ha₀ n).2.1
    change (q n).totalDegree ≤ n^a₀+a₀ at hd
    have hsmall : S ≤ 32*(S+1)^3 := by ring_nf; omega
    have hbig := hb n
    change 32*(S+1)^3 ≤ _ at hbig
    have hsum : f.poly n = ∑ e, vals n e := he n
    rw [hsum]
    refine ⟨by omega, sum_deg _ _ _ (fun e _ => (bit_degree e (q n)).trans (by omega)),
      pad (dec (vals n) hs) ?_⟩
    apply le_trans _ hbig
    calc
      s*((r n+1)*(2*(r n+1)+1))+2 ≤ S*((S+1)*(2*(S+1)+1))+2 := by gcongr <;> omega
      _ ≤ 32*(S+1)^3 := by ring_nf; omega

#check CharP.of_prime_eq_zero
#check ringChar.spec
#check CharP.charP_iff_prime_eq_zero

end
end ML



end Problem
