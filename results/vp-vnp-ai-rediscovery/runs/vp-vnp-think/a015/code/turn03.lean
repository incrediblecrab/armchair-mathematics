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

namespace FiniteScalarDescent

open MvPolynomial

variable {K L V : Type} [Field K] [Field L] [Algebra K L]

private def Seen (l : ℕ → MvPolynomial V K) (n : ℕ) : Set (MvPolynomial V K) :=
  {p | ∃ i < n, l i = p}

private def Gate (T : Set (MvPolynomial V K)) (p : MvPolynomial V K) : Prop :=
  (∃ v, p = X v) ∨ (∃ a, p = C a) ∨
  (∃ x ∈ T, ∃ y ∈ T, p = x + y) ∨ (∃ x ∈ T, ∃ y ∈ T, p = x * y)

private def Pool (n : ℕ) (T : Set (MvPolynomial V K)) : Prop :=
  ∃ l, (∀ j, Gate (Seen l j) (l j)) ∧ T ⊆ Seen l n

private theorem gateMono {T U : Set (MvPolynomial V K)} {p} (h : T ⊆ U)
    (hp : Gate T p) : Gate U p := by
  rcases hp with hx | hc | ⟨x, hx, y, hy, e⟩ | ⟨x, hx, y, hy, e⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨x, h hx, y, h hy, e⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, h hx, y, h hy, e⟩))

private theorem emptyPool : Pool 0 (∅ : Set (MvPolynomial V K)) :=
  ⟨fun _ => C 0, fun _ => Or.inr (Or.inl ⟨0, rfl⟩), Set.empty_subset _⟩

private theorem relax {n m : ℕ} {T U : Set (MvPolynomial V K)}
    (h : Pool n T) (hn : n ≤ m) (hu : U ⊆ T) : Pool m U := by
  obtain ⟨l, hl, hT⟩ := h
  refine ⟨l, hl, ?_⟩
  intro p hp
  obtain ⟨i, hi, e⟩ := hT (hu hp)
  exact ⟨i, hi.trans_le hn, e⟩

private theorem appendGate {n : ℕ} {T : Set (MvPolynomial V K)} {p}
    (h : Pool n T) (hp : Gate T p) : Pool (n + 1) (insert p T) := by
  obtain ⟨l, hl, hT⟩ := h
  let f (j : ℕ) := if j < n then l j else if j = n then p else C 0
  have old (j : ℕ) (hj : j ≤ n) : Seen l j ⊆ Seen f j := by
    rintro q ⟨i, hi, e⟩
    exact ⟨i, hi, by simpa [f, hi.trans_le hj] using e⟩
  refine ⟨f, ?_, ?_⟩
  · intro j
    by_cases hj : j < n
    · simpa only [f, if_pos hj] using gateMono (old j hj.le) (hl j)
    · by_cases he : j = n
      · subst j
        simpa [f] using gateMono (hT.trans (old n le_rfl)) hp
      · exact Or.inr (Or.inl ⟨0, by simp [f, hj, he]⟩)
  · intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨n, by omega, by simp [f]⟩
    · obtain ⟨i, hi, e⟩ := old n le_rfl (hT hq)
      exact ⟨i, by omega, e⟩

private theorem readPool {n : ℕ} {T : Set (MvPolynomial V K)} {p}
    (h : Pool n T) (hp : p ∈ T) : Computes p n := by
  obtain ⟨l, hl, hT⟩ := h
  refine ⟨l, ?_, hT hp⟩
  intro j _
  rcases hl j with hx | hc |
    ⟨x, ⟨a, ha, ea⟩, y, ⟨b, hb, eb⟩, e⟩ |
    ⟨x, ⟨a, ha, ea⟩, y, ⟨b, hb, eb⟩, e⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by simpa only [ea, eb] using e⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by simpa only [ea, eb] using e⟩))

private def Emit (T : Set (MvPolynomial V K)) (c : ℕ) (p : MvPolynomial V K) : Prop :=
  ∀ ⦃n U⦄, Pool n U → T ⊆ U → Pool (n + c) (insert p U)

private theorem eBound {T : Set (MvPolynomial V K)} {a b p}
    (h : Emit T a p) (hab : a ≤ b) : Emit T b p := by
  intro n U hn hu
  exact relax (h hn hu) (Nat.add_le_add_left hab n) (fun _ hx => hx)

private theorem eRef {T : Set (MvPolynomial V K)} {p} (hp : p ∈ T) : Emit T 0 p := by
  intro n U hn hu
  apply relax hn (by omega)
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact hu hp
  · exact hx

private theorem eConst (T : Set (MvPolynomial V K)) (a : K) : Emit T 1 (C a) := by
  intro n U hn _
  exact appendGate hn (Or.inr (Or.inl ⟨a, rfl⟩))

private theorem eVar (T : Set (MvPolynomial V K)) (v : V) : Emit T 1 (X v) := by
  intro n U hn _
  exact appendGate hn (Or.inl ⟨v, rfl⟩)

private theorem ePair {T : Set (MvPolynomial V K)} {p q z a b}
    (hp : Emit T a p) (hq : Emit T b q)
    (hz : ∀ W : Set (MvPolynomial V K), p ∈ W → q ∈ W → Gate W z) :
    Emit T (a + b + 1) z := by
  intro n U hn hu
  have h₁ := hp hn hu
  have h₂ := hq h₁ (fun x hx => Set.mem_insert_of_mem _ (hu hx))
  have h₃ := appendGate h₂ (hz _ (by simp) (by simp))
  apply relax h₃ (by omega)
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · simp
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx))

private theorem eAdd {T : Set (MvPolynomial V K)} {p q a b}
    (hp : Emit T a p) (hq : Emit T b q) : Emit T (a + b + 1) (p + q) :=
  ePair hp hq fun _ h h' => Or.inr (Or.inr (Or.inl ⟨p, h, q, h', rfl⟩))

private theorem eMul {T : Set (MvPolynomial V K)} {p q a b}
    (hp : Emit T a p) (hq : Emit T b q) : Emit T (a + b + 1) (p * q) :=
  ePair hp hq fun _ h h' => Or.inr (Or.inr (Or.inr ⟨p, h, q, h', rfl⟩))

private theorem eSum (d c : ℕ) (T : Set (MvPolynomial V K))
    (u : Fin d → MvPolynomial V K) (hu : ∀ i, Emit T c (u i)) :
    Emit T (1 + d * (c + 1)) (∑ i, u i) := by
  induction d with
  | zero =>
    intro n U hn _
    simpa using appendGate (p := (C 0 : MvPolynomial V K)) hn
      (Or.inr (Or.inl ⟨0, rfl⟩))
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    have hcost : 1 + (d + 1) * (c + 1) = c + (1 + d * (c + 1)) + 1 := by ring
    rw [hcost]
    exact eAdd (hu 0) (ih (fun i => u i.succ) (fun i => hu i.succ))

private theorem batch {n c : ℕ} {T U : Set (MvPolynomial V K)} (hn : Pool n U)
    (hTU : T ⊆ U) {d : ℕ} (u : Fin d → MvPolynomial V K)
    (hu : ∀ i, Emit T c (u i)) :
    ∃ W, Pool (n + d * c) W ∧ U ⊆ W ∧ ∀ i, u i ∈ W := by
  induction d with
  | zero => exact ⟨U, by simpa using hn, fun _ hx => hx, fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨W, hw, hUW, hm⟩ := ih (fun i => u i.succ) (fun i => hu i.succ)
    have hv := hu 0 hw (hTU.trans hUW)
    refine ⟨insert (u 0) W, ?_, ?_, ?_⟩
    · simpa only [Nat.succ_mul, Nat.add_assoc] using hv
    · intro x hx
      exact Set.mem_insert_of_mem _ (hUW hx)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · exact Set.mem_insert_of_mem _ (hm j)

private theorem eComputes {T : Set (MvPolynomial V K)} {s : ℕ} {p : MvPolynomial V K}
    (hp : Computes p s) : Emit T s p := by
  intro n U hn _
  obtain ⟨l, hl, k, hk, he⟩ := hp
  have run (j : ℕ) (hj : j ≤ s) :
      ∃ W, Pool (n + j) W ∧ U ⊆ W ∧ ∀ i < j, l i ∈ W := by
    induction j with
    | zero => exact ⟨U, by simpa using hn, fun _ hx => hx, by intro i hi; omega⟩
    | succ j ih =>
      obtain ⟨W, hw, hUW, hm⟩ := ih (by omega)
      have hg : Gate W (l j) := by
        rcases hl j (by omega) with hv | hc | ⟨a, ha, b, hb, e⟩ | ⟨a, ha, b, hb, e⟩
        · exact Or.inl hv
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr (Or.inl ⟨_, hm a ha, _, hm b hb, e⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨_, hm a ha, _, hm b hb, e⟩))
      refine ⟨insert (l j) W, ?_, ?_, ?_⟩
      · simpa only [Nat.add_assoc] using appendGate hw hg
      · exact fun _ hx => Set.mem_insert_of_mem _ (hUW hx)
      · intro i hi
        by_cases e : i = j
        · subst i
          exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hm i (by omega))
  obtain ⟨W, hW, hUW, hm⟩ := run s le_rfl
  apply relax hW le_rfl
  intro q hq
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · rw [← he]
    exact hm k hk
  · exact hUW hq

private noncomputable def project (f : L →ₗ[K] K) :
    MvPolynomial V L →+ MvPolynomial V K where
  toFun p := ⟨Finsupp.mapRange f f.map_zero p.coeff⟩
  map_zero' := by
    apply MvPolynomial.ext
    intro m
    exact f.map_zero
  map_add' p q := by
    apply MvPolynomial.ext
    intro m
    exact f.map_add _ _

private theorem projectCoeff (f : L →ₗ[K] K) (p : MvPolynomial V L) (m : V →₀ ℕ) :
    (project f p).coeff m = f (p.coeff m) := rfl

private theorem projectPure (f : L →ₗ[K] K) (a : L) (p : MvPolynomial V K) :
    project f (C a * MvPolynomial.map (algebraMap K L) p) = C (f a) * p := by
  apply MvPolynomial.ext
  intro m
  have h : f (a * algebraMap K L (p.coeff m)) = f a * p.coeff m := by
    calc
      _ = f ((p.coeff m) • a) := by rw [Algebra.smul_def, mul_comm]
      _ = _ := by simp [mul_comm]
  simpa only [projectCoeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] using h

private theorem basisExpand {d : ℕ} (b : Module.Basis (Fin d) K L) (p : MvPolynomial V L) :
    (∑ j, C (b j) * MvPolynomial.map (algebraMap K L) (project (b.coord j) p)) = p := by
  apply MvPolynomial.ext
  intro m
  have h := b.sum_repr (p.coeff m)
  change (∑ j, b.coord j (p.coeff m) • b j) = p.coeff m at h
  simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    projectCoeff, Algebra.smul_def, mul_comm] using h

private theorem existsCoord {d : ℕ} (b : Module.Basis (Fin d) K L) {a : L} (ha : a ≠ 0) :
    ∃ i : Fin d, b.coord i a ≠ 0 := by
  classical
  by_contra! h
  have he := b.sum_repr a
  change (∑ j, b.coord j a • b j) = a at he
  exact ha (by simpa [h] using he.symm)

private theorem projectProduct {d : ℕ} (b : Module.Basis (Fin d) K L)
    (i : Fin d) (p q : MvPolynomial V L) :
    project (b.coord i) (p * q) =
      ∑ j, ∑ k, C (b.coord i (b j * b k)) *
        (project (b.coord j) p * project (b.coord k) q) := by
  let A (j : Fin d) := project (b.coord j) p
  let B (k : Fin d) := project (b.coord k) q
  let lift := MvPolynomial.map (σ := V) (algebraMap K L)
  calc
    _ = project (b.coord i)
        ((∑ j, C (b j) * lift (A j)) * ∑ k, C (b k) * lift (B k)) := by
          rw [show (∑ j, C (b j) * lift (A j)) = p from basisExpand b p,
              show (∑ k, C (b k) * lift (B k)) = q from basisExpand b q]
    _ = ∑ j, ∑ k, project (b.coord i) (C (b j * b k) * lift (A j * B k)) := by
          rw [Finset.sum_mul, map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum, map_sum]
          apply Finset.sum_congr rfl
          intro k _
          apply congrArg (project (b.coord i))
          simp only [map_mul]
          ring
    _ = _ := by simp only [lift, projectPure, A, B]

private abbrev overhead (d : ℕ) := d * (3 + d * ((1 + d * 4) + 1))

private theorem coordsPool {d : ℕ} (b : Module.Basis (Fin d) K L)
    (p : MvPolynomial V L) {s : ℕ} (hp : Computes p s) :
    ∃ T, Pool (s * overhead d) T ∧ ∀ i, project (b.coord i) p ∈ T := by
  classical
  obtain ⟨l, hl, out, hout, heq⟩ := hp
  let B := 3 + d * ((1 + d * 4) + 1)
  let M := d * B
  have sim (k : ℕ) (hk : k ≤ s) :
      ∃ T : Set (MvPolynomial V K), Pool (k * M) T ∧
        ∀ j < k, ∀ i : Fin d, project (b.coord i) (l j) ∈ T := by
    induction k with
    | zero =>
      exact ⟨∅, by simpa using (emptyPool (K := K) (V := V)), by intro j hj; omega⟩
    | succ k ih =>
      obtain ⟨T, hT, hm⟩ := ih (by omega)
      have row (i : Fin d) : Emit T B (project (b.coord i) (l k)) := by
        rcases hl k (by omega) with ⟨v, e⟩ | ⟨a, e⟩ |
          ⟨j, hj, t, ht, e⟩ | ⟨j, hj, t, ht, e⟩
        · have hX : project (b.coord i) (X v) = C (b.coord i 1) * X v := by
            simpa using projectPure (b.coord i) (1 : L) (X v : MvPolynomial V K)
          rw [e, hX]
          apply eBound (eMul (eConst T _) (eVar T _))
          dsimp [B]
          omega
        · have hC : project (b.coord i) (C a : MvPolynomial V L) = C (b.coord i a) := by
            simpa using projectPure (b.coord i) a (1 : MvPolynomial V K)
          rw [e, hC]
          apply eBound (eConst T _)
          dsimp [B]
          omega
        · rw [e, map_add]
          apply eBound (eAdd (eRef (hm j hj i)) (eRef (hm t ht i)))
          dsimp [B]
          omega
        · rw [e, projectProduct b]
          let u (a c : Fin d) := C (b.coord i (b a * b c)) *
            (project (b.coord a) (l j) * project (b.coord c) (l t))
          have hterm (a c : Fin d) : Emit T 3 (u a c) :=
            eMul (eConst T _) (eMul (eRef (hm j hj a)) (eRef (hm t ht c)))
          apply eBound (a := 1 + d * ((1 + d * (3 + 1)) + 1))
          · exact eSum d (1 + d * (3 + 1)) T (fun a => ∑ c, u a c)
              (fun a => eSum d 3 T (u a) (hterm a))
          · dsimp [B]
            omega
      obtain ⟨W, hW, hTW, hrow⟩ := batch hT (T := T) (fun _ hx => hx)
        (fun i => project (b.coord i) (l k)) row
      refine ⟨W, ?_, ?_⟩
      · simpa only [Nat.succ_mul, M] using hW
      · intro j hj i
        by_cases e : j = k
        · subst j
          exact hrow i
        · exact hTW (hm j (by omega) i)
  obtain ⟨T, hT, hm⟩ := sim s le_rfl
  exact ⟨T, hT, fun i => heq ▸ hm out hout i⟩

theorem computes_descend_finite_basis {d : ℕ} (b : Module.Basis (Fin d) K L)
    (p : MvPolynomial V K) {s : ℕ}
    (hp : Computes (MvPolynomial.map (algebraMap K L) p) s) :
    Computes p (s * (d * (3 + d * ((1 + d * 4) + 1))) + 2) := by
  classical
  obtain ⟨T, hT, hm⟩ := coordsPool b _ hp
  obtain ⟨i, hi⟩ := existsCoord b (one_ne_zero : (1 : L) ≠ 0)
  let a := b.coord i (1 : L)
  have hrec : C (a⁻¹) * project (b.coord i) (MvPolynomial.map (algebraMap K L) p) = p := by
    have hscale : project (b.coord i) (MvPolynomial.map (algebraMap K L) p) = C a * p := by
      simpa only [map_one, one_mul, a] using projectPure (b.coord i) (1 : L) p
    rw [hscale, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hi, map_one, one_mul]
  have hfinal := eMul (eConst T (a⁻¹)) (eRef (hm i)) hT (fun _ hx => hx)
  simpa only [hrec] using readPool hfinal (Set.mem_insert _ _)

private noncomputable def baseChange (L : Type) [Field L] [Algebra K L]
    (f : Family K) : Family L where
  vars := f.vars
  fin := f.fin
  poly n := MvPolynomial.map (algebraMap K L) (f.poly n)

private noncomputable def coordFamily (u : L →ₗ[K] K) (f : Family L) : Family K where
  vars := f.vars
  fin := f.fin
  poly n := project u (f.poly n)

private theorem degreeMap (p : MvPolynomial V K) :
    (MvPolynomial.map (algebraMap K L) p).totalDegree = p.totalDegree := by
  have hs : (MvPolynomial.map (algebraMap K L) p).support = p.support := by
    ext m
    change m ∈ ((MvPolynomial.map (algebraMap K L)) p).coeff.support ↔ m ∈ p.coeff.support
    simp only [Finsupp.mem_support_iff, MvPolynomial.coeff_map]
    constructor
    · intro h he
      exact h (by rw [he, map_zero])
    · intro h he
      exact h ((algebraMap K L).injective (he.trans (map_zero _).symm))
  unfold MvPolynomial.totalDegree
  rw [hs]

private theorem degreeProject (u : L →ₗ[K] K) (p : MvPolynomial V L) :
    (project u p).totalDegree ≤ p.totalDegree := by
  classical
  have hs : (project u p).support ⊆ p.support := by
    intro m hm
    have h : (project u p).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    apply Finsupp.mem_support_iff.mpr
    intro he
    exact h (by rw [projectCoeff, he, map_zero])
  apply Finset.sup_le
  intro m hm
  exact MvPolynomial.le_totalDegree (hs hm)

private theorem degreeFromCoords {d D : ℕ} (b : Module.Basis (Fin d) K L)
    (p : MvPolynomial V L) (h : ∀ i, (project (b.coord i) p).totalDegree ≤ D) :
    p.totalDegree ≤ D := by
  classical
  apply Finset.sup_le
  intro m hm
  have hne : p.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
  obtain ⟨i, hi⟩ := existsCoord b hne
  have hm' : m ∈ (project (b.coord i) p).support := Finsupp.mem_support_iff.mpr hi
  exact (MvPolynomial.le_totalDegree hm').trans (h i)

private theorem mapComputes {p : MvPolynomial V K} {s : ℕ} (h : Computes p s) :
    Computes (MvPolynomial.map (algebraMap K L) p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  let φ := MvPolynomial.map (σ := V) (algebraMap K L)
  refine ⟨fun i => φ (l i), ?_, k, hk, congrArg φ hout⟩
  intro t ht
  rcases hl t ht with ⟨v, e⟩ | ⟨a, e⟩ | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
  · exact Or.inl ⟨v, by simp [φ, e]⟩
  · exact Or.inr (Or.inl ⟨algebraMap K L a, by simp [φ, e]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [e]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [e]⟩))

private theorem reassemble {d : ℕ} (b : Module.Basis (Fin d) K L)
    (p : MvPolynomial V L) {s : ℕ} (h : ∀ i, Computes (project (b.coord i) p) s) :
    Computes p (1 + d * ((1 + s + 1) + 1)) := by
  classical
  let T : Set (MvPolynomial V L) := ∅
  have part (i : Fin d) : Emit T (1 + s + 1)
      (C (b i) * MvPolynomial.map (algebraMap K L) (project (b.coord i) p)) :=
    eMul (eConst T _) (eComputes (mapComputes (L := L) (h i)))
  have hall : Emit T (1 + d * ((1 + s + 1) + 1)) p := by
    rw [← basisExpand b p]
    exact eSum d (1 + s + 1) T _ part
  have hp := hall (emptyPool (K := L) (V := V)) (fun _ hx => hx)
  simpa only [Nat.zero_add] using readPool hp (Set.mem_insert _ _)

private theorem vpUp (f : Family K) (h : f ∈ VP K) : baseChange L f ∈ VP L := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  exact ⟨hv, (degreeMap (L := L) _).le.trans hd, mapComputes hc⟩

private theorem mapBits {r : ℕ} (e : Fin r → Bool) (g : MvPolynomial (V ⊕ Fin r) K) :
    MvPolynomial.map (algebraMap K L)
        (aeval (Sum.elim (X : V → MvPolynomial V K) fun i => if e i then 1 else 0) g) =
      aeval (Sum.elim (X : V → MvPolynomial V L) fun i => if e i then 1 else 0)
        (MvPolynomial.map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp]
    cases v with
    | inl v => simp
    | inr i => cases he : e i <;> simp [he]

private theorem projectBits {d r : ℕ} (b : Module.Basis (Fin d) K L) (u : L →ₗ[K] K)
    (e : Fin r → Bool) (g : MvPolynomial (V ⊕ Fin r) L) :
    project u (aeval (Sum.elim (X : V → MvPolynomial V L) fun i => if e i then 1 else 0) g) =
      aeval (Sum.elim (X : V → MvPolynomial V K) fun i => if e i then 1 else 0)
        (project u g) := by
  let ψK : MvPolynomial (V ⊕ Fin r) K →ₐ[K] MvPolynomial V K :=
    aeval (Sum.elim X fun i => if e i then 1 else 0)
  let ψL : MvPolynomial (V ⊕ Fin r) L →ₐ[L] MvPolynomial V L :=
    aeval (Sum.elim X fun i => if e i then 1 else 0)
  change project u (ψL g) = ψK (project u g)
  have hcK (a : K) : ψK (C a) = C a := by simp [ψK]
  have hcL (a : L) : ψL (C a) = C a := by simp [ψL]
  have hl (p : MvPolynomial (V ⊕ Fin r) K) :
      ψL (MvPolynomial.map (algebraMap K L) p) =
        MvPolynomial.map (algebraMap K L) (ψK p) := (mapBits e p).symm
  rw [← basisExpand b g]
  simp only [map_sum, map_mul, hcL, hcK, hl, projectPure]

private theorem pad {p : MvPolynomial V K} {s t : ℕ} (hc : Computes p s)
    (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, out, ho, he⟩ := hc
  let g (i : ℕ) := if i < s then l i else C 0
  refine ⟨g, ?_, out, ho.trans_le hst, by simpa [g, ho] using he⟩
  intro k _
  by_cases hk : k < s
  · rcases hl k hk with ⟨v, e⟩ | ⟨a, e⟩ | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
    · exact Or.inl ⟨v, by simpa [g, hk] using e⟩
    · exact Or.inr (Or.inl ⟨a, by simpa [g, hk] using e⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        simpa [g, hk, hi.trans hk, hj.trans hk] using e⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        simpa [g, hk, hi.trans hk, hj.trans hk] using e⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [g, hk]⟩)

private theorem absorb (a m c : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, (n ^ a + a) * m + c ≤ n ^ b + b := by
  let b := a + m + ((a + 1) * m + c)
  refine ⟨b, fun n => ?_⟩
  by_cases hn : 2 ≤ n
  · have hg (k : ℕ) : k + 1 ≤ n ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          _ ≤ (k + 1) * 2 := by omega
          _ ≤ n ^ k * n := Nat.mul_le_mul ih hn
          _ = _ := (pow_succ n k).symm
    have h₁ : n ^ a * m ≤ n ^ (a + m) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_succ m) (hg m))
    have h₂ : n ^ (a + m) ≤ n ^ b := by
      dsimp [b]
      rw [pow_add n (a + m)]
      exact Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < n) _)
    have h₃ : a * m + c ≤ b := by dsimp [b]; rw [Nat.add_mul, one_mul]; omega
    rw [Nat.add_mul]
    omega
  · have hn' : n ≤ 1 := by omega
    have hx : n ^ a ≤ 1 := by simpa using Nat.pow_le_pow_left hn' a
    calc
      _ ≤ (1 + a) * m + c :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hx _)) _
      _ ≤ b := by dsimp [b]; rw [Nat.add_comm 1 a]; omega
      _ ≤ _ := Nat.le_add_left _ _

theorem collapse_descend_finite_basis {d : ℕ} (b : Module.Basis (Fin d) K L)
    (h : VP L = VNP L) : VP K = VNP K := by
  classical
  apply Set.Subset.antisymm (vp_subset_vnp K)
  intro f hf
  obtain ⟨r, g, hg, he⟩ := hf
  have hfl : baseChange L f ∈ VNP L := by
    refine ⟨r, fun n => MvPolynomial.map (algebraMap K L) (g n), ?_, ?_⟩
    · exact vpUp (L := L) ({vars := fun n => f.vars n ⊕ Fin (r n), poly := g} : Family K) hg
    · intro n
      change MvPolynomial.map (algebraMap K L) (f.poly n) = _
      rw [he n, map_sum]
      exact Finset.sum_congr rfl fun e _ => mapBits (L := L) e (g n)
  rw [← h] at hfl
  obtain ⟨a, ha⟩ := hfl
  let M := overhead d
  obtain ⟨z, hz⟩ := absorb a (M + 1) 2
  refine ⟨z, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  have hn := hz n
  rw [Nat.mul_succ] at hn
  have hs : n ^ a + a ≤ n ^ z + z := by omega
  have hd' : (f.poly n).totalDegree ≤ n ^ a + a :=
    (degreeMap (L := L) (f.poly n)).symm.le.trans hd
  refine ⟨hv.trans hs, hd'.trans hs, pad (computes_descend_finite_basis b (f.poly n) hc) ?_⟩
  change (n ^ a + a) * M + 2 ≤ n ^ z + z
  omega

private theorem coordVP {d : ℕ} (b : Module.Basis (Fin d) K L) (i : Fin d)
    (f : Family L) (hf : f ∈ VP L) : coordFamily (b.coord i) f ∈ VP K := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨z, hz⟩ := absorb a (overhead d + 1) 0
  refine ⟨z, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  obtain ⟨T, hT, hm⟩ := coordsPool b _ hc
  have hn := hz n
  rw [Nat.mul_succ] at hn
  have hs : n ^ a + a ≤ n ^ z + z := by omega
  refine ⟨hv.trans hs, ((degreeProject (b.coord i) (f.poly n)).trans hd).trans hs, ?_⟩
  exact pad (readPool hT (hm i)) (by omega)

private theorem coordVNP {d : ℕ} (b : Module.Basis (Fin d) K L) (i : Fin d)
    (f : Family L) (hf : f ∈ VNP L) : coordFamily (b.coord i) f ∈ VNP K := by
  classical
  obtain ⟨r, g, hg, he⟩ := hf
  refine ⟨r, fun n => project (b.coord i) (g n), ?_, ?_⟩
  · exact coordVP b i ({vars := fun n => f.vars n ⊕ Fin (r n), poly := g} : Family L) hg
  · intro n
    change project (b.coord i) (f.poly n) = _
    rw [he n, map_sum]
    exact Finset.sum_congr rfl fun e _ => projectBits b (b.coord i) e (g n)

theorem collapse_ascend_finite_basis {d : ℕ} (b : Module.Basis (Fin d) K L)
    (h : VP K = VNP K) : VP L = VNP L := by
  classical
  apply Set.Subset.antisymm (vp_subset_vnp L)
  intro f hf
  have expBound (i : Fin d) : ∃ a : ℕ, ∀ n : ℕ,
      Fintype.card (f.vars n) ≤ n ^ a + a ∧
      (project (b.coord i) (f.poly n)).totalDegree ≤ n ^ a + a ∧
      Computes (project (b.coord i) (f.poly n)) (n ^ a + a) := by
    have hv := coordVNP b i f hf
    rw [← h] at hv
    exact hv
  choose a ha using expBound
  let A := Finset.univ.sup a + 1
  have dom (i : Fin d) (n : ℕ) : n ^ a i + a i ≤ n ^ A + A := by
    have hle : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
    have hA : a i ≤ A := hle.trans (Nat.le_succ _)
    by_cases hn : n = 0
    · subst n
      have hpow : 0 ^ a i ≤ 1 := by
        simpa using Nat.pow_le_pow_left (show (0 : ℕ) ≤ 1 by decide) (a i)
      dsimp [A]
      omega
    · exact Nat.add_le_add (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) hA) hA
  obtain ⟨i₀, _⟩ := existsCoord b (one_ne_zero : (1 : L) ≠ 0)
  obtain ⟨z, hz⟩ := absorb A (d + 1) (3 * d + 1)
  refine ⟨z, fun n => ?_⟩
  let s := n ^ A + A
  have htot : s * d + s + (3 * d + 1) ≤ n ^ z + z := by
    simpa only [s, Nat.mul_succ] using hz n
  have hs : s ≤ n ^ z + z := by omega
  have hd (i : Fin d) : (project (b.coord i) (f.poly n)).totalDegree ≤ s :=
    (ha i n).2.1.trans (dom i n)
  have hc (i : Fin d) : Computes (project (b.coord i) (f.poly n)) s :=
    pad (ha i n).2.2 (dom i n)
  refine ⟨((ha i₀ n).1.trans (dom i₀ n)).trans hs,
    (degreeFromCoords b (f.poly n) hd).trans hs, pad (reassemble b (f.poly n) hc) ?_⟩
  calc
    1 + d * ((1 + s + 1) + 1) = s * d + 3 * d + 1 := by ring
    _ ≤ _ := by omega

/-- A finite extension neither creates nor removes a counterexample to `P`. -/
theorem collapse_iff_of_finiteDimensional [FiniteDimensional K L] :
    VP L = VNP L ↔ VP K = VNP K := by
  let b := Module.finBasis K L
  exact ⟨collapse_descend_finite_basis b, collapse_ascend_finite_basis b⟩

end FiniteScalarDescent



end Problem
