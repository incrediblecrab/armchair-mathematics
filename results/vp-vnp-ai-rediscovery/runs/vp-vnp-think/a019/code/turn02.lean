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

namespace FiberCompression

private def Gate {F V : Type} [CommSemiring F]
    (l : ℕ → MvPolynomial V F) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : F, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨
    (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem copyGate {F V : Type} [CommSemiring F]
    {l m : ℕ → MvPolynomial V F} (o s : ℕ)
    (read : ∀ i < s, m (o+i) = l i) (valid : ∀ i < s, Gate l i)
    (k : ℕ) (hk : k < s) : Gate m (o+k) := by
  unfold Gate
  rw [read k hk]
  rcases valid k hk with hv | hc | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨o+i, by omega, o+j, by omega, by
      rw [read i (by omega), read j (by omega)]
      exact he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨o+i, by omega, o+j, by omega, by
      rw [read i (by omega), read j (by omega)]
      exact he⟩))

private theorem weightedAdd {F V : Type} [CommSemiring F]
    {p q : MvPolynomial V F} {s t b : ℕ}
    (hp : Computes p s) (hq : Computes q t) (c : F) (hb : s+t+3 ≤ b) :
    Computes (C c * p + q) b := by
  obtain ⟨l, hl, u, hu, hou⟩ := hp
  obtain ⟨g, hg, v, hv, hov⟩ := hq
  let m (i : ℕ) := if i < s then l i else if i < s+t then g (i-s)
    else if i = s+t then C c else if i = s+t+1 then C c * p else C c * p + q
  have left (i : ℕ) (hi : i < s) : m i = l i := by simp [m, hi]
  have right (i : ℕ) (hi : i < t) : m (s+i) = g i := by
    simp [m, show ¬ s+i < s by omega, show s+i < s+t by omega]
  have scalar : m (s+t) = C c := by
    dsimp only [m]
    split_ifs <;> first | rfl | omega
  have prodSlot : m (s+t+1) = C c * p := by
    dsimp only [m]
    split_ifs <;> first | rfl | omega
  have last (i : ℕ) (hi : s+t+2 ≤ i) : m i = C c * p + q := by
    dsimp only [m]
    split_ifs <;> first | rfl | omega
  refine ⟨m, ?_, s+t+2, by omega, last _ le_rfl⟩
  intro i _
  change Gate m i
  by_cases hil : i < s
  · have hr (j : ℕ) (hj : j < s) : m (0+j) = l j := by simpa using left j hj
    simpa only [Nat.zero_add] using copyGate 0 s hr hl i hil
  by_cases hir : i < s+t
  · have h := copyGate s t right hg (i-s) (by omega)
    rwa [show s+(i-s) = i by omega] at h
  by_cases he : i = s+t
  · subst i
    exact Or.inr (Or.inl ⟨c, scalar⟩)
  by_cases he' : i = s+t+1
  · subst i
    exact Or.inr (Or.inr (Or.inr ⟨s+t, by omega, u, by omega, by
      rw [prodSlot, scalar, left u hu, hou]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨s+t+1, by omega, s+v, by omega, by
      rw [last i (by omega), prodSlot, right v hv, hov]⟩))

theorem computes_weighted_sum {F V : Type} [CommSemiring F] {s : ℕ}
    (k : ℕ) (p : Fin k → MvPolynomial V F) (c : Fin k → F)
    (hp : ∀ j, Computes (p j) s) (b : ℕ) (hb : 1+k*(s+3) ≤ b) :
    Computes (∑ j, C (c j) * p j) b := by
  induction k generalizing b with
  | zero =>
    have hz : Computes (0 : MvPolynomial V F) b :=
      ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl ⟨0, by simp⟩), 0, by simpa using hb, rfl⟩
    simpa using hz
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have ht := ih (fun j => p j.succ) (fun j => c j.succ)
      (fun j => hp j.succ) (1+k*(s+3)) le_rfl
    apply weightedAdd (hp 0) ht (c 0)
    calc
      s+(1+k*(s+3))+3 = 1+(k+1)*(s+3) := by ring
      _ ≤ b := hb

private theorem compress {F E I : Type} (K : Type) [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype I]
    (v : I → E) :
    ∃ (k : ℕ) (pick : Fin k → I), k ≤ Module.finrank K E ∧
      ∃ c : Fin k → K, (∑ i, v i) = ∑ j, c j • v (pick j) := by
  classical
  let T {k : ℕ} (a : Fin k → I) : Submodule K E :=
    Submodule.span K (Set.range fun j => v (a j))
  have select (s : Finset I) : ∃ (k : ℕ) (a : Fin k → I),
      k ≤ Module.finrank K (T a) ∧ ∀ i ∈ s, v i ∈ T a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Fin.elim0, Nat.zero_le _, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨k, a, hk, hs⟩ := ih
      by_cases hi : v i ∈ T a
      · refine ⟨k, a, hk, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hs j hj
      · let b : Fin (k+1) → I := Fin.cons i a
        have hle : T a ≤ T b := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, rfl⟩
          apply Submodule.subset_span
          exact ⟨j.succ, by simp [b]⟩
        have hnew : v i ∈ T b := by
          apply Submodule.subset_span
          exact ⟨0, by simp [b]⟩
        have hlt : T a < T b := lt_of_le_not_ge hle fun h => hi (h hnew)
        have hr : Module.finrank K (T a) < Module.finrank K (T b) := by
          first | exact Submodule.finrank_lt_finrank_of_lt hlt | exact?
        refine ⟨k+1, b, by omega, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hnew
        · exact hle (hs j hj)
  obtain ⟨k, a, hk, ha⟩ := select Finset.univ
  refine ⟨k, a, hk.trans (Submodule.finrank_le _), ?_⟩
  have rep (x : E) (hx : x ∈ Submodule.span K (Set.range fun j => v (a j))) :
      ∃ c : Fin k → K, x = ∑ j, c j • v (a j) := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      refine ⟨fun i => if i = j then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · simp
    | zero => exact ⟨fun _ => 0, by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨c, hc⟩ := ix
      obtain ⟨d, hd⟩ := iy
      exact ⟨fun j => c j + d j, by simp only [hc, hd, add_smul, Finset.sum_add_distrib]⟩
    | smul r x _ ix =>
      obtain ⟨c, hc⟩ := ix
      exact ⟨fun j => r * c j, by simp only [hc, Finset.smul_sum, mul_smul]⟩
  exact rep _ ((T a).sum_mem fun i hi => ha i hi)

-- The sum needs at most dim(U) of the original circuits, even if the
-- index set is exponentially larger. Only the scalar weights are new.
theorem computes_sum_of_subspace {F V I : Type} [Field F] [Fintype I] {s : ℕ}
    (p : I → MvPolynomial V F) (U : Submodule F (MvPolynomial V F))
    [FiniteDimensional F U] (hU : ∀ i, p i ∈ U) (hp : ∀ i, Computes (p i) s) :
    Computes (∑ i, p i) (1 + Module.finrank F U * (s+3)) := by
  classical
  let v (i : I) : U := ⟨p i, hU i⟩
  obtain ⟨k, a, hk, c, he⟩ := compress (F := F) F v
  have he' : (∑ i, p i) = ∑ j, C (c j) * p (a j) := by
    have hh := congrArg U.subtype he
    simpa only [map_sum, map_smul, Submodule.subtype_apply, v, Algebra.smul_def] using hh
  rw [he']
  exact computes_weighted_sum k (fun j => p (a j)) c (fun j => hp (a j)) _
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)

theorem boolean_sum_computes_of_fiber_space {F V : Type} [Field F] {r s : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) (hp : Computes p s)
    (U : Submodule F (MvPolynomial V F)) [FiniteDimensional F U]
    (hU : ∀ e : Fin r → Bool, aeval (Sum.elim (X : V → MvPolynomial V F)
      (fun i => if e i then 1 else 0)) p ∈ U) :
    Computes (∑ e : Fin r → Bool, aeval (Sum.elim (X : V → MvPolynomial V F)
      (fun i => if e i then 1 else 0)) p) (1 + Module.finrank F U * (s+3)) := by
  classical
  let A (e : Fin r → Bool) : MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
    aeval (Sum.elim X fun i => if e i then 1 else 0)
  apply computes_sum_of_subspace (fun e => A e p) U hU
  intro e
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun j => A e (l j), ?_, k, hk, congrArg (A e) hout⟩
  intro j hj
  rcases hl j hj with ⟨x, hx⟩ | ⟨c, hc⟩ | ⟨u, hu, v, hv, ha⟩ | ⟨u, hu, v, hv, hm⟩
  · cases x with
    | inl x => exact Or.inl ⟨x, by simp [A, hx]⟩
    | inr i =>
      cases h : e i with
      | false => exact Or.inr (Or.inl ⟨0, by simp [A, hx, h]⟩)
      | true => exact Or.inr (Or.inl ⟨1, by simp [A, hx, h]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [A, hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, hu, v, hv, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, hu, v, hv, by simp [hm]⟩))

end FiberCompression



end Problem
