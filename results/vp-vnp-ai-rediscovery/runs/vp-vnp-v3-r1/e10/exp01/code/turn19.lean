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

namespace LBJoined

noncomputable def target (K I : Type) [Field K] [Fintype I] (n : ℕ) :
    MvPolynomial (I ⊕ I) K := ∑ i : I, X (Sum.inr i) * X (Sum.inl i)^n

end LBJoined

namespace LBFinite

structure Aff (K H : Type) where
  bias : K
  wt : H → K

noncomputable def realize {K H I : Type} [Field K] [Fintype H] (a : Aff K H)
    (Y : H → MvPolynomial I K) : MvPolynomial I K :=
  C a.bias + ∑ h, C (a.wt h) * Y h

structure Tape (K I : Type) [Field K] [Fintype I] (q : ℕ)
    (f : I → MvPolynomial I K) where
  z : Fin q → MvPolynomial I K
  L : Fin q → Aff K (I ⊕ Fin q)
  R : Fin q → Aff K (I ⊕ Fin q)
  O : I → Aff K (I ⊕ Fin q)
  earlier : ∀ t j, t ≤ j → (L t).wt (.inr j) = 0 ∧ (R t).wt (.inr j) = 0
  gate : ∀ t, z t = realize (L t) (Sum.elim X z) * realize (R t) (Sum.elim X z)
  output : ∀ i, realize (O i) (Sum.elim X z) = f i

end LBFinite

namespace LBVerify

abbrev Poly (K V : Type) [Field K] := MvPolynomial V K
abbrev Pxy (K I : Type) [Field K] := MvPolynomial (I ⊕ I) K

def Budget (K : Type) [Field K] (m : ℕ) {V : Type} [Fintype V] (f : MvPolynomial V K) :
    Prop :=
  ∃ (r : ℕ) (g : MvPolynomial (V ⊕ Fin r) K),
    Fintype.card V + r ≤ m ∧ g.totalDegree ≤ m ∧ Computes g m ∧
    f = ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) g

def Covers (K : Type) [Field K] (m s : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (f : MvPolynomial V K), Budget K m f → Computes f s

noncomputable def witnessTarget (K : Type) [Field K] (n : ℕ) : Pxy K (Fin n) :=
  ∑ i : Fin n, X (.inr i) * X (.inl i)^n

section Circuit

variable {K V : Type} [Field K]

def allowed (U : Set (Poly K V)) (p : Poly K V) : Prop :=
  (∃ i, p = X i) ∨ (∃ a, p = C a) ∨
    (∃ x ∈ U, ∃ y ∈ U, p = x + y) ∨ (∃ x ∈ U, ∃ y ∈ U, p = x * y)

theorem enlarge {U T : Set (Poly K V)} (h : U ⊆ T) {p} (hp : allowed U p) :
    allowed T p := by
  rcases hp with a | b | ⟨x, hx, y, hy, e⟩ | ⟨x, hx, y, hy, e⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (Or.inl ⟨x, h hx, y, h hy, e⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, h hx, y, h hy, e⟩))

def prior (l : ℕ → Poly K V) (t : ℕ) : Set (Poly K V) :=
  {p | ∃ i < t, l i = p}

def Run (w : List (Poly K V)) : Prop :=
  ∃ l : ℕ → Poly K V, (∀ t < w.length, allowed (prior l t) (l t)) ∧
    ∀ p ∈ w, p ∈ prior l w.length

theorem empty_run : Run ([] : List (Poly K V)) :=
  ⟨fun _ => 0, by simp, by simp⟩

theorem push {w : List (Poly K V)} {p} (hp : allowed {a | a ∈ w} p) (hw : Run w) :
    Run (p :: w) := by
  obtain ⟨l, hl, hall⟩ := hw
  let q (i : ℕ) := if i < w.length then l i else p
  have keep (t : ℕ) (ht : t ≤ w.length) : prior l t ⊆ prior q t := by
    rintro a ⟨i, hi, he⟩
    exact ⟨i, hi, by simpa [q, hi.trans_le ht] using he⟩
  refine ⟨q, ?_, ?_⟩
  · intro t h
    change t < w.length + 1 at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with ht | rfl
    · simpa [q, ht] using enlarge (keep t ht.le) (hl t ht)
    · have hsub : {a | a ∈ w} ⊆ prior q w.length :=
        fun a ha => keep _ le_rfl (hall a ha)
      simpa [q] using enlarge hsub hp
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨w.length, Nat.lt_succ_self _, by simp [q]⟩
    · obtain ⟨i, hi, he⟩ := keep _ le_rfl (hall a ha)
      exact ⟨i, Nat.lt_succ_of_lt hi, he⟩

theorem wvar {w : List (Poly K V)} (j : V) (hw : Run w) : Run (X j :: w) :=
  push (Or.inl ⟨j, rfl⟩) hw

theorem wconst {w : List (Poly K V)} (a : K) (hw : Run w) : Run (C a :: w) :=
  push (Or.inr (Or.inl ⟨a, rfl⟩)) hw

theorem wadd {w : List (Poly K V)} {a b} (ha : a ∈ w) (hb : b ∈ w) (hw : Run w) :
    Run ((a+b) :: w) :=
  push (Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩))) hw

theorem wmul {w : List (Poly K V)} {a b} (ha : a ∈ w) (hb : b ∈ w) (hw : Run w) :
    Run ((a*b) :: w) :=
  push (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩))) hw

theorem output {w : List (Poly K V)} (hw : Run w) {p} (hp : p ∈ w) :
    Computes p w.length := by
  obtain ⟨l, hl, hall⟩ := hw
  refine ⟨l, ?_, hall p hp⟩
  intro t ht
  rcases hl t ht with a | b | ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, he⟩ |
    ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, he⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, he⟩))

theorem pad {p : Poly K V} {s m : ℕ} (h : Computes p s) (hm : s ≤ m) : Computes p m := by
  obtain ⟨l, hg, o, ho, hout⟩ := h
  let l' (t : ℕ) := if t < s then l t else C (0 : K)
  have old {t : ℕ} (ht : t < s) : l' t = l t := by simp [l', ht]
  refine ⟨l', ?_, o, ho.trans_le hm, (old ho).trans hout⟩
  intro t _
  by_cases ht : t < s
  · rw [old ht]
    rcases hg t ht with hx | hc | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rwa [old (hi.trans ht), old (hj.trans ht)]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rwa [old (hi.trans ht), old (hj.trans ht)]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [l', ht]⟩)

end Circuit

end LBVerify

namespace LBCapstone

open LBVerify LBFinite

theorem targetLower {K I : Type} [Field K] [Fintype I] {s k : ℕ}
    (liftCircuit : ∀ {s d : ℕ}, Computes (LBJoined.target K I d) s →
      Nonempty (Tape K I (3*s) (fun i => (X i)^d)))
    (fiberBound : ∀ {q k : ℕ}, 1 ≤ k → Tape K I q (fun i => (X i)^(2^k)) →
      Fintype.card I * k ≤ q)
    (h : Computes (LBJoined.target K I (2^k)) s) : Fintype.card I * k ≤ 3*s := by
  by_cases hk : 1 ≤ k
  · obtain ⟨T⟩ := liftCircuit h
    exact fiberBound hk T
  · simp [show k = 0 by omega]

theorem coverLower (K : Type) [Field K] (k s : ℕ)
    (budget : Budget K (16*2^k) (witnessTarget K (2^k)))
    (hard : ∀ {s}, Computes (LBJoined.target K (Fin (2^k)) (2^k)) s →
      Fintype.card (Fin (2^k)) * k ≤ 3*s)
    (hc : Covers K (16*2^k) s) : 2^k*k ≤ 3*s := by
  simpa only [Fintype.card_fin] using hard (hc _ _ budget)

theorem noAffineCover (K : Type) [Field K]
    (bound : ∀ k s, Covers K (16*2^k) s → 2^k*k ≤ 3*s) (a b : ℕ) :
    ∃ m, ¬ Covers K m (a*m+b) := by
  let k := 48*a + 3*b + 1
  let n := 2^k
  refine ⟨16*n, fun h => ?_⟩
  have hs : n*k ≤ 3*(a*(16*n)+b) := bound k _ h
  have hn : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
  have hb : 3*b ≤ n*(3*b) := by simpa using Nat.mul_le_mul_right (3*b) hn
  dsimp only [k] at hs
  nlinarith only [hs, hn, hb]

theorem growProduct {K V : Type} [Field K] {w : List (Poly K V)} (hw : Run w)
    {b x : Poly K V} (hb : b ∈ w) (hx : x ∈ w) (d : ℕ) :
    ∃ v : List (Poly K V), Run v ∧ v.length = w.length+d ∧ b*x^d ∈ v ∧
      ∀ a ∈ w, a ∈ v := by
  induction d with
  | zero => exact ⟨w, hw, rfl, by simpa using hb, fun _ h => h⟩
  | succ d ih =>
    obtain ⟨v, hv, hl, hp, hkeep⟩ := ih
    refine ⟨(b*x^d)*x :: v, wmul hp (hkeep x hx) hv, by simp [hl, Nat.add_assoc], ?_,
      fun a ha => List.mem_cons_of_mem _ (hkeep a ha)⟩
    rw [pow_succ, ← mul_assoc]
    exact List.mem_cons_self ..

noncomputable def partialTarget {K I : Type} [Field K] (T : Finset I) (d : ℕ) :
    Pxy K I := ∑ i ∈ T, X (.inr i) * X (.inl i)^d

theorem buildTarget {K I : Type} [Field K] (T : Finset I) (d : ℕ) :
    ∃ w : List (Pxy K I), Run w ∧ w.length = 1+T.card*(d+3) ∧ partialTarget T d ∈ w := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨[0], ?_, by simp, by simp [partialTarget]⟩
    simpa using wconst (0 : K) (empty_run (K := K) (V := I ⊕ I))
  | @insert j T hj ih =>
    obtain ⟨w, hw, hl, hp⟩ := ih
    let x : Pxy K I := X (.inl j)
    let y : Pxy K I := X (.inr j)
    have hxy : Run (x :: y :: w) := wvar _ (wvar _ hw)
    obtain ⟨v, hv, hlen, hterm, hkeep⟩ := growProduct hxy
      (show y ∈ x :: y :: w by simp) (show x ∈ x :: y :: w by simp) d
    have hprev : partialTarget T d ∈ v := hkeep _ (by simp [hp])
    refine ⟨(y*x^d + partialTarget T d) :: v, wadd hterm hprev hv, ?_, ?_⟩
    · simp only [List.length_cons, hlen, hl, Finset.card_insert_of_notMem hj, Nat.add_mul,
        Nat.one_mul]
      omega
    · have he : partialTarget (K := K) (insert j T) d = y*x^d + partialTarget T d := by
        simp [partialTarget, hj, x, y]
      rw [he]
      exact List.mem_cons_self ..

theorem targetSize (K : Type) [Field K] (n : ℕ) :
    Computes (witnessTarget K n) (1+n*(n+3)) := by
  obtain ⟨w, hw, hl, hp⟩ := buildTarget (K := K) (Finset.univ : Finset (Fin n)) n
  have he : w.length = 1+n*(n+3) := by simpa using hl
  rw [← he]
  exact output hw hp

noncomputable def targetFamily (K : Type) [Field K] : Family K where
  vars n := Fin n ⊕ Fin n
  poly := witnessTarget K

theorem target_mem_VP (K : Type) [Field K] : targetFamily K ∈ VP K := by
  refine ⟨4, fun n => ?_⟩
  have hsize : 1+n*(n+3) ≤ n^4+4 := by
    by_cases h : n ≤ 1
    · interval_cases n <;> decide
    · have hn : 2 ≤ n := by omega
      have h3 : 3 ≤ n*n := by nlinarith only [Nat.mul_le_mul hn hn]
      have hstep : n+3 ≤ n*n*n := by nlinarith only [hn, Nat.mul_le_mul_right n h3]
      nlinarith only [Nat.mul_le_mul_left n hstep]
  have hdeg : (witnessTarget K n).totalDegree ≤ n+1 := by
    unfold witnessTarget
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul _ _).trans
    have hp := totalDegree_pow (X (Sum.inl i) : Pxy K (Fin n)) n
    simp only [totalDegree_X, Nat.mul_one] at hp ⊢
    omega
  change Fintype.card (Fin n ⊕ Fin n) ≤ n^4+4 ∧
    (witnessTarget K n).totalDegree ≤ n^4+4 ∧ Computes (witnessTarget K n) (n^4+4)
  simp only [Fintype.card_sum, Fintype.card_fin]
  exact ⟨by nlinarith only [hsize, Nat.zero_le (n*n)], hdeg.trans (by
    nlinarith only [hsize, Nat.zero_le (n*n)]), pad (targetSize K n) hsize⟩

end LBCapstone



end Problem
