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

namespace LBVerify

abbrev Poly (K V : Type) [Field K] := MvPolynomial V K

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

theorem squares {w : List (Poly K V)} (hw : Run w) {p} (hp : p ∈ w) (k : ℕ) :
    ∃ v : List (Poly K V), Run v ∧ v.length = w.length+k ∧ p^(2^k) ∈ v ∧
      ∀ a ∈ w, a ∈ v := by
  induction k with
  | zero => exact ⟨w, hw, rfl, by simpa using hp, fun _ h => h⟩
  | succ k ih =>
    obtain ⟨v, hv, hlen, hpow, hkeep⟩ := ih
    let u := p^(2^k)
    refine ⟨u*u :: v, wmul hpow hpow hv, by simp [hlen, Nat.add_assoc], ?_,
      fun a ha => List.mem_cons_of_mem _ (hkeep a ha)⟩
    have e : p^(2^(k+1)) = u*u := by rw [pow_succ (2:ℕ), pow_mul, pow_two]
    rw [e]
    exact List.mem_cons_self ..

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

abbrev Pxy (K I : Type) [Field K] := MvPolynomial (I ⊕ I) K
abbrev Pxyb (K I : Type) [Field K] := MvPolynomial ((I ⊕ I) ⊕ I) K

variable {K I : Type} [Field K] [DecidableEq I]

noncomputable def bit (i : I) : Pxyb K I := X (.inr i)
noncomputable def xx (i : I) : Pxyb K I := X (.inl (.inl i))
noncomputable def yy (i : I) : Pxyb K I := X (.inl (.inr i))
noncomputable def S (T : Finset I) : Pxyb K I := ∑ i ∈ T, bit i * xx i
noncomputable def A (T : Finset I) : Pxyb K I := ∏ i ∈ T, (1 - bit i)
noncomputable def excl (T : Finset I) (i : I) : Pxyb K I :=
  ∏ j ∈ T, if j = i then 1 else (1 - bit j)
noncomputable def L (T : Finset I) : Pxyb K I :=
  ∑ i ∈ T, (yy i * bit i) * excl T i

theorem excl_new (T : Finset I) {j : I} (hj : j ∉ T) :
    excl (insert j T) j = (A T : Pxyb K I) := by
  classical
  rw [excl, Finset.prod_insert hj, if_pos rfl, one_mul]
  apply Finset.prod_congr rfl
  intro i hi
  rw [if_neg (show i ≠ j from fun h => hj (h ▸ hi))]

theorem L_insert (T : Finset I) {j : I} (hj : j ∉ T) :
    L (insert j T) = (yy j * bit j) * A T + (1 - bit j) * (L T : Pxyb K I) := by
  classical
  rw [L, Finset.sum_insert hj, excl_new T hj]
  congr 1
  unfold L
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
  rw [excl, Finset.prod_insert hj, if_neg hji]
  unfold excl
  ring

noncomputable def chunk (T : Finset I) (j : I) (w : List (Pxyb K I)) :
    List (Pxyb K I) :=
  let b := bit (K := K) j
  let x := xx (K := K) j
  let y := yy (K := K) j
  let c := 1 + (-1)*b
  (c*A T) :: ((y*b)*A T + c*L T) :: (c*L T) :: ((y*b)*A T) :: (y*b) ::
    (b*x + S T) :: (b*x) :: c :: ((-1)*b) :: y :: x :: b :: w

theorem chunk_run (T : Finset I) (j : I) {w : List (Pxyb K I)} (hw : Run w)
    (hm : -1 ∈ w) (hu : 1 ∈ w) (ha : A T ∈ w) (hl : L T ∈ w) (hs : S T ∈ w) :
    Run (chunk T j w) := by
  unfold chunk
  apply wmul (by simp) (by simp [ha])
  apply wadd (by simp) (by simp)
  apply wmul (by simp) (by simp [hl])
  apply wmul (by simp) (by simp [ha])
  apply wmul (by simp) (by simp)
  apply wadd (by simp) (by simp [hs])
  apply wmul (by simp) (by simp)
  apply wadd (by simp [hu]) (by simp)
  apply wmul (by simp [hm]) (by simp)
  exact wvar _ (wvar _ (wvar _ hw))

theorem scan (T : Finset I) :
    ∃ w : List (Pxyb K I), Run w ∧ w.length = 12*T.card+3 ∧ -1 ∈ w ∧
      1 ∈ w ∧ A T ∈ w ∧ L T ∈ w ∧ S T ∈ w := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨[-1, 1, 0], ?_, by simp, by simp, by simp, by simp [A],
      by simp [L], by simp [S]⟩
    simpa using wconst (-1 : K) (wconst 1 (wconst 0 (empty_run (K := K) (V := (I ⊕ I) ⊕ I))))
  | @insert j T hj ih =>
    obtain ⟨w, hw, hn, hm, hu, ha, hl, hs⟩ := ih
    refine ⟨chunk T j w, chunk_run T j hw hm hu ha hl hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [chunk, List.length_cons, hn, Finset.card_insert_of_notMem hj]
      omega
    · simp [chunk, hm]
    · simp [chunk, hu]
    · simp [chunk, A, hj, sub_eq_add_neg]
    · simp [chunk, L_insert T hj, sub_eq_add_neg]
    · simp [chunk, S, hj]

noncomputable def verifier [Fintype I] (d : ℕ) : Pxyb K I :=
  L Finset.univ * S Finset.univ ^ d

theorem verifier_size [Fintype I] (k : ℕ) :
    Computes (verifier (2^k) : Pxyb K I) (12*Fintype.card I+k+4) := by
  obtain ⟨w, hw, hlen, _, _, _, hl, hs⟩ := scan (K := K) (Finset.univ : Finset I)
  obtain ⟨v, hv, hvlen, hp, hm⟩ := squares hw hs k
  have hrun : Run ((verifier (2^k) : Pxyb K I) :: v) := wmul (hm _ hl) hp hv
  have he : ((verifier (2^k) : Pxyb K I) :: v).length = 12*Fintype.card I+k+4 := by
    simp only [List.length_cons, hvlen, hlen, Finset.card_univ]
    omega
  rw [← he]
  exact output hrun (List.mem_cons_self ..)

theorem scan_degrees (T : Finset I) :
    (A T : Pxyb K I).totalDegree ≤ T.card ∧
      (L T : Pxyb K I).totalDegree ≤ T.card+1 := by
  induction T using Finset.induction_on with
  | empty => simp [L, A]
  | @insert j T hj ih =>
    have hc : (1 - bit j : Pxyb K I).totalDegree ≤ 1 := by
      exact (totalDegree_sub _ _).trans (by simp [bit])
    have hy : (yy j * bit j : Pxyb K I).totalDegree ≤ 2 := by
      exact (totalDegree_mul _ _).trans (by simp [yy, bit])
    rw [Finset.card_insert_of_notMem hj]
    constructor
    · rw [show (A (insert j T) : Pxyb K I) = (1-bit j)*A T by simp [A, hj]]
      exact (totalDegree_mul _ _).trans (by omega)
    · rw [L_insert T hj]
      apply (totalDegree_add _ _).trans
      apply max_le
      · exact (totalDegree_mul _ _).trans (by omega)
      · exact (totalDegree_mul _ _).trans (by omega)

theorem verifier_degree [Fintype I] (d : ℕ) :
    (verifier d : Pxyb K I).totalDegree ≤ Fintype.card I+1+2*d := by
  have hs : (S Finset.univ : Pxyb K I).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simp [bit, xx])
  have hl := (scan_degrees (K := K) (Finset.univ : Finset I)).2
  rw [Finset.card_univ] at hl
  have hp := Nat.mul_le_mul_left d hs
  rw [Nat.mul_comm d 2] at hp
  exact (totalDegree_mul _ _).trans (Nat.add_le_add hl ((totalDegree_pow _ d).trans hp))

noncomputable def substB (e : I → Bool) : Pxyb K I →ₐ[K] Pxy K I :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

def single (i j : I) : Bool := decide (j = i)

theorem sub_bit (e : I → Bool) (i : I) :
    substB e (bit i : Pxyb K I) = if e i then 1 else 0 := by
  simp [substB, bit]

theorem S_single [Fintype I] (i : I) :
    substB (single i) (S Finset.univ : Pxyb K I) = X (.inl i) := by
  classical
  unfold S
  rw [map_sum, Finset.sum_eq_single i]
  · simp [map_mul, single, substB, bit, xx]
  · intro j _ hji
    rw [map_mul, sub_bit]
    simp [single, hji]
  · simp

theorem excl_single [Fintype I] (i : I) :
    substB (single i) (excl Finset.univ i : Pxyb K I) = 1 := by
  classical
  rw [excl, map_prod]
  apply Finset.prod_eq_one
  intro j _
  by_cases h : j = i
  · simp [h]
  · simp [h, sub_bit, single]

theorem summand_zero [Fintype I] (e : I → Bool) (i : I) (he : e ≠ single i) :
    substB e ((yy i * bit i) * excl Finset.univ i : Pxyb K I) = 0 := by
  classical
  by_cases hb : e i = true
  · have hj : ∃ j, j ≠ i ∧ e j = true := by
      by_contra! h
      apply he
      funext j
      by_cases hji : j = i
      · simp [single, hji, hb]
      · cases hbj : e j <;> simp_all [single]
    obtain ⟨j, hji, hj⟩ := hj
    have hz : substB e (excl Finset.univ i : Pxyb K I) = 0 := by
      rw [excl, map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hji, sub_bit, hj]
    rw [map_mul, hz, mul_zero]
  · rw [map_mul, map_mul, sub_bit]
    simp [hb]

theorem projection [Fintype I] (d : ℕ) :
    (∑ e : I → Bool, substB e (verifier d : Pxyb K I)) =
      ∑ i : I, X (.inr i) * X (.inl i)^d := by
  classical
  let term (i : I) (e : I → Bool) : Pxy K I :=
    substB e ((yy i * bit i) * excl Finset.univ i) * substB e (S Finset.univ)^d
  calc
    _ = ∑ e : I → Bool, ∑ i : I, term i e := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [verifier, L, map_mul, map_pow, map_sum, Finset.sum_mul, term]
    _ = ∑ i : I, ∑ e : I → Bool, term i e := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (single i)]
      · unfold term
        rw [map_mul, map_mul, sub_bit, excl_single, S_single]
        simp [single, substB, yy]
      · intro e _ he
        simp only [term, summand_zero e i he, zero_mul]
      · simp

def Budget (K : Type) [Field K] (m : ℕ) {V : Type} [Fintype V] (f : MvPolynomial V K) :
    Prop :=
  ∃ (r : ℕ) (g : MvPolynomial (V ⊕ Fin r) K),
    Fintype.card V + r ≤ m ∧ g.totalDegree ≤ m ∧ Computes g m ∧
    f = ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) g

def Covers (K : Type) [Field K] (m s : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (f : MvPolynomial V K), Budget K m f → Computes f s

noncomputable def witnessTarget (K : Type) [Field K] (n : ℕ) : Pxy K (Fin n) :=
  ∑ i : Fin n, X (.inr i) * X (.inl i)^n

theorem targetBudget (K : Type) [Field K] (k : ℕ) :
    Budget K (16*2^k) (witnessTarget K (2^k)) := by
  have hk : k+1 ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  let n := 2^k
  have hn : k+1 ≤ n := hk
  refine ⟨n, (verifier n : Pxyb K (Fin n)), ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    change n+n+n ≤ 16*n
    omega
  · apply (verifier_degree (K := K) (I := Fin n) n).trans
    rw [Fintype.card_fin]
    change n+1+2*n ≤ 16*n
    omega
  · apply pad (verifier_size (K := K) (I := Fin n) k)
    rw [Fintype.card_fin]
    change 12*n+k+4 ≤ 16*n
    omega
  · exact (projection (K := K) (I := Fin n) n).symm

theorem bound_of_cover (K : Type) [Field K] (k s : ℕ)
    (hc : Covers K (16*2^k) s)
    (hard : Computes (witnessTarget K (2^k)) s → 2^k*k ≤ 3*s) :
    2^k*k ≤ 3*s :=
  hard (hc _ _ (targetBudget K k))

end LBVerify



end Problem
